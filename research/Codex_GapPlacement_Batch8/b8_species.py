"""Exact cubic valuation and signed conductor-class decomposition."""
from fractions import Fraction
from math import isqrt, factorial, prod

import numpy as np

from b8_common import array, band_geometry, i64, native, rail, root, packed, unpack
from b8_fields import owners
from b8_goldbach import OMC, audit_board_digest, board, center_stats, conductors, targets, digest

SC=1<<48
GROUP=502
COL=['conductors','signed_lo','abs_lo','linear_energy_lo','square_increment_lo',
     'early_increment_lo','linear_hits','square_hits','composite_cofactor_hits']
PS=['p','n_p','C_p','max_scaled_deviation','hits','linear','square','composite_cofactor','padding']
SCALES=[10**6,factorial(10),10**7,factorial(11),5*10**7,10**8,5*10**8]


def kernels():
    f=native('b8_species_kernel')
    U,B,H,I=[array(x) for x in (np.uint32,np.uint8,np.uint16,np.int64)]
    f.screened_half.argtypes=[H,i64,i64,U]
    f.screened_half.restype=i64
    f.fixed_phase_census.argtypes=[U,i64,i64,U,i64,I,i64,B,i64,I,I]
    f.fixed_phase_census.restype=None
    return f


def alphabet(v,mode):
    # The native lower alphabet is generated on an independent low horizon.
    lib=native('b8_t3_kernel')
    U=array(np.uint32)
    tmp=np.empty(v//2+2,np.uint32)
    if mode=='native':
        seed=conductors(isqrt(v),'native')
        f=lib.native_conductors
        f.argtypes=[i64,U,i64,U];f.restype=i64
        n=f(v,seed,len(seed),tmp)
    else:
        f=lib.ordinary_base
        f.argtypes=[i64,U];f.restype=i64
        n=f(v,tmp)
    a=np.zeros(v+1,np.uint8);a[tmp[:n]]=1
    return a


def analyze(F,e,z,ps,E,P):
    assert len(F)
    out=np.zeros((len(E),GROUP,len(COL)),np.int64)
    h=np.zeros((len(ps),8),np.int64)
    kernels().fixed_phase_census(F,len(F),e,ps,len(ps),E,len(E),P,len(P)-1,h,out)
    return h,out


def flat(p,h):
    num=den=0; seen=0;zero=0
    bounds=[SC,0]
    records=[]
    for qq,(n,C,d,*_) in zip(p,h):
        q,n,C,d=map(int,(qq,n,C,d))
        D=(q-1)*(n+2*C)-n*n
        assert D>=0
        if not D:
            zero+=1
            records.append([0,0])
            continue
        k=(q-1)*D
        # This is the exact squared ratio of max phase deviation to sqrt(D).
        assert d*d<=k
        L=isqrt(d*d*SC*SC//k)
        H=L+1
        seen+=1
        bounds[0]=min(bounds[0],L);bounds[1]=max(bounds[1],H)
        records.append([d*d,k])
    return {'count':seen,'zero_dispersion':zero,'sqrt_ratio_bounds':bounds if seen else None,
            'squared_values':packed(np.asarray(records,dtype=np.int64))}


def keys(out):
    for i,v in enumerate(out):
        if v[0]==0:continue
        if i<12:yield 12,i,v
        elif i<42:yield 30,i-12,v
        elif i<462:yield 420,i-42,v
        else:yield 0,i-462,v


def contraction(data):
    sums={}
    for M in (12,30,420,0):
        x,y,n=0,0,0
        for m,r,v in keys(data):
            if m==M:
                x+=abs(int(v[1]));y+=int(v[2]);n+=int(v[0])
        sums[M]=[str(Fraction(max(0,x-n),y+n)),str(min(Fraction(1),Fraction(x+n,y)))] if y else None
    return sums


def expand(a,base):
    n=a[0]
    return {**base,**dict(zip(COL,map(int,a))),'fixed_scale':SC,
            'signed_hi':int(a[1]+n),'abs_hi':int(a[2]+n),
            'linear_energy_hi':int(a[3]+n),'square_increment_hi':int(a[4]+2*n),
            'early_increment_hi':int(a[5]+2*n)}


def singles(scales,mode,truth_only=False):
    te=targets(scales);E=[x[1] for x in te];zs=[[root(e,3)] for e in E]
    if mode=='audit' and truth_only:
        p,lp,truth,own=audit_board_digest(max(E))
    else:
        p,lp,gp,truth=board(max(E),mode)
        own=digest(lp,gp)
        del gp
    X,O,h=center_stats(p,lp,truth,E,zs)
    if truth_only:
        hits=[];squares=[]
        for j,e in enumerate(E):
            use=(p>zs[j][0])&(p<=isqrt(e))
            hits.append(h[j,0,0,use])
            a=e-p[use].astype(np.int64)**2
            yes=(a>=5)&(a<=e//2)
            square=np.zeros(len(a),dtype=np.uint8)
            square[yes]=truth[a[yes]//2]
            squares.append(square)
        return own,O,hits,squares
    maxcof=max(E[i]//(zs[i][0]+1) for i in range(len(E)))
    co=alphabet(maxcof,mode)
    res=[];rows=[]
    for j,(scale,e) in enumerate(te):
        z=zs[j][0]
        ps=p[(p>z)&(p<=isqrt(e))]
        n,U,B2,B3,W=map(int,X[j,0,:5])
        assert B2==B3==0 and U==n-W
        F=np.empty(n,np.uint32)
        assert kernels().screened_half(lp,e,z,F)==n
        table,a=analyze(F,e,z,ps,np.asarray([e],np.int64),co)
        raw=h[j,0,0,(p>z)&(p<=isqrt(e))]
        reso=e%ps==0
        assert np.all(table[:,3][~reso]==raw[~reso]) and (raw[reso]<=1).all()
        assert int(raw[reso].sum())<=2 and not table[:,6].any()
        assert int(table[:,4:6].sum())==U-int(raw[reso].sum())
        sq=u=0
        for pp in ps[reso]:
            q=int(pp)
            if (e-q)==q*q and q>=5 and (q<=e//2) and lp[q//2]==0:
                sq+=1
        assert sq<=int(raw[reso].sum())
        base={'target':e,'scale':scale,'z':z,**rail(e%12),'F':n,'U':U,'resonant_U':int(raw[reso].sum()),
              'resonant_square':sq,'P2':0,'P3':0,**dict(zip(OMC[1:],map(int,O[j,1:])))}
        item={**base,'profile':packed(np.column_stack((ps,table))),
              'conductor_ledger':packed(a),'flatness':flat(ps,table),'signed_contraction':contraction(a[0])}
        for m,c,v in keys(a[0]):
            rows.append(expand(v,{'experiment':'B8-T2-single-conductor',**base,'modulus':m,'class_or_band':c}))
        res.append(item)
    return {'owner_sha256':own,'OMC':packed(O),'alpha_sha256':digest(co),'targets':res},rows


def anchored(es,z,lp,lo,bank,mode):
    co=alphabet(int(es[-1])//(z+1),mode)
    p=conductors(isqrt(int(es[-1])),mode)
    heads=[];rows=[]
    for f in (0,2,4,6,8,10):
        E=es[es%12==f]
        e=int(E[0])
        l=lp[(e-bank-lo)//2]
        F=np.ascontiguousarray(bank[(l==0)|(l>z)],dtype=np.uint32)
        ps=p[(p>z)&(p<=isqrt(e))]
        table,out=analyze(F,e,z,ps,E,co)
        omc=[]
        for d in (420,4620):
            step=d//12
            for k in range(min(step,len(E))):
                a=out[k::step].sum(axis=0)
                j=len(E[k::step]);start=int(E[k])
                separate={}
                for mod,beg,end in ((12,0,12),(30,12,42),(420,42,462),(0,462,502)):
                    piece=out[k::step,beg:end]
                    x=int(np.abs(piece[:,:,1]).sum())
                    y=int(piece[:,:,2].sum())
                    v=int(piece[:,:,0].sum())
                    separate[mod]=[str(Fraction(max(0,x-v),y+v)),
                                   str(min(Fraction(1),Fraction(x+v,y)))] if y else None
                per={'first_target':start,'J':j,'stride':d,'F_frozen':len(F),**rail(f)}
                if d==420:
                    for M,v in contraction(a).items():
                        rows.append({'experiment':'B8-T2-frozen-cell-contraction',**per,
                                     'modulus':M,'ratio_lo':v[0] if v else None,'ratio_hi':v[1] if v else None})
                omc.append({**per,'summed_count_arithmetic':packed(a),'signed_contraction':contraction(a),
                            'conductor_only_at_fixed_lag':separate})
        head={'family':f,'anchor':e,'F_frozen':len(F),'flatness':flat(ps,table),
              'conductor_histogram_columns':['p','n_p','C_p','max_scaled_deviation'],
              'conductor_histograms':packed(np.column_stack((ps,table[:,:3]))),
              'phase_cells':omc,'raw_phase_sha256':digest(out)}
        heads.append(head)
    return heads,rows
