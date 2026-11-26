"""Prospective cubic and fourth-root twin budgets on physical 6k±1 lanes."""
from fractions import Fraction
from math import isqrt

import numpy as np

from b8_common import array,band_geometry,ci,i64,native,packed,root,run
from b8_exact_log import Q,ceiling
from b8_fields import owners
from b8_goldbach import conductors,digest

COLS=['addresses','P_low','P_up','W','positive_square_lower','positive_square_upper','T4',
      'CC4','lower_prime_only','upper_prime_only','wheel_square_lower','wheel_square_upper']
ALL4=['T4','lower_composites','upper_composites','J_both','W',
      *[f'{x}_{tag}' for tag in ('lo','hi') for x in ('A','B','P_dense','P_sparse','slack','same_band_loss')],
      'chi4']
WHEEL=(1,7,11,13,17,19,23,29)
WINDOWS=[('wide',X,L) for X in (10**6,10**7,10**8,10**9) for L in (200000,2000000)]
WINDOWS += [('shell',S*S,2*S) for S in (1000,10000,100000,300000)]


def fraction(x,y):
    return str(Fraction(int(x),int(y))) if y else None


def energy(z,screened,lp,ps,shift):
    n=len(screened)
    assert n
    h=np.bincount(lp,minlength=int(ps[-1])+1)
    cnt=np.searchsorted(screened,ps.astype(np.int64)**2,'left')
    headers=ps.astype(np.int64)+shift
    fix=(headers>=ps.astype(np.int64)**2)&np.isin(headers,screened)
    np0=n-cnt-fix
    assert np.all(np0>=0)
    ans=np.zeros((len(ps),3),np.int64)
    A=[0,0];V=[0,0]
    for i,(p,M,H) in enumerate(zip(ps,np0,h[ps])):
        p,M,H=map(int,(p,M,H))
        assert p>z and H<=M
        ans[i]=p,M,H
        if not M:continue
        w=n*(p-1)
        lo=(M*Q)//w;hi=ceiling(M*Q,w)
        A[0]+=lo;A[1]+=hi
        delta=max(0,H*(p-1)-M)
        den=M*w
        V[0]+=delta*delta*Q//den;V[1]+=ceiling(delta*delta*Q,den)
    late=int(np.sum(lp!=0))
    assert late==int(h[ps].sum())
    g=[Q-A[1],Q-A[0]]
    floor=[g[0]-isqrt(A[1]*V[1])-1,g[1]-isqrt(A[0]*V[0])]
    threshold=[g[0]**2//A[1],ceiling(g[1]**2,A[0])] if min(*g,*A)>0 else None
    factor=[fraction(threshold[0],V[1]),fraction(threshold[1],V[0])] if threshold and V[0]>0 else None
    assert floor[0]*n<=(n-late)*Q
    return {'F':n,'U':late,'P2':0,'P3':0,'W':n-late,'B':A,'Vplus':V,
            'witness_fraction_floor':floor,'failure_energy':threshold,'safety_factor':factor,'profiles':packed(ans)}


def window(kind,X,L,mode):
    # The right endpoint is inclusive. For an open square shell L=2S.
    hi=X+L
    k0=ceiling(X+2,6)
    k1=(hi-1)//6
    first,last=6*k0-1,6*k1-1
    assert X<first and last+2<=hi
    lp,gp,raw,truth=owners(first,last+2,mode)
    lpf,up=lp[::3][:k1-k0+1],lp[1::3]
    coords=np.arange(first,last+1,6,np.int64)
    actual=lp==0 if mode=='native' else truth.astype(bool)
    pl,pr=actual[::3][:len(coords)],actual[1::3]
    # The ceil-minus-one convention uses the proposed physical bound.
    z3=root(hi-1,3)
    z4=root(hi,4)
    assert last+2<(z3+1)**3
    ps=conductors(isqrt(last+2),mode)
    ps=ps[ps>z3]
    orientations={}
    for i,(side,P,o,opp,shift) in enumerate((('lower_PA',pl,up,coords+2,2),('upper_PA',pr,lpf,coords,-2))):
        f=P&((o==0)|(o>z3))
        assert np.all(raw[(i==0)+3*np.flatnonzero(f)]==(o[f]!=0).astype(np.uint8))
        orientations[side]=energy(z3,opp[f],o[f],ps,shift)
    C=root(hi,3)
    a,b=band_geometry(C)
    cap=b-a+1
    d=np.zeros(18,np.int64)
    t=np.zeros((30,12),np.int64)
    fn=native('b8_t3_twin').twin
    U,B,I=[array(x) for x in (np.uint32,np.uint8,np.int64)]
    fn.argtypes=[i64]*5+[U,I,B,i64,I,I]
    fn.restype=i64
    assert fn(first,last,z4,C,cap,lp,gp,truth,int(mode=='audit'),d,t)==0
    v=dict(zip(ALL4,map(int,d)))
    W=int((pl&pr).sum())
    assert W==v['W']==v['T4']-v['lower_composites']-v['upper_composites']+v['J_both']
    assert all(x['W']==W for x in orientations.values())
    for tag,comps in (('lo','lower_composites'),('hi','upper_composites')):
        assert sum(v[x+'_'+tag] for x in ('A','B'))-v['P_dense_'+tag]-v['P_sparse_'+tag]==v[comps]+v['slack_'+tag]
    pd=v['P_dense_lo']+v['P_dense_hi'];pp=v['P_sparse_lo']+v['P_sparse_hi']
    start=v['T4']-sum(v[x+'_'+s] for x in ('A','B') for s in ('lo','hi'))
    floors={'bilateral_single_arm_union':start+pd+pp,
            'dense_with_CC':start+pd+v['J_both'],
            'dense_sparse_with_CC':start+pd+pp+v['J_both'],
            'CC_credit':v['J_both']}
    assert max(floors[k] for k in ('bilateral_single_arm_union','dense_with_CC','dense_sparse_with_CC'))<=W
    n=len(coords);p1,p2=int(pl.sum()),int(pr.sum())
    omc=[n,p1,p2,p1-W,n-p1-p2+W,W,v['chi4']]
    residues=[r for r in range(30) if t[r,0]]
    assert residues==[5,11,17,23,29]
    wheel_hits=[int(t[r,10]) for r in residues]
    assert not any(wheel_hits)
    signed_candidates={ (2+x*x)%30 for x in WHEEL }
    assert not (signed_candidates&set(WHEEL))
    return {'kind':kind,'X':X,'L':L,'first_k':k0,'last_k':k1,'physical_clip':[first,last+2],
            'z3':z3,'z4':z4,'c':C,'dense_cap':cap,'owner_sha256':digest(lp,gp,raw),
            'OMC':omc,'R2':orientations,'H1':v,'floors':floors,'physical_rail_columns':COLS,
            'physical_rails':{r:t[r].tolist() for r in residues},
            'signed_wheel':{'wheel':list(WHEEL),'struck_image':sorted(signed_candidates),'immune_count':8},
            'positive_upper_square_count':int(t[:,5].sum()),'wheel_upper_square_count':int(t[:,11].sum()),
            'positive_lower_square_count':int(t[:,4].sum())}


def build(cfg,cust):
    rows=[];records=[]
    for kind,X,L in cfg['windows']:
        r=window(kind,X,L,'native')
        h={k:r[k] for k in ('kind','X','L','z3','z4','c','dense_cap','positive_upper_square_count',
                           'positive_lower_square_count','wheel_upper_square_count')}
        rows.append({'experiment':'B8-T3-H1',**h,**r['H1'],**r['floors'],
                     **dict(zip(('W_win','P_low','P_up','A_miss','CC','W','chi4'),r['OMC']))})
        for lane,values in r['physical_rails'].items():
            rows.append({'experiment':'B8-T3-rail',**h,'lower_residue_mod30':lane,**dict(zip(COLS,values))})
        for key,a in r['R2'].items():
            row={'experiment':'B8-T3-R2',**h,'orientation':key,**{k:a[k] for k in ('F','U','P2','P3','W')}}
            for k,v in a.items():
                if isinstance(v,list):
                    for side,val in zip(('lo','hi'),v):
                        row[k+'_'+side]=val if k=='safety_factor' else fraction(val,Q)
            rows.append(row)
        records.append(r)
        print('twin',kind,X,L,r['OMC'][5],r['floors']['dense_sparse_with_CC'],flush=True)
    return {'fixed_scale':Q,'windows':records},rows,None


def audit(cfg,res,state):
    n=0;errs=0
    for r in res['windows']:
        x=window(r['kind'],r['X'],r['L'],'audit')
        errs+=int(x!=r)
        n+=r['OMC'][0]
    return {'audited_windows':len(res['windows']),'audited_twin_slots':n,'soundness_violations':errs}


if __name__=='__main__':
    run('b8_t3',build,audit,{'windows':WINDOWS},{'windows':WINDOWS[:1]+WINDOWS[-1:]})
