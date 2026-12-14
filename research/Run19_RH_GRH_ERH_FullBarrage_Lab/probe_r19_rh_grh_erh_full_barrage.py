"""Run 19 v2.2.0 research replay. Physical source placement, species, and rational arithmetic."""
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
import hashlib
import importlib.util
import json
import math
import subprocess
import sys

import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SEALED_LEAN = '971b2f96fe67ce58cfeb149c79ec7396445279a7'
SEALED_RESEARCH = 'd7b3192bfbf4ad4587a270f00d461cd5e3bdec77'
R18DIR = 'research/Run18_ChiralCatalan_FactorialReflection_Lab'
R18PROBE = R18DIR+'/probe_r18_chiral_catalan_reflection.py'
NAMES19 = ('UNIT','P_A','P_B','SQ_A','SQ_B','SQ_SQ','C_A','SQ_A_C_A',
           'SQ_B_C_A','C_C','P_SQ','P_C','SQ_C','P_SQ_C')
CHANNEL19 = ('mobius_zeta','catalan_L','invL_chi_neg4','invL_chi_pos12')


def git_blob(revision, path):
    return subprocess.check_output(['git','-C',str(ROOT),'show',revision+':'+path])


def load_native18():
    # The lab runs with -B. Compare the sole imported physical producer to the sealed copy.
    if not sys.dont_write_bytecode:
        raise RuntimeError('Run with python3 -B for isolated research')
    path=ROOT/R18PROBE
    assert path.read_bytes()==git_blob(SEALED_RESEARCH,R18PROBE)
    spec=importlib.util.spec_from_file_location('r18_physical',path)
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


r18=load_native18()
b_pulse_z=r18.b_pulse_z


@lru_cache(maxsize=1)
def wave19(k,T):
    """Full physical n=0..T arrays; zero is an unsampled sentinel.

    Unsigned accumulation of the upper-band volume is necessary at the last m=64
    address, where its exact value is one above the largest signed int64.
    """
    d=np.arange(T+1,dtype=np.uint64)
    tri=np.cumsum(d)
    pre=tri-d
    square=pre+pre+d
    previous_square=np.empty_like(square)
    previous_square[0]=0
    previous_square[1:]=square[:-1]
    upper=np.cumsum(previous_square+previous_square+square)
    fold_steps=previous_square+tri
    fold_steps[1:]-=1
    half=np.cumsum(fold_steps)
    block=half+half
    volume=upper+pre
    assert T<=2097152 and np.all(volume>=block) and np.array_equal(volume-block,d)
    if T==2097152:
        assert int(volume[-1])==1<<63
    shapes=(tri,square,block,volume)
    lo=np.zeros(T+1,dtype=np.int64)
    hi=lo.copy()
    for start in range(1,T+1,32768):
        end=min(T+1,start+32768)
        bits,l,u=r18.kflex_atoms(d[start:end],k,shapes)
        lo[start:end],hi[start:end]=l,u
    # A Python-int total avoids an unobserved overflow in the validation itself.
    assert int(hi.max())*1024<1<<63
    assert sum(int(hi[i:i+1024].sum()) for i in range(0,len(hi),1024))<1<<62
    return bits,lo,hi


def build_species(data):
    H=data.high
    addr=np.arange(H+1)
    omega=np.zeros(H+1,np.int8)
    total=omega.copy()
    depth=omega.copy()
    rest=np.ones(H+1,np.int64)
    fields=np.zeros((5,H+1),np.int8)
    for j in range(1,H.bit_length()):
        start=1<<j
        end=min(H+1,2*start)
        sl=slice(start,end)
        q=data.lpf[sl]
        co=addr[sl]//q
        same=(q==data.lpf[co])
        e=np.where(same,depth[co]+1,1)
        depth[sl]=e
        rest[sl]=np.where(same,rest[co],co)
        w=e%2
        cb=np.minimum(w,e//2)
        sq=e//2-cb
        sqi=np.minimum(1,sq)
        fields[:,sl]=fields[:,rest[sl]]+np.array([w-cb,sqi,cb,sqi*cb,sq])
        omega[sl]=omega[co]+(~same)
        total[sl]=1+total[co]
    k,j,ell,s,B=fields
    j0=j-s
    # In this order np.select implements the disjoint leaves of classify5Tuple.
    species=np.select([(k+j+ell)==0,(j+ell==0)&(k==1),j+ell==0,
                       (k+ell==0)&(j==1)&(B==1),(k+ell==0)&(j==1),k+ell==0,
                       (k+j0==0)&(ell==1)&(s==0),(k+j0==0)&(ell==1)&(B==1),
                       (k+j0==0)&(ell==1),k+j0==0,ell==0,j0==0,k==0],
                      range(13),default=13).astype(np.uint8)
    mu=np.where(species<3,np.where(omega%2,-1,1),0).astype(np.int8)
    mu[0]=0
    assert np.array_equal(mu,data.mu) and np.array_equal(total,k+2*B+3*ell)
    assert np.array_equal(omega,k+j+ell-s)
    data.mu,data.omega,data.big_omega,data.species=mu,omega,total,species
    return fields


def bind_spine(data):
    # Rsq=1; (q/D,u/D) are the exact two real coordinates, D=q*q+u*u.
    # Under the signed switch the x-coordinate changes sign. Both charts
    # have radius squared 1/D, so inversion recovers both integer numerators.
    H=data.high
    data.owner0=np.zeros(H+1,np.int32)
    data.owner_cof=np.zeros(H+1,np.int32)
    hist=np.zeros((14,5,4,2),np.int64)
    witness={}
    checks=0
    for start in range(1,H+1,32768):
        n=np.arange(start,min(H+1,start+32768))
        p=data.lpf[n]
        q=np.where((p==n)|(n==1),1,p)
        u=n//q
        D=q*q+u*u
        radius_gap=1+n*n-D
        assert np.array_equal(radius_gap,(q*q-1)*(u*u-1))
        outer=radius_gap>0
        assert np.array_equal(outer,(p!=n)&(n!=1))
        # Cancel common D first in the inverse. Direct Fraction checks below
        # independently evaluate both chart coordinates and the quartic identity.
        source=np.where(outer,q,0)
        data.owner0[n]=source
        data.owner_cof[n]=u
        assert np.all(np.where(outer,source,1)*u==n)
        assert np.all(q*q<=n)
        phase=(data.big_omega[q]+3*data.big_omega[u])%4
        rail=np.take([4,0,4,4,4,1,4,2,4,4,4,3],n%12)
        idx=(((data.species[n].astype(np.int64)*5+rail)*4+phase)*2+outer)
        hist+=np.bincount(idx,minlength=560).reshape(14,5,4,2)
        for ix in sorted(set([0,len(n)-1]+[int(np.argmax(data.species[n]==c)) for c in range(14)])):
            N,P,U,den=map(int,(n[ix],q[ix],u[ix],D[ix]))
            X,Y=Fraction(P,den),Fraction(U,den)
            rad=X*X+Y*Y
            assert rad*rad==X*Y/N and rad==Fraction(1,den)
            assert (X/rad,Y/rad)==(P,U)
            assert rad*rad==(-X)*Y/(-N)
            assert ((-X)*(-X)+Y*Y)==rad and ((-X)/rad,Y/rad)==(-P,U)
            nm=NAMES19[int(data.species[N])]
            witness.setdefault(nm,[N,P,U,str(X),str(Y),str(rad),int(phase[ix])])
            checks+=1
    assert hist.sum()==H and len(witness)==len(np.unique(data.species[1:]))
    return {'rows':H,'axes':['ExactSpecies14','R1 R5 R7 R11 nonunit','mod4PhaseBin(q,u)','outer_lobe_0_or_1'],
            'names':NAMES19,'table':hist.tolist(),'witness_n_q_u_X_Y_radius2_phase':witness,
            'fraction_chart_checks':checks,'radius_convention':'Rsq=1, unit factor pair on primes; owner0=0 is a grouping label only'}


def positional_flicker(data, fields):
    """Reconstruct the nonunit positional ledger by canonical (p, shell cofactor, depth).

    For small p enumerate strict earlier-shell cofactors. Above the square cutoff,
    invert the same finite enumeration to visit large p in batches at fixed cofactor.
    """
    H=data.high
    n=np.arange(H+1,dtype=np.int64)
    primes=n[(data.lpf==n)&(n>=2)]
    limit=math.isqrt(H)
    prior=primes[primes<=limit]
    future=primes[primes>limit]
    seen=np.zeros(H+1,np.int8)
    placed=np.ones(H+1,np.int32)
    shell=np.ones_like(placed)
    depths=np.zeros_like(seen)
    max_e=H.bit_length()
    registers=[None]
    for e in range(1,max_e+1):
        def D(i):
            return int(i<=e)
        cb=sum(D(2*i+1)-D(2*i+2) for i in range(1,max_e+1))
        registers.append(np.array([D(1)-D(2),D(2)-D(3)+D(4),cb,cb-D(3)+D(4),
                            sum(D(2*i) for i in range(1,max_e+1))-cb],dtype=np.int8)[:,None])
    def emit(p,c,power,e):
        x=c*power
        size=len(x)
        if size==0:
            return
        parents=np.broadcast_to(c,x.shape)
        assert np.all(data.gpf[parents]<p)
        assert np.all(b_pulse_z(x,power)==1) and not np.any(b_pulse_z(parents,p))
        assert np.all(fields[:,x]==fields[:,parents]+registers[e])
        assert np.all(data.mu[x]==(-data.mu[parents] if e==1 else 0))
        seen[x]+=1
        placed[x]=p
        shell[x]=c
        depths[x]=e
    for p0 in prior:
        p=int(p0)
        c=n[1:H//p+1]
        c=c[data.gpf[c]<p]
        e,power=1,p
        while power<=H:
            c=c[:np.searchsorted(c,H//power,side='right')]
            emit(p,c,power,e)
            e+=1
            power*=p
    for c in range(1,H//(limit+1)+1):
        ps=future[:np.searchsorted(future,H//c,side='right')]
        emit(ps,c,ps,1)
    assert np.all(seen[2:]==1) and np.array_equal(placed[2:],data.gpf[2:])
    # Compare the actual WaveSet placement, at each n, with the physical grid.
    stats=[]
    for j,F,begin,end,*_ in data.tiles:
        i=n[max(2,begin):end+1]
        t,r=np.divmod(i,F)
        pp=placed[i].astype(np.int64)
        ee=depths[i]
        gen=shell[i].astype(np.int64)
        for depth in range(1,int(ee.max(initial=0))+1):
            m=ee>=depth
            gen[m]*=pp[m]
        assert np.all(gen==t*F+r)
        stats.append([j,F,len(i),int(np.count_nonzero(ee==1)),int(np.count_nonzero(ee>1))])
    data.gpf=placed
    return {'rows':H-1,'max_exponent':int(depths.max()),'rungs_j_F_rows_single_deep':stats,
            'convention':'W=1, all n from 2 through H. Every exact shell precursor c, prime p and depth e reconstructs the same physical address, five RSC registers and Mobius sign as the first-source ledger.'}


def make_data(H=2097152):
    data=r18.PhysicalData(H)
    fields=build_species(data)
    replay=positional_flicker(data,fields)
    spine=bind_spine(data)
    spine["positional_flicker"]=replay
    return data,spine


def tracks19():
    anchors=[x for x in r18.tracks18() if not x[0].startswith('quartic') and x[0]!='primorial-2310']
    quartic=[]
    for m in (8,12,16,24,32,40,48,64):
        k=420*m*m*m*m
        quartic.append((f'quartic-{m}',k,math.isqrt(4*k-1)+1,8*m*m*m))
    return quartic+anchors


def frontier19(data,old18):
    results=[]
    for m in (24,32,40,48,64):
        k=420*m*m*m*m
        T=8*m*m*m
        V=math.isqrt(4*k-1)+1
        bits,lo,hi=wave19(k,T)
        n=np.arange(1,T+1)
        unit=1<<bits
        p=data.gpf[n]
        late=p>V
        prime=data.species[n]==1
        missing=late&~prime
        cof=n//p
        chi4=np.take([0,1,0,-1],n%4)
        chi3=np.take([0,1,-1],n%3)
        mu=data.mu[n]
        _,F=r18.ruler(V)
        wave,slot=np.divmod(n,F)
        fq,fr=np.divmod(F,p)
        car,rm=np.divmod(wave*fr+slot,p)
        assert np.all(rm==0) and np.all(n==p*(fq*wave+car))
        cuts=sorted({1,math.isqrt(V),T//11,T//7,T//5,T//3,T//2,V-1,V,T})
        groups={int(c):np.flatnonzero(missing & (cof==c)) for c in np.unique(cof[missing])}
        row={'m':m,'k':k,'T':T,'V':V,'rung_anchor':F,'tick_denominator':unit,'channels':{}}
        baseline=next((a for a in old18['A1_A2'] if a['m']==m),None)
        for name,sgn in zip(CHANNEL19,(mu,chi4,mu*chi4,mu*chi3*chi4)):
            l=np.where(sgn>0,lo[1:],np.where(sgn<0,-hi[1:],0))
            h=np.where(sgn>0,hi[1:],np.where(sgn<0,-lo[1:],0))
            def mass(mask):
                return [int(l[mask].sum()),int(h[mask].sum())]
            stages={key:r18.scale_record(mass(mask),unit,m,k) for key,mask in (
                ('raw',~late),('admitted',~missing),('completed',slice(None)),('discrepancy',missing))}
            assert [stages['admitted']['ticks'][i]+stages['discrepancy']['ticks'][i] for i in (0,1)]==stages['completed']['ticks']
            ledger={}
            for c,idx in groups.items():
                rows=[]
                rem=p[idx]%12
                for rail in (1,5,7,11,None):
                    keep=rem==rail if rail else ~np.isin(rem,[1,5,7,11])
                    ii=idx[keep]
                    rows.append([len(ii),int((sgn[ii]>0).sum()),int((sgn[ii]<0).sum()),*mass(ii)])
                ledger[str(c)]=rows
            assert [sum(x[3+i] for rows in ledger.values() for x in rows) for i in (0,1)]==stages['discrepancy']['ticks']
            if baseline:
                prev=baseline['channels'][name]
                assert all(stages[key]['ticks']==prev[key]['ticks'] for key in stages)
                assert ledger==prev['cofactor_owner_rails']
            stages['cofactor_owner_rails']=ledger
            by_slot={}
            for c,idx in groups.items():
                classes=b19_rail(n[idx])
                items=[]
                for rail in range(5):
                    ii=idx[classes==rail]
                    items.append([len(ii),int((sgn[ii]>0).sum()),int((sgn[ii]<0).sum()),*mass(ii)])
                by_slot[str(c)]=items
            stages['cofactor_physical_rails']=by_slot
            stages['prefix_wave0_tail']=[mass((wave==0)&~late),mass((wave>0)&~late)]
            stages['milestone_P_raw_admitted']= [[P,*mass(p<=P),*mass((p<=P)|prime)] for P in cuts]
            row['channels'][name]=stages
        if m==64:
            row['boundary']={'stated_V':167886,'formula_V':V,'square_differences':[4*k-(V-1)*(V-1),V*V-4*k],
                             'species_at_V':NAMES19[int(data.species[V])],'LPF':int(data.lpf[V]),
                             'GPF':int(data.gpf[V]),'number_of_rows_with_owner_V':int((p==V).sum())}
        results.append(row)
    return results

# Run 19 B. Ramp-weighted Möbius flux and Gaussian norm blocks.
import base64
import zlib


def b19_pack(columns, fields):
    """Delta columns independently so physical owner and wave keys remain lossless."""
    buffers, widths = [], []
    assert len(columns) == len(fields.split()) and len({len(c) for c in columns}) == 1
    for values in columns:
        diff = np.diff(np.asarray(values,dtype=np.int64),prepend=np.int64(0))
        low,high = int(diff.min(initial=0)),int(diff.max(initial=0))
        width = next(w for w in (1,2,4,8) if -(1 << (8*w-1)) <= low and high < (1 << (8*w-1)))
        widths.append(width)
        buffers.append(diff.astype('<i'+str(width)).tobytes())
    packed = base64.b64encode(zlib.compress(b''.join(buffers),1)).decode('ascii')
    return {'fields':fields,'rows':len(columns[0]),'signed_le_widths':widths,'delta_columns_zlib_base64':packed}


def b19_groups(key,*values):
    order = np.argsort(key,kind='stable')
    keys = key[order]
    first = np.r_[0,np.flatnonzero(keys[1:]!=keys[:-1])+1]
    return (keys[first],) + tuple(np.add.reduceat(np.asarray(v,dtype=np.int64)[order],first) for v in values)


def b19_rail(n):
    return np.array([4,0,4,4,4,1,4,2,4,4,4,3],dtype=np.int64)[n%12]


def b19_shear(n,q,A):
    t,r = np.divmod(n,A)
    up,phase = np.divmod(A,q)
    carry,rem = np.divmod(t*phase+r,q)
    u = t*up+carry
    assert np.array_equal(n,t*A+r) and np.array_equal(n,q*u+rem)
    assert np.all(rem==0) and np.all(n//q-(n-1)//q==1)
    return t,r,u


def b19_wave(flux):
    h,g = flux
    residual = g-h
    return {'head':int(h.sum()),'last_prime':int(g.sum()),'target':int(residual.sum()),
            'head_abs_plus_last_prime_abs':int(np.abs(h).sum()+np.abs(g).sum()),
            'cross_arm_l1_credit':int((np.abs(h)+np.abs(g)-np.abs(residual)).sum()),
            'shared_negative_mass':int(np.minimum(np.maximum(-h,0),np.maximum(-g,0)).sum()),
            'residual_l1':int(np.abs(residual).sum())}


def b19_floor(data):
    recorded = [(53957,27345,685,1418,-733),(13731980,6873739,-216301,-200803,-15498),
                (351831784,175910997,-5616439,-5626229,9790),
                (3514075244,1757388000,-51674805,-50974049,-700756),
                (20945104593,10473421796,-276736609,-274997610,-1738999)]
    rows=[]
    for m in range(1,7):
        A=420*m*m*m*m
        y=math.isqrt(A)
        mu=np.asarray(data.mu[:A+1],dtype=np.int64)
        n=np.flatnonzero(mu[1:])+1
        q=np.asarray(data.lpf[n],dtype=np.int64)
        g=np.asarray(data.gpf[n],dtype=np.int64)
        assert q[0]==1 and g[0]==1
        weight=A-n
        upper=(g>y)
        assert np.all((n[upper]//g[upper])<g[upper])
        head=np.where(upper,0,mu[n]*weight)
        last=np.where(upper,mu[n//g]*weight,0)
        assert np.array_equal(last-head,-mu[n]*weight)
        odd=int(weight[mu[n]<0].sum())
        squarefree=int(weight.sum())
        F=int(head.sum()-last.sum())
        assert F==squarefree-2*odd==int(np.cumsum(mu[1:A]).sum())
        divisors=np.arange(1,y+1,dtype=np.int64)
        u=A//(divisors*divisors)
        assert squarefree==int(np.sum(mu[divisors]*(A*u-divisors*divisors*u*(u+1)//2)))
        # Independent per-prime K evaluation from prefix divisor count and first moment.
        smooth=n[~upper]
        signs=np.r_[0,np.cumsum(mu[smooth])]
        addr=np.r_[0,np.cumsum(mu[smooth]*smooth)]
        prime=g[upper & (n==g)]
        pos=np.searchsorted(smooth,A//prime,side='right')
        kq=A*signs[pos]-prime*addr[pos]
        kg,amount=b19_groups(g[upper],last[upper])
        assert np.array_equal(kg,prime) and np.array_equal(amount,kq)
        if m<=len(recorded):
            assert (squarefree,odd,int(head.sum()),int(last.sum()),F)==recorded[m-1]
        rail=b19_rail(n); waves=[]
        for anchor in (24,120,720,900):
            t,r,co=b19_shear(n,q,anchor)
            assert np.array_equal(co*q,n) and np.array_equal(t*anchor+anchor-r+n,(2*t+1)*anchor)
            # The second arm physically reads n=d*g. Its source g exceeds the square frontier.
            _,_,dg=b19_shear(n[upper],g[upper],anchor)
            assert np.all(dg<=y) and np.all(mu[dg]!=0)
            cell=(t*5+rail)*(A+1)+q
            kk,h,j,ch,cj=b19_groups(cell,head,last,~upper,upper)
            wrail,owner=np.divmod(kk,A+1)
            wave,rc=np.divmod(wrail,5)
            bywave=b19_groups(wave,h,j)
            railkey,rh,rj=b19_groups(rail,head,last)
            wcredit=b19_wave(bywave[1:]); cellcredit=b19_wave((h,j))
            assert wcredit['target']==cellcredit['target']==2*odd-squarefree
            waves.append({'anchor':anchor,'wave_flux':wcredit,'wave_rail_owner_flux':cellcredit,
                'first_wave':[int(bywave[1][0]),int(bywave[2][0])],
                'tail_waves':[int(head.sum()-bywave[1][0]),int(last.sum()-bywave[2][0])],
                'wave_table':b19_pack(bywave,'wave head last_prime'),
                'rail_table':[[int(x),int(a),int(b),int(b-a)] for x,a,b in zip(railkey,rh,rj)],
                'cells':b19_pack((wave,rc,owner,ch,cj,h,j),'wave rail owner head_count last_count head last_prime')})
        denom=A*A*A
        rows.append({'m':m,'A':A,'square_frontier':y,'Q':squarefree,'O':odd,'F':F,'target_2O_minus_Q':-F,
            'normalized_exact_rational_over_sqrt105':str(Fraction(-F,2*m*m*A)),
            'normalized_squared':str(Fraction(F*F,denom)),'normalized_display':(-F/A)/math.sqrt(A),
            'K1':int(head.sum()),'sum_Kq':int(last.sum()),'normalized_K1_over_A2':str(Fraction(int(head.sum()),A*A)),
            'ratio_to_shared_main_model_display':[-2*int(z)*math.log(A)*math.log(A)/(A*A) for z in (head.sum(),last.sum())],
            'all_prime_rows':b19_pack((prime,kq),'gpf_prime Kq'),'waves':waves})
    # One ordered support catalog regenerates all physical (q,u) in every smaller clip.
    catalog=b19_pack((n,q,g,mu[n]),'n least_source largest_source mu')
    return {'rows':rows,'squarefree_support_catalog':catalog,'rail_codes':['R1','R5','R7','R11','nonunit'],
            'unit_owner':1,'shared_main_model':'-A*A/(2 log(A)^2), evaluated descriptively; no fit. shared_negative_mass is the common negative magnitude per group; cross_arm_l1_credit includes both positive and negative common signs.',
            'physical_rule':'For every catalog n<=A, first owner q, u=n//q, g=largest_source. If g<=sqrt(A), head=mu(n)(A-n); else last_prime=mu(n/g)(A-n). The unit uses the unit divisor 1. target=last_prime-head. Wave signed normalization uses exactly the same A*sqrt(A) for each printed wave numerator.'}


def b19_owner_blocks(n,q,signed,M,cut,X):
    wave,slot,u=b19_shear(n,q,M)
    assert np.array_equal(M*wave+M-slot, (2*wave+1)*M-n)
    rail=b19_rail(n); qr=b19_rail(q)
    groups=[]
    for width in (2,4,8,'q'):
        stride=q if width=='q' else width
        bi=wave//stride
        key=q*(X+1)+bi
        cell,net,raw,count=b19_groups(key,signed,np.abs(signed),np.ones_like(signed))
        own,block=np.divmod(cell,X+1)
        stride_per=own if width=='q' else width
        lo=block*stride_per*M
        hi=(block+1)*stride_per*M-1
        complete=(lo>cut)&(hi<=X)
        assert int(net.sum())==int(signed.sum()) and int(raw.sum())==int(np.abs(signed).sum())
        groups.append({'W':width,'signed':int(net.sum()),'L1_after':int(np.abs(net).sum()),
            'extra_L1_credit':int(raw.sum()-np.abs(net).sum()),'occupied_blocks':len(net),
            'fully_physical_blocks':int(complete.sum()),'complete_tuple':[int(net[complete].sum()),
                int(raw[complete].sum()),int(np.abs(net[complete]).sum())],
            'clipped_tuple':[int(net[~complete].sum()),int(raw[~complete].sum()),int(np.abs(net[~complete]).sum())],
            'blocks':b19_pack((own,block,count,raw,net),'owner wave_block row_count L1 signed')})
    key=q*5+rail
    cell,net,raw,count=b19_groups(key,signed,np.abs(signed),np.ones_like(signed))
    own,rc=np.divmod(cell,5)
    balance=[]
    for category,mask in [('ramified_two',q==2),('LPF_R1',qr==0),('LPF_R5',qr==1)]:
        balance.append([category, [[int(signed[mask&(rail==j)].sum()),int(np.abs(signed[mask&(rail==j)]).sum()),
                                   int(np.count_nonzero(mask&(rail==j)))] for j in range(5)]])
    assert np.all((q==2)|(q%4==1))
    return {'widths':groups,'owner_rail_table':b19_pack((own,rc,count,raw,net),'owner rail row_count L1 signed'),
            'owner_bank_rail_signed_abs_count':balance,'residual_addresses':b19_pack((n,signed),'n signed')}


def b19_gauss(data,old18):
    samples=(5040,10000,27000,40320,100000,518400)
    maxx=samples[-1]
    table=np.arange(maxx+1,dtype=np.int64)
    owner=np.asarray(data.lpf[:maxx+1],dtype=np.int64)
    mu=np.asarray(data.mu[:maxx+1],dtype=np.int64)
    mult=np.zeros_like(table); mult[1]=1
    low=2
    while low<=maxx:
        ix=table[low:min(maxx+1,2*low)]
        q=owner[ix]; parent=ix//q
        valid=(mu[ix]!=0)&((q==2)|(q%4==1))
        mult[ix]=np.where(valid,mult[parent]*(1+(q!=2)),0)
        low+=low
    content=[]
    for h in range(1,math.isqrt(maxx)+1,2):
        if not mu[h]:continue
        parts=[]
        j=h
        while j>1:
            p=int(owner[j]);parts.append(p);j//=p
        content.append((h*h,1 if h%4==1 else -1,parts))
    old={r['X']:r for r in old18['A3']['rows']}
    rows=[]
    for X in samples:
        cut,_,_,_=r18._a3_cube_floor(X)
        n=table[1:X+1][mult[1:X+1]>0]
        ys=X//n; sm=np.zeros_like(n)
        for h2,chi,hprimes in content:
            if h2>X:break
            j=int(np.searchsorted(n,X//h2,side='right'))
            ns=n[:j]; flags=(ys[:j]//h2)%4
            live=(flags==1)|(flags==2)
            for p in hprimes:
                live&=(ns//p-(ns-1)//p==0)
            sm[:j]+=chi*live
        w=mu[n]*mult[n]*sm
        small=int(w[n<=cut].sum()); large=int(w[n>cut].sum())
        assert int(mu[1:X+1].sum())==small+large==old[X]['Mertens']
        assert small==old[X]['small']['signed'] and large==old[X]['large']['signed']
        xrow={'X':X,'cube_floor':cut,'small':small,'large':large,'abs_large_over_sqrt_X':abs(large)/math.sqrt(X),
              'normalized_square':str(Fraction(large*large,X)),'tiles':[]}
        active_band=n>cut
        n=n[active_band]; w=w[active_band]
        q=owner[n]; source=np.zeros(X+1,dtype=np.int64); source[n]=w
        xrow['source_n_weight']=b19_pack((n,w),'n weight')
        for ref in old[X]['tiled']:
            M=ref['M']
            wave,slot,co=b19_shear(n,q,M)
            partner=wave*M+M-slot
            clipped=(partner>cut)&(partner<=X)&(slot!=0)&(partner!=n)&(w!=0)
            mate=np.zeros_like(n)
            mate[clipped]=source[partner[clipped]]
            opposed=(mate*w<0)
            # Keep the difference at the stronger original endpoint; equal magnitudes disappear.
            after=np.where(opposed,np.sign(w)*np.maximum(np.abs(w)-np.abs(mate),0),w)
            survivors=after!=0
            raw=int(np.abs(w).sum()); l1=int(np.abs(after).sum())
            assert int(after.sum())==large==ref['signed']
            assert raw==ref['unsigned_before'] and l1==ref['unsigned_after']
            assert int(opposed.sum())==2*ref['opposite_pairs']
            assert int(np.count_nonzero(mate*w>0))==2*ref['same_sign_pairs']
            strict=np.flatnonzero(opposed & (np.abs(w)>np.abs(mate)))
            unequal=None if not len(strict) else [int(v[strict[0]]) for v in (n,partner,w,mate,after)]
            detail=b19_owner_blocks(n[survivors],q[survivors],after[survivors],M,cut,X)
            xrow['tiles'].append({'M':M,'original_L1':raw,'post_reflection_L1':l1,
                'opposite_pairs':ref['opposite_pairs'],'same_sign_pairs':ref['same_sign_pairs'],
                'stronger_endpoint_example_n_partner_w_mate_residual':unequal,
                'post_signed':large,'surviving_address_count':int(survivors.sum()),'post_owner':detail})
        rows.append(xrow)
    return {'rows':rows,'assignment':'Each opposite pair cancels min(abs(w),abs(mate)) at both addresses; its remaining difference belongs to the stronger endpoint. Same-sign rows retain their original coordinates.',
            'LPF':'Every prime norm retains its actual q=n and u=1; a separate prime bucket would merge different owners.',
            'physical_coordinates':'Decode residual_addresses (n,signed) and look up least_source q in S1.squarefree_support_catalog; divide to recover (u=n//q,t=n//M,r=n%M,partner=t*M+M-r).',
            'blocks':'W counts physical M-waves from zero; report each occupied (q,wave//W), W=q uses that same LPF. A complete block lies wholly in (cube_floor,X]. L1 sums absolute bucket totals.'}


def run19_b(data,old18):
    s1=b19_floor(data)
    s4=b19_gauss(data,old18)
    wins=[w['extra_L1_credit']>0 for r in s4['rows'] for t in r['tiles'] for w in t['post_owner']['widths']]
    return {'S1':s1,'S4':s4,'encoding':'Each packet lists field order, row count and column widths. Base64-decode then zlib-decompress. For each field in order, read rows signed little-endian integers of the indicated byte width, cumulative-sum within that field to decode.',
            'checks':{'S1_both_fluxes_and_independent_square_absorber':True,
                      'S4_every_sealed_tiled_ledger_and_signed_total':True},
            'gates':{'B2_all_widths_gain_beyond_reflection':all(wins),
                     'B1_all_six_target_nonnegative':all(r['target_2O_minus_Q']>=0 for r in s1['rows'])}}


# Run 19 A1. Tables carry signed physical Taylor remainders and separate majorant certificates.
def a19_packed(matrix):
    import base64, zlib
    a=np.ascontiguousarray(matrix,dtype='<i8')
    rows,cols=a.shape
    raw=a.T.copy().view(np.uint8).reshape(cols,rows,8).transpose(0,2,1).tobytes()
    return {'shape':[rows,cols],'data':base64.b64encode(zlib.compress(raw,1)).decode('ascii')}


def a19_unpack(record):
    import base64,zlib
    rows,cols=record['shape']
    a=np.frombuffer(zlib.decompress(base64.b64decode(record['data'])),np.uint8).reshape(cols,8,rows)
    return np.ascontiguousarray(a.transpose(0,2,1)).view('<i8').reshape(cols,rows).T


def a19_groups(keys,columns,ordered=False):
    if not len(keys): return np.empty((0,1+len(columns)),dtype=np.int64)
    if ordered:
        order=None
    else:
        order=np.argsort(keys,kind='stable')
        keys=keys[order]
    starts=np.r_[0,np.flatnonzero(keys[1:]!=keys[:-1])+1]
    out=[keys[starts]]
    for c in columns:
        out.append(np.add.reduceat(c if order is None else c[order],starts,dtype=np.int64))
    return np.column_stack(out)


def a19_chan(n,mu,ch):
    if ch=='mobius_zeta': return mu.copy()
    if ch=='invL_chi_neg4': chars=(0,1,0,-1)*3
    else: chars=(0,1,0,0,0,-1,0,-1,0,0,0,1)
    return mu*np.asarray(chars,dtype=np.int8)[n%12]


def a19_atoms(k,V,U):
    bits,wlo,whi=wave19(k,U)
    scale=1<<bits
    n=np.arange(V+1,U+1,dtype=np.int64)
    lo=wlo[V+1:U+1]; hi=whi[V+1:U+1]
    f=np.fromiter((scale//(v*v) for v in range(V+1,U+1)),np.int64,count=U-V)
    f1=np.fromiter((k*scale//(v*v*v*v) for v in range(V+1,U+1)),np.int64,count=U-V)
    # h=1 exact remainder is negative; the arrays store its positive magnitude.
    lh=np.maximum(0,f-hi); uh=np.maximum(0,f+1-lo)
    # h=2 exact remainder is positive. Use raw subtraction, preserving dependence on f.
    ll=np.maximum(0,lo-f-1+f1); uu=np.maximum(0,hi-f+f1+1)
    assert np.all(lh<=uh) and np.all(ll<=uu)
    return n,bits,((lh,uh),(ll,uu))


def a19_reflection(data,n,V,A,ch,s):
    rem=n%A
    partner=n+A-rem-rem
    inside=(rem!=0)&(partner>V)&(partner<n)
    b=np.flatnonzero(inside); a=partner[b]-(V+1)
    eligible=(s[a]!=0)&(s[b]!=0); a=a[eligible]; b=b[eligible]
    opposite=s[a]!=s[b]
    same_mu=data.mu[n[a]]==data.mu[n[b]]
    # χ+12 is even: the extra 12-multiple reflection controls preserve its sign.
    flip=ch=='invL_chi_neg4' or (ch=='invL_chi_pos12' and A%12==6)
    if flip: assert np.array_equal(opposite,same_mu)
    if ch=='invL_chi_pos12' and A%12==0: assert np.array_equal(opposite,~same_mu)
    lp=data.owner0[n[a]]==0; rp=data.owner0[n[b]]==0
    half=(s!=0)
    left=a[opposite]; right=b[opposite]
    half[left]=False; half[right]=False
    surv=np.flatnonzero(half)
    counts={'supported_rows':int(np.count_nonzero(s)),'classically_supported_pairs':len(a),
            'opposite_pairs':len(right),'same_sign_pairs':len(a)-len(right),
            'prime_prime_supported':int((lp&rp).sum()),'prime_prime_opposite':int((lp&rp&opposite).sum()),
            'mixed_prime_composite_opposite':int(((lp^rp)&opposite).sum()),
            'composite_composite_opposite':int((~lp&~rp&opposite).sum()),
            'equal_Omega_parity_supported':int(same_mu.sum()),'equal_Omega_parity_opposite':int((same_mu&opposite).sum()),
            'character_flips':flip,'survivors':len(surv)}
    # Keep the different singleton mechanisms separate, including a zero-mu partner.
    sn=n[surv]; r=sn%A; mate=sn+A-r-r
    clipped=(mate<=V)|(mate>n[-1]); seam=(r==0)|(r+r==A)
    valid=~(clipped|seam)
    core=surv[valid]; peer=mate[valid]-(V+1)
    holes=int(np.count_nonzero(data.mu[n[peer]]==0))
    char_void=int(np.count_nonzero((s[peer]==0)&(data.mu[n[peer]]!=0)))
    counts.update({'square_hole_singletons':holes,'character_hole_singletons':char_void,
                   'seam_singletons':int(seam.sum()),'clip_singletons':int((clipped&~seam).sum()),
                   'zero_mu_addresses_with_zero_mass':int(np.count_nonzero(data.mu[n]==0))})
    assert len(surv)==2*counts['same_sign_pairs']+holes+char_void+counts['seam_singletons']+counts['clip_singletons']
    return surv,right,counts


def a19_match_indices(key,left_half,sign):
    # Each side is sorted by physical address within a group. Take nearest available
    # rows across the boundary, reversing the left side and advancing the right side.
    maxkey=int(key.max())+1 if len(key) else 0
    merged=[]
    for ch in (-1,1):
        l=np.flatnonzero(left_half&(sign==ch)); r=np.flatnonzero(~left_half&(sign==-ch))
        nl=np.bincount(key[l],minlength=maxkey); nr=np.bincount(key[r],minlength=maxkey)
        cnt=np.minimum(nl,nr)
        total=int(cnt.sum())
        if not total: continue
        ends=np.cumsum(nl); begins=np.cumsum(nr)-nr
        before=np.cumsum(cnt)-cnt; seq=np.arange(total)
        il=np.repeat(ends-1+before,cnt)-seq
        ir=np.repeat(begins-before,cnt)+seq
        aa=l[il]; bb=r[ir]
        assert np.all(key[aa]==key[bb]) and np.all(sign[aa]==-sign[bb])
        merged.append((aa,bb))
    if not merged:
        return np.empty(0,dtype=np.int64),np.empty(0,dtype=np.int64)
    return np.concatenate([x[0] for x in merged]),np.concatenate([x[1] for x in merged])


def a19_enclosure(k,V,U,h,total_ticks,nactive,credits,count):
    exponent=2*h+1
    C=math.comb(k,h); tick=Fraction(C,(1<<55)*r18._b_intpow(V,exponent))
    tail=Fraction(C,exponent*r18._b_intpow(U,exponent))
    acc=total_ticks-2*credits
    lo=max(Fraction(),tick*(acc-count))+tail
    hi=tick*(acc+nactive-count)+tail
    clear=r18._b_pass(hi,k); fail=not r18._b_pass(lo,k)
    assert clear or fail
    return {'exact':[str(lo),str(hi)],'scaled_upper':float(hi)*math.sqrt(math.sqrt(k*k*k)),
            'clears':clear,'infinite_integral':str(tail)}


def a19_wavelengths(n,surv,mu,s,atoms,V,A):
    ns=n[surv]; tw=ns//A; parity=(mu[surv]<0).astype(np.int64)
    columns=[np.ones(len(ns),dtype=np.int8)]
    sign=s[surv]
    for h,(lo,hi) in enumerate(atoms,1):
        sd=-sign if h==1 else sign
        low=lo[surv]; high=hi[surv]
        columns.extend([np.where(sd>0,low,-high),high-low,low])
    ordidx=np.argsort(2*tw+parity,kind='stable')
    wave=a19_groups((2*tw+parity)[ordidx],[c[ordidx] for c in columns],True)
    return tw,columns,wave


def a19_blockinfo(wave,W):
    # Sum the actual signed enclosures on both parities; derive L1 from positive magnitudes.
    block=a19_groups(wave[:,0]//(2*W),[wave[:,j] for j in range(1,8)],True)
    out={'nonempty_blocks':len(block),'h':[]}
    for j in (2,5):
        low=block[:,j]; width=block[:,j+1]; up=low+width
        alo=np.maximum(0,np.maximum(low,-up))
        ahi=np.maximum(np.abs(low),np.abs(up))
        l1=int(block[:,j+2].sum())
        out['h'].append({'sum_abs_signed_block_interval':[int(alo.sum()),int(ahi.sum())],
                         'unsigned_L1_interval':[l1,l1+int(width.sum())]})
    return out


def a19_owners(data,n,surv,tw,cols,A,V,U,s,weights,total,nactive,stage1,k):
    ns=n[surv]; q=data.owner0[ns].astype(np.int64); co=data.owner_cof[ns]
    d=np.where(q==0,1,q); rem=ns-d*co
    assert np.all(tw*A+ns%A==d*co+rem) and not np.any(rem)
    assert np.all(q<=math.isqrt(U))
    radix=U//A+2; keys=q*radix+tw//d
    groups=a19_groups(keys,cols)
    qq=groups[:,0]//radix; g=groups[:,0]%radix
    complete=(qq>0)&(qq*g*A>V)&((qq*(g+1)*A-1)<=U)
    sub=groups[complete]; selected=qq[complete]
    # Census of individual least sources. Prime sentinel is reported by individual waves.
    table=a19_groups(selected,[np.ones(len(sub),np.int8)]+[sub[:,j] for j in range(1,8)],True)
    groupsq=groups[:,0]//radix; q_totals=a19_groups(groupsq,[groups[:,1]],True)
    # One independent same-owner matching in each geometrically complete q-wave block.
    idx=np.flatnonzero((q>0)&(tw//d*d*A>V)&(((tw//d+1)*d*A-1)<=U))
    ordered=idx[np.argsort(keys[idx],kind='stable')]
    ky=keys[ordered]
    dense=np.cumsum(np.r_[0,np.diff(ky)!=0],dtype=np.int64) if len(ky) else np.empty(0,dtype=np.int64)
    early=(tw[ordered]%d[ordered])*2<d[ordered]
    aa,bb=a19_match_indices(dense,early,s[surv[ordered]])
    left=surv[ordered[aa]]; right=surv[ordered[bb]]
    assert np.all(n[left]<n[right]) and np.all(n[left]//A<n[right]//A)
    Qw=len(right)
    bounds=[]
    for h,w in enumerate(weights,1):
        pairs,credit=stage1[h-1]
        bounds.append(a19_enclosure(k,V,U,h,total[h-1],nactive,
                                    credit+int(w[right].sum()),pairs+Qw))
    classes={}
    for label,keep in [('prime',qq==0),('q_mod4_1',qq%4==1),('q_mod4_3',qq%4==3),
                       ('q_2',qq==2),('rotating_complete',complete&(A%np.maximum(qq,1)!=0)),
                       ('locked_complete',complete&(A%np.maximum(qq,1)==0))]:
        b=groups[keep]
        classes[label]={'rows':int(b[:,1].sum()),'nonempty_groups':len(b),
                        'actual_h_bounds':a19_blockinfo_direct(b)}
    return {'radix':radix,'block_table':a19_packed(groups),'owner_table_complete_blocks':a19_packed(table),
            'total_rows_per_owner':a19_packed(q_totals),'complete_nonempty_groups':int(complete.sum()),
            'remainder_by_class':classes,'same_owner_cross_wave_pairs':Qw,'same_owner_bounds':bounds}


def a19_blockinfo_direct(b):
    out=[]
    for j in (2,5):
        lo=b[:,j]; width=b[:,j+1]; hi=lo+width
        out.append({'signed_total':[int(lo.sum()),int(hi.sum())],
                    'sum_absolute_block_signed':[int(np.maximum(0,np.maximum(lo,-hi)).sum()),int(np.maximum(np.abs(lo),np.abs(hi)).sum())],
                    'unsigned_total':[int(b[:,j+2].sum()),int((b[:,j+2]+width).sum())]})
    return out


def replay_a19_survivor_rows(data,V,U,A,ch):
    """Yield independent physical columns from the compressed row-set representation."""
    n=np.arange(V+1,U+1,dtype=np.int64); s=a19_chan(n,data.mu[n],ch)
    surv,_,_=a19_reflection(data,n,V,A,ch,s)
    for ix in surv:
        x=int(n[ix]); q=int(data.owner0[x]); u=int(data.owner_cof[x]); t,r=divmod(x,A)
        j,F=r18.ruler(x)
        yield (x,j,F,t,r,q,u,int(data.omega[x]),int(data.big_omega[x]),int(data.species[x]),x%12,int(s[ix]))


def run19_a1(data,tracks):
    rows=[]; screen=[]; parity=[]; best={}
    for name,k,V,Tmax in tracks:
        U=max(V,Tmax)
        if name in ('quartic-2','quartic-4'): continue
        n,bits,atoms=a19_atoms(k,V,U)
        for lo,hi in atoms:
            # Exact absolute-sum bound for all signed int64 reaggregations.
            assert sum(int(hi[i:i+1024].sum()) for i in range(0,len(n),1024))<(1<<62)
        weights=[r18._b_weights(V,U,h) for h in (1,2)]
        mu=data.mu[n]
        for ch in ('invL_chi_neg4','invL_chi_pos12','mobius_zeta'):
            s=a19_chan(n,mu,ch); active=s!=0; nactive=int(active.sum())
            assert np.array_equal(mu[active]<0,(data.big_omega[n[active]]%2)==1)
            total=[int(w[active].sum()) for w in weights]
            for A in ((12,24,120,720,900,30,210,450) if ch=='invL_chi_pos12' else (12,24,120,720,900)):
                surv,right,counts=a19_reflection(data,n,V,A,ch,s)
                tw,cols,wave=a19_wavelengths(n,surv,mu,s,atoms,V,A)
                stage1=[(len(right),int(w[right].sum())) for w in weights]
                baseline=[a19_enclosure(k,V,U,h,total[h-1],nactive,0,0) for h in (1,2)]
                one=[a19_enclosure(k,V,U,h,total[h-1],nactive,stage1[h-1][1],len(right)) for h in (1,2)]
                own=a19_owners(data,n,surv,tw,cols,A,V,U,s,weights,total,nactive,stage1,k)
                stages=[]; live=surv.copy(); sums=[z[1] for z in stage1]; pairs=len(right)
                same_owner_count=0
                for W in (2,4,8,16,32):
                    ww=n[live]//A; block=ww//W
                    ky=block-block[0] if len(block) else block
                    aa,bb=a19_match_indices(ky,(ww%W)<W//2,s[live])
                    ia,ib=live[aa],live[bb]
                    assert np.all(n[ia]<n[ib]) and np.all(n[ia]//A!=n[ib]//A)
                    pairs+=len(ia)
                    same_owner_count+=int(np.count_nonzero(data.owner0[n[ia]]==data.owner0[n[ib]]))
                    bounds=[]
                    for h,w in enumerate(weights,1):
                        sums[h-1]+=int(w[ib].sum())
                        bounds.append(a19_enclosure(k,V,U,h,total[h-1],nactive,sums[h-1],pairs))
                    keep=np.ones(len(live),dtype=bool); keep[aa]=False; keep[bb]=False
                    live=live[keep]
                    for h,w in enumerate(weights,1):
                        tick=Fraction(math.comb(k,h),(1<<55)*r18._b_intpow(V,2*h+1))
                        singles=int(w[live].sum())
                        cost=total[h-1]-singles-2*sums[h-1]
                        # Each matched pair pays exactly a positive weight difference.
                        # Each tick is a floor. Both finite budgets have outward endpoints.
                        bound=bounds[h-1]
                        bound['matched_distance']=[str(tick*max(0,cost-pairs)),str(tick*(cost+pairs))]
                        bound['unpaired_cost']=[str(tick*singles),str(tick*(singles+len(live)))]
                    stat=a19_blockinfo(wave,W)
                    stat.update({'W':W,'new_cross_wave_pairs':len(ib),'cross_wave_pairs_cumulative':pairs-len(right),
                                 'same_owner_including_joint_prime_sentinel':same_owner_count,'unpaired_nonzero':len(live),
                                 'distance_sum':int((n[ib]-n[ia]).sum()),'max_distance':int((n[ib]-n[ia]).max()) if len(ib) else 0,
                                 'certificates':bounds})
                    assert len(live)+2*pairs==nactive
                    stages.append(stat)
                row={'track':name,'k':k,'V':V,'U':U,'A':A,'channel':ch,'actual_unit_bits':bits,
                     'stage1':counts,'stage1_bound':one,'unsigned_bound':baseline,
                     'wave_parity_ledger':a19_packed(wave),'owners':own,'multi_wave':stages}
                rows.append(row)
                if ch=='invL_chi_neg4':
                    for p in (0,1):
                        vals=wave[wave[:,0]%2==p]
                        parity.append({'track':name,'A':A,'odd_Omega':bool(p),'count':int(vals[:,1].sum()),
                                       'actual':a19_blockinfo_direct(vals),'bits':bits})
                for h in (1,2):
                    key=name,ch,h
                    cand=[(one[h-1],A,'stage1'),(own['same_owner_bounds'][h-1],A,'same_q_complete')]
                    cand.extend((st['certificates'][h-1],A,'W'+str(st['W'])) for st in stages)
                    win=min(cand,key=lambda v:Fraction(v[0]['exact'][1]))
                    if key not in best or Fraction(win[0]['exact'][1])<Fraction(best[key][0]['exact'][1]):
                        best[key]=win
    for (name,ch,h),(bound,A,kind) in best.items():
        screen.append({'track':name,'channel':ch,'h':h,'A':A,'method':kind,'bound':bound})
    targets={'quartic-24','quartic-32','quartic-48','quartic-64','factorial-40320','primorial-30030'}
    gate={z['track']:z['bound']['clears'] for z in screen if z['track'] in targets and z['channel']=='invL_chi_neg4' and z['h']==1}
    return {'rows':rows,'best':screen,'terminal_cross_parity_totals':parity,'gates':{'A1_h1_by_requested_track':gate,
            'A1_h1_all_six':len(gate)==6 and all(gate.values())},
            'checks':{'partition_and_distinct_wave':True,'same_parity_flip_on_eligible_involutions':True},
            'schema':{'encoding':'a19_unpack(record) yields exact signed int64 rows; see a19_packed for lossless little-endian byte shuffle and zlib. u=n for q=0 prime sentinel (actual divisor 1 in the reconstruction). replay_a19_survivor_rows yields the complete address ledger.',
              'columns':'Per-wave key 2*t+Omega%2, or per-q-block key q*radix+floor(t/max(q,1)), followed by count, then for h=1,2 the signed actual remainder lower ticks, interval width, unsigned lower ticks. Each actual tick is 2^(-actual_unit_bits); add width for the corresponding upper value. Empty keys are exact zeros. All totals are over supported post-Stage-1 addresses. q=0 uses individual waves. Complete owner table columns q, count of nonempty complete blocks, then the same 7 aggregate columns. Complete means every integer in the q anchor waves lies in (V,U].',
              'certificates':'Reciprocal-power derivative bound uses rational directed endpoints around C(k,h) times the signed power majorant plus the same full C(k,h)/((2h+1)U^(2h+1)) tail. All decisions use fourth powers of rational bounds. A1 best minimizes the certified upper endpoint over tested matches. Numeric ratios display that endpoint times k^(3/4).',
              'match':'W=2,4,8,16,32 merge disjoint binary siblings; match opposite signs nearest the shared boundary by rank from each side. Prior pairs persist. q-mode is a separate matching restricted to equal true q>0 within a complete q-wave block, crossing its midpoint. Neither strategy requires neighboring singletons to share q. Actual signed blocks at W are directly obtained by summing the per-wave parity table using floor(t/W). Partial end blocks retain exact clips. q=2 remains in bare Mobius; 3 and 9 mod12 remain in chi_neg4. chi_pos12 uses three sign-flipping 6 mod12 primorial reflections and five additional even-character non-flip controls.'}}



# C. Signed endpoint sums and rational y-peeled band isolation on physical X.
from fractions import Fraction as _CF
from functools import lru_cache as _ccache


def _c19_hat(a,b):
    return (b-a+1)*(a+b)


@_ccache(None)
def _c19_int_H(j):
    return sum(range(1,j)) if j>=0 else sum(range(1,1-j))


def _c19_bands(x):
    """Twice each oriented sum remains valid on rational and negative addresses."""
    h=_c19_hat(1,x-1)/2
    f=_c19_hat(h,h+x-1)/2
    y=x//2
    sq=_c19_hat(y,x-y)+(2*y-1)*x
    return h,f,sq


def _c19_calibration():
    from itertools import product
    counts={'rational_cubic':0,'parity_A':0,'parity_B':0,'two_band_quartic':0,
            'KFlexp_falling_four':0,'root_extraction':0}
    for i in range(-12,17):
        for den,b,c,y1,y2 in product((1,3),(-3,0,4),(-2,3,6),(-1,3),(0,2)):
            x=_CF(i,den)
            h,f,sq=_c19_bands(x)
            k=_CF(c,2)
            s=_CF(c-b+1,2)
            assert _c19_hat(h+s,h+s+x+b-1)==(x+b)*(sq+c)
            counts['rational_cubic']+=1
            if den==1:
                parity='parity_A' if (b+c)%2 else 'parity_B'
                a=(c-b+1)//2
                if parity=='parity_A':
                    assert _c19_hat(h+a,h+a+x+b-1)==(x+b)*(sq+c)
                else:
                    assert _c19_hat(h+a,h+a+x+b-1)+x==(x+b)*(sq+c)-b
                counts[parity]+=1
            assert _c19_hat(f+y1+k,f+x-y1+k)==(x-2*y1+1)*(f+f+x+2*k)
            assert _c19_hat(y2,x-y2)+(2*y2-1)*x==sq
            counts['two_band_quartic']+=1
    T=Q=U=F=0
    for x in range(1,75):
        prev_T,prev_Q=T,Q
        T+=x
        Q=prev_T+prev_T+x
        U+=prev_Q+prev_Q+Q
        F+=prev_Q+T-1
        assert U==sum(range(Q-x+1,Q+1)) and F==sum(range(prev_T,T))
        assert (U+prev_T)-F-F==x
        counts['root_extraction']+=1
        if x>=3:
            assert (x+1)*x*(x-1)*(x-2)==8*(sum(range(prev_T+1))-prev_T)
            counts['KFlexp_falling_four']+=1
    return counts


_C19_D=1<<254
_C19_C=1<<335
_C19_UNIT=10_000_000 * 10_000_000
_C19_UNIT=_C19_UNIT*_C19_UNIT
_C19_UNIT=_C19_UNIT*_C19_UNIT*10_000_000


def _c19_sign(co,n):
    """Homogeneous integer evaluation at X=n/D. The only power coordinates are bands."""
    D=_C19_D
    deg=len(co)-1
    cap=co[-1]
    if deg==1:
        return cap*n+co[0]*D
    y=n//(2*D)
    delta=n-2*y*D
    dd=D*D
    # 2H = 2H(2y)+4y*delta+delta(delta-1), expressed in integer lifts.
    h2=2*_c19_int_H(2*y)*dd+4*y*D*delta+delta*(delta-D)
    sq=(n-2*y*D+D)*n+(2*y-1)*D*n  # separate y-peeled square band
    if deg==2:
        e,b,_=co
        return cap*sq+b*n*D+e*dd
    ddd=dd*D
    if deg==3:
        e,c,b,_=co
        width=n*cap+b*D
        lower2=h2*cap+(c-b+cap)*dd
        return width*(lower2+(width-cap*D)*D)+(e*cap-b*c)*ddd
    e,d,c,b,_=co
    width=n*cap+b*D    # X-2y1+1 at y1=(1-b/cap)/2
    f2=n*(h2+(n-D)*D)  # 2F from sHat(H,H+X-1)
    return width*((f2+n*dd)*cap+d*ddd)+c*cap*sq*dd+(e*cap-b*d)*ddd*D


def _c19_turns(co,B,stats):
    """Derivative turns partition a real original-variable interval into monotone bands."""
    D=_C19_D
    if len(co)==2:
        l=(-co[0]*D)//co[1]
        return [(l,-(co[0]*D//co[1]))]
    derivative=[i*v for i,v in enumerate(co) if i]
    cuts=sorted({-B*D,B*D,*((l+r)//2 for l,r in _c19_turns(derivative,B,stats))})
    vals=[_c19_sign(co,n) for n in cuts]
    result=[(n,n) for n,v in zip(cuts,vals) if not v]
    for a,b,fa,fb in zip(cuts,cuts[1:],vals,vals[1:]):
        if fa*fb>=0:
            continue
        while b-a>8:
            mid=(a+b)//2
            v=_c19_sign(co,mid)
            stats[0]+=1
            if not v:
                a=b=mid
                break
            if (fa>0)==(v>0):
                a=mid
            else:
                b=mid
        result.append((a,b))
    return sorted(result)


def _c19_sturm(co):
    p=list(map(_CF,co)); q=[j*x for j,x in enumerate(p) if j]
    chain=[p,q]
    while len(q)>1:
        rem=p.copy()
        while len(rem)>=len(q):
            j=len(rem)-len(q)
            f=rem[-1]/q[-1]
            for i,val in enumerate(q):
                rem[i+j]-=f*val
            while rem and not rem[-1]:
                rem.pop()
        if not rem:
            break
        p,q=q,[-v for v in rem]
        chain.append(q)
    def changes(neg):
        s=[int(z[-1]>0) ^ int(neg and len(z)%2==0) for z in chain]
        return sum(a!=b for a,b in zip(s,s[1:]))
    return changes(True)-changes(False), len(chain[-1])==1


def _c19_node_iv(co,radii,x):
    """Direct original-variable two-sided coefficient-error envelope around sHat."""
    h,f,sq=_c19_bands(x)
    cube=f+f+x
    if len(co)==4:
        e,c,b,_=co
        s=(c-b+1)/2
        value=_c19_hat(h+s,h+s+x+b-1)-b*c+e
        mags=(1,abs(x),sq,abs(cube))
    else:
        e,d,c,b,_=co
        y1=(1-b)/2
        k=d/2
        value=_c19_hat(f+y1+k,f+x-y1+k)+c*sq+e-b*d
        quartic=_c19_hat(f+_CF(1,2),f+x-_CF(1,2))
        mags=(1,abs(x),sq,abs(cube),quartic)
    error=sum(r*v for r,v in zip(radii,mags))
    return value-error,value+error


def _c19_isolate(label,coeff_box,archived=None):
    leadL,leadU=coeff_box[-1]
    assert leadL>0
    normalized=[(min(l/leadL,l/leadU),max(h/leadL,h/leadU)) for l,h in coeff_box[:-1]]
    normalized.append((_CF(1),_CF(1)))
    co=[round((l+h)*_C19_C/2) for l,h in normalized]
    centre=[_CF(a,_C19_C) for a in co]
    radii=[max(abs(a-l),abs(a-h)) for a,(l,h) in zip(centre,normalized)]
    B=2+max((a+b-1)//b for a,b in zip(co,co[1:])) if min(co)>0 else 2+max((abs(a)+co[-1]-1)//co[-1] for a in co[:-1])
    count,separable=_c19_sturm(co)
    assert separable
    stats=[0]
    candidates=_c19_turns(co,B,stats)
    assert len(candidates)==count
    exact_inputs=all(l==h for l,h in coeff_box)
    result=[]
    for i,(l,h) in enumerate(candidates):
        a=_CF(l,_C19_D); b=_CF(h,_C19_D)
        if a==b and exact_inputs and _c19_node_iv(centre,radii,a)==(0,0):
            pass
        else:
            # Allow for centre rounding before checking strict true endpoint signs.
            a-=_CF(16,_C19_D); b+=_CF(16,_C19_D)
            left,right=_c19_node_iv(centre,radii,a),_c19_node_iv(centre,radii,b)
            assert left[1]<0<right[0] or right[1]<0<left[0]
        mid=(a+b)/2
        residual=max(map(abs,_c19_node_iv(centre,radii,mid)))
        upper=(_C19_UNIT*residual).__ceil__()
        raw_upper=(_C19_UNIT*residual*leadU).__ceil__()
        assert 100_000_000_000*max(upper,raw_upper)<_C19_UNIT//(10_000_000_000*10_000_000_000*10_000_000_000*10_000_000_000)
        if archived is not None:
            aa,bb=map(_CF,archived[i])
            assert max(a,aa)<=min(b,bb)
        result.append({'endpoints_over_D':[int(a*_C19_D),int(b*_C19_D)],
                       'monic_residual_upper_units':upper,'input_residual_upper_units':raw_upper})
    assert all(z['endpoints_over_D'][1]<v['endpoints_over_D'][0] for z,v in zip(result,result[1:]))
    return {'name':label,'roots':result,'root_count':count,'bands_bisected':stats[0],
            'all_negative':bool(result) and all(row['endpoints_over_D'][1]<0 for row in result),
            'run17_agrees':None if archived is None else True,
            'monic_center_scaled':co,'coefficient_intervals':[[str(a),str(b)] for a,b in coeff_box]}


def _c19_series(co,brackets):
    from math import comb
    e,d,c,b,lead=co
    if c or b or not d:
        return None
    t,scale=_CF(-e,d),_CF(-lead,d)
    u=scale*t*t*t
    rho=abs(u)*_CF(256,27)
    if rho>=1:
        return {'rho':str(rho),'converges_by_majorant':False}
    term=ans=t
    n=0
    while True:
        mult=_CF((4*n+1)*(4*n+2)*(4*n+3)*(4*n+4),(n+1)*(3*n+2)*(3*n+3)*(3*n+4))
        nxt=term*mult*u
        tail=abs(nxt)/(1-rho)
        if tail<_CF(1,_C19_D):
            break
        n+=1
        term=nxt
        ans+=term
    l=ans-tail; h=ans+tail
    overlaps=[]
    for i,row in enumerate(brackets):
        a,b=row['endpoints_over_D']
        if max(_CF(a,_C19_D),l)<=min(_CF(b,_C19_D),h):
            overlaps.append(i)
    assert len(overlaps)==1
    direct_term=t
    for _ in range(n):
        direct_term*=u
    assert term==_CF(comb(4*n,n),3*n+1)*direct_term
    return {'rho':str(rho),'converges_by_majorant':True,'N':n,'root_index':overlaps[0],
            'tail_bound':str(tail),'root_enclosure_over_D':[(l*_C19_D).__floor__(),(h*_C19_D).__ceil__()]}


def run19_c(old16,old17):
    from math import comb,factorial
    eq=_c19_calibration()
    cubics=[(0,6,-20),(-3,0,-50),(-3,-4,-30),(-2,-3,-60),(-2,-4,-55),
            (4,-2,-8),(2,1,2),(1,-4,-1),(-2,-5,2),(1,-5,1),(-1,-6,1),(3,-3,-2)]
    quartics=[(0,-21,-20,40),(11,41,61,30),(0,-4,0,2),(-4,2,4,-1),(0,-5,0,5),
              (0,0,-5,1),(0,0,-6,-1),(0,0,-1,-1),(0,1,0,1),(3,-2,-3,1)]
    classical={}; series=[]
    for name,items in [('cubics',cubics),('quartics',quartics)]:
        classical[name]=[]
        for j,abc in enumerate(items,1):
            co=[*reversed(abc),1]
            box=[(_CF(v),_CF(v)) for v in co]
            row=_c19_isolate(f'{name}-{j}',box)
            classical[name].append(row)
            if len(co)==5:
                s=_c19_series(co,row['roots'])
                if s is not None:
                    series.append(dict(s,name=row['name']))
    old={r['name']:r['roots_original'] for r in old17['C']['C2']}
    cells={3:[],4:[]}
    for fam in old16['A']['families']:
        family=fam['family']
        raw=fam['true_moment_certificate']['raw_even_moment_intervals']
        gamma=[tuple(_CF(s)*_CF(factorial(j),factorial(j+j)) for s in bound) for j,bound in enumerate(raw[:15])]
        for degree in (3,4):
            for n in range(11):
                box=[tuple(comb(degree,j)*v for v in gamma[n+j]) for j in range(degree+1)]
                key=f'{family}/n={n}'
                row=_c19_isolate(key,box,old[key] if degree==3 else None)
                cells[degree].append(row)
    return {'integer_rational_identities':eq,'classical_cubics':classical['cubics'],
            'classical_quartics':classical['quartics'],'jensen_cubics':cells[3],
            'jensen_quartics':cells[4],'quartic_series':series,
            'root_denominator':_C19_D,'residual_denominator':_C19_UNIT,
            'coeff_center_denominator':_C19_C,
            'description':'Increasing powers for input coefficients, root order increasing. Cubic rational band uses s=(c-b+1)/2. Quartic first band sets y1=(1-b)/2, k1=d/2; second square band y2=floor(X/2). Lower/upper signs and midpoint residuals include coefficient interval radii in the original unshifted coordinate. Exact Sturm variation counts all classical real roots. Quartic inversion applies to trinomial cells with 256*abs(c4*t*t*t)/27<1.',
            'gates':{'C1_classical':len(classical['cubics'])==12,'C1_Jensen_all':len(cells[3])==33 and all(v['root_count']==3 and v['all_negative'] for v in cells[3]),
                     'C2_classical':len(classical['quartics'])==10,'C2_Jensen_all':len(cells[4])==33 and all(v['root_count']==4 and v['all_negative'] for v in cells[4]),
                     'C2_series_all_applicable':all('tail_bound' in r for r in series if r['converges_by_majorant'])}}


def source_rotations(data,charts):
    """Replay the source phases, independently of the signs left in each q-wave block."""
    upper=math.isqrt(data.high)
    by_anchor={}
    for A in sorted({row['A'] for row in charts}):
        catalog=[]
        for q in range(2,upper+1):
            if not data.prime(q):
                continue
            quotient,offset=divmod(A,q)
            phase=0
            seen=set()
            for t in range(q):
                carry,rem=divmod(t*offset,q)
                assert phase==rem and t*A==q*(t*quotient+carry)+phase
                seen.add(phase)
                phase=(phase+offset)%q
            assert phase==0 and len(seen)==(1 if offset==0 else q)
            catalog.append([q,quotient,offset,len(seen)])
        by_anchor[str(A)]=catalog
    return by_anchor


REFERENCES=(
    'FlickerWaveform/ExactFlicker.lean','FlickerWaveform/ExactSpeciesBridge.lean',
    'ExactSpecies/ExactSpecies_canonicalDefinitions.lean','ExactSpecies/RSC_canonicalDefinitions.lean',
    'ExactSpecies/PrimeEX/PrimeExDefinitions.lean','ExactSpecies/Catalan/CatalanWeightingFunctions.lean',
    'Topologies/CoordinateGridTopology.lean','Topologies/FiveUP_WaveShear_Quotient_CRT_BridgeGuard.lean',
    'LimitsAndBounds/LPFownershipRules.lean','FlickerWaveform/PrefixCoset_Definition.lean',
    'Goldbach/Research/PairedContinuation/ZeroOracleShadowWeaveAndKorialCalculusBridge.lean',
    'Goldbach/Research/PairedContinuation/OperationalWaveSumCommRingAndWalkBridge.lean',
    'Goldbach/Research/PairedContinuation/ExactFlickerInfinitePnPlusOneClosure.lean',
    'Goldbach/Research/PairedContinuation/GCircuitDiodeAndRationalWeierstrassBridge.lean',
    'RiemannHypothesis/Research/LemniscateSpineUnificationAndPrimeOuterVoidBridge.lean',
    'RiemannHypothesis/Research/AlgebraicCompletionQAMAndLemniscateSwitchBridge.lean',
    'RiemannHypothesis/Research/ProjectiveCircleLemniscateAndCatalanBridge.lean',
    'RiemannHypothesis/Research/EFTWeilLcmAnchorAndMultipoleBridge.lean',
    'RiemannHypothesis/Research/GaussianSpeciesRSCAndHNFBridge.lean')
PRIOR_RUNS=(
    ('Run16B_C2Flexp_ScaleInvRMHB_DiscreteFrontier_Lab','receipt_r16b_c2flexp_scaleinv_rmhb_discrete.json',
     '6e456d5222dc70a2b6c80e46ddd2434565b2099c16cb84c13080b82ceb1f8add'),
    ('Run17B_BisectedMajorArc_SquarorialCuborial_WaveSum_Lab','receipt_r17b_bisected_majorarc_sqcub_wavesum.json',
     '5897de22d1bdd3b5700f77ab173f485d60419eee21dee34804a383e06a9c62b9'),
    (R18DIR.split('/')[-1],'receipt_r18_chiral_catalan_reflection.json',
     '3a4789dec950b160ebcbee21105097bf3e859b0b343ef057f3bc9e0000fe7b6d'))


def inputs19():
    fingerprints={p:hashlib.sha256(git_blob(SEALED_LEAN,p)).hexdigest() for p in REFERENCES}
    for name in ('reciprocal_prime_step','quartic_squarefree_prime_floor','gaussian_species_owner_bridge'):
        p='research/SGCounter/'+name+'.md'
        fingerprints[p]=hashlib.sha256(git_blob(SEALED_RESEARCH,p)).hexdigest()
    old=[]
    for dirname,name,pinned in PRIOR_RUNS:
        p=Path('research')/dirname/name
        blob=(ROOT/p).read_bytes()
        digest=hashlib.sha256(blob).hexdigest()
        assert digest==pinned
        fingerprints[str(p)]=digest
        doc=json.loads(blob)
        if dirname.startswith('Run18'):
            assert doc['results_sha256']=='eb6a9bf4f8cef9c8c7950550d629b613f6dacbb5c1d70ff5aaccf7d78fbca8cc'
        if dirname.startswith('Run17'):
            old.append({'C':{'C2':doc['results']['C']['C2']}})
        else:
            old.append(doc['results'])
        del doc,blob
    return fingerprints,old


def compute19():
    hashes,(old16,old17,old18)=inputs19()
    data,spine=make_data()
    tracks=tracks19()
    c=run19_c(old16,old17)
    del old16,old17
    b=run19_b(data,old18)
    frontier=frontier19(data,old18)
    del old18
    a=run19_a1(data,tracks)
    rotations=source_rotations(data,a['rows'])
    final=frontier[-1]['channels']['invL_chi_neg4']
    gates=dict(b['gates'])
    gates.update(c['gates'])
    for name,passed in a['gates']['A1_h1_by_requested_track'].items():
        gates['A1_h1_'+name]=passed
    gates['A1_h1_all_six']=a['gates']['A1_h1_all_six']
    gates['A2_m64_raw_invchi4_below_one']=final['raw']['lt_one_k34']
    gates['A2_m64_raw_invchi4_below_one_hundredth']=(
        Fraction(final['raw']['abs_k34_fourth_exact'][1])*100000000<1)
    gates['A2_m64_invchi4_discrepancy_below_one_native']=final['discrepancy']['lt_one_k34']
    gates['A2_m64_invchi4_discrepancy_below_one_historical']=final['discrepancy']['lt_one_historical']
    gates['C2_series_covers_all_trinomials']=all(x['converges_by_majorant'] for x in c['quartic_series'])
    for stage,select in [('stage1',lambda r:r['stage1_bound'][0]),
                         ('fixed_owner',lambda r:r['owners']['same_owner_bounds'][0])]:
        cases=a['gates']['A1_h1_by_requested_track']
        gates['A1_'+stage+'_alone_all_six']=all(any(select(r)['clears'] for r in a['rows']
            if r['track']==t and r['channel']=='invL_chi_neg4') for t in cases)
    assert all(isinstance(x,bool) for x in gates.values())
    assert all(a['checks'].values()) and all(b['checks'].values())
    result={'A1':a,'A2':frontier,'B':b,'C':c,'lemniscate_spine':spine,
            'factorial_physical_tiles':data.tiles,'q_wave_phase_cycles':rotations,
            'input_sha256':hashes,'gates':gates,
            'finding_ids':{('R19-POS-' if val else 'R19-GUARD-')+name:name for name,val in gates.items()}}
    ops=dict(data.ops)
    ops.update({'positional_flicker_rows':spine['positional_flicker']['rows'],'spine_source_rows':spine['rows'],'independent_spine_rational_replays':spine['fraction_chart_checks'],
                'exact_species_rows':data.high,'q_wave_cycles':sum(map(len,rotations.values())),
                'signed_reflection_charts':len(a['rows']),'prime_frontier_baseline_replays':16,
                'band_root_intervals':sum(len(t['roots']) for key in ('jensen_cubics','jensen_quartics') for t in c[key])})
    return result,ops


def json_bytes(data):
    return json.dumps(data,sort_keys=True,separators=(',',':'),allow_nan=False).encode('utf-8')


def unpack_table(record):
    if 'shape' in record and 'data' in record:
        return a19_unpack(record)
    size=record['rows']
    buf=zlib.decompress(base64.b64decode(record['delta_columns_zlib_base64']))
    cols=[]
    pos=0
    for width in record['signed_le_widths']:
        cols.append(np.cumsum(np.frombuffer(buf,dtype='<i'+str(width),offset=pos,count=size),dtype=np.int64))
        pos+=size*width
    assert pos==len(buf)
    return np.column_stack(cols)


RECEIPT=HERE/'receipt_r19_rh_grh_erh_full_barrage.json'


def read_table(path):
    root=json.loads(RECEIPT.read_bytes())['results']
    parts=path.split('.')
    if parts[0] in ('physical','blocks'):
        row=root['A1']['rows'][int(parts[1])]
        if parts[0]=='physical':
            data,_=make_data(row['U'])
            print('n j F t r q u omega Omega speciesID physicalResidue sign reflectedAddress')
            for record in replay_a19_survivor_rows(data,row['V'],row['U'],row['A'],row['channel']):
                n,j,F,t,r,*_=record
                print(*record,t*row['A']+row['A']-r)
        else:
            W=int(parts[2])
            if W not in (2,4,8,16,32):
                raise ValueError('unsupported block width')
            wave=a19_unpack(row['wave_parity_ledger'])
            groups=a19_groups(wave[:,0]//(2*W),[wave[:,i] for i in range(1,8)],True)
            print('block count h1_signed_lower width h1_unsigned_lower h2_signed_lower width h2_unsigned_lower')
            for record in groups:
                print(*record)
        return
    for key in parts:
        root=root[int(key)] if isinstance(root,list) else root[key]
    if isinstance(root,dict) and ('signed_le_widths' in root or ('data' in root and 'shape' in root)):
        if 'fields' in root:
            print(root['fields'])
        for row in unpack_table(root):
            print(*row)
    else:
        print(json.dumps(root,indent=2))


def main19():
    if len(sys.argv)>1:
        if len(sys.argv)==3 and sys.argv[1]=='--table':
            return read_table(sys.argv[2])
        raise SystemExit('usage: probe -B via interpreter, optional --table A1.rows.0.wave_parity_ledger')
    result,ops=compute19()
    digest=hashlib.sha256(json_bytes(result)).hexdigest()
    payload={'tier':'C','all_checks_ok':True,'native_operator_receipts':ops,'results':result,'results_sha256':digest}
    output=json_bytes(payload)+b'\n'
    RECEIPT.write_bytes(output)
    print(digest,hashlib.sha256(output).hexdigest(),len(output))


if __name__=='__main__':
    main19()
