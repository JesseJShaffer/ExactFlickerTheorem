"""Cubic guarded crossings, exact binding jumps and Abel transfer."""
from fractions import Fraction
from functools import lru_cache
from math import factorial, isqrt
import sys

import numpy as np

from b6_common import packed, rail, root, run, unpack
from b6_exact_log import Q, LN2, ceiling, lb, ln_ratio
from b6_goldbach import OMC, board, center_stats, crossing, digest, targets

sys.set_int_max_str_digits(0)
SCALES=[10**6,factorial(10),10**7,factorial(11),5*10**7,10**8,5*10**8]
NAMES=('Mertens','discrete','Buchstab_scaled_discrete')
ONE=(Q,Q)


def ratio(a,b):
    assert b[0]>0
    return min(x*Q//y for x in a for y in b),max(ceiling(x*Q,y) for x in a for y in b)


def prod(a,b):
    return min(x*y//Q for x in a for y in b),max(ceiling(x*y,Q) for x in a for y in b)


def sub(a,b):
    return a[0]-b[1],a[1]-b[0]


def add(a,b):
    return a[0]+b[0],a[1]+b[1]


def frac(a,b):
    return a*Q//b,ceiling(a*Q,b)


@lru_cache(maxsize=None)
def mertens(p,z):
    return ln_ratio(lb(p),lb(z))


def abel(b,B,w):
    x=add(prod(b,w[0]),prod(B[-1],w[-1]))
    for k in range(len(w)-1):
        d=sub(w[k],w[k+1])
        assert d[0]>=0
        x=add(x,prod(B[k],d))
    return x


def envelope(E,F,z,p,hits):
    flags=[E%q!=0 for q in p]
    u=[n if flag else 0 for n,flag in zip(hits,flags)]
    resonant=[(q,n) for q,n,flag in zip(p,hits,flags) if not flag]
    assert all(n<=1 for q,n in resonant)
    res=frac(sum(n for q,n in resonant),F)
    w=[ratio(lb(E,q),lb(E,z)) for q in p]
    v=[ratio(lb(E,q),lb(E,p[-1])) for q in p[:-1]]+[ONE]
    assert v[0][0]>=Q and w[-1][1]<Q
    B=[[],[],[]]
    pref=[]
    h=hh=s=0
    for q,n,flag in zip(p,u,flags):
        s+=n
        if flag:
            h+=Q//(q-1)
            hh+=ceiling(Q,q-1)
        pref.append((s,h,hh))
        B[0].append(mertens(q,z))
        B[1].append((h,hh))
        B[2].append(ratio((h,hh),(Q+LN2[0],Q+LN2[1])))
    actual=[sum(n*a for n,(a,b) in zip(u,t))//F for t in (w,v)]
    actual_hi=[ceiling(sum(n*b for n,(a,b) in zip(u,t)),F) for t in (w,v)]
    aggregate={}
    sqrtF=isqrt(F<<192)
    scale_512=root(E**5*Q**12,12)
    for i,(name,Bi) in enumerate(zip(NAMES,B)):
        rows=[sub(frac(s0,F),bi) for (s0,h0,h1),bi in zip(pref,Bi)]
        threshold=max(a for a,b in rows)
        binds=[k for k,(a,b) in enumerate(rows) if b>=threshold]
        if i:
            assert all(pref[k]==pref[binds[0]] for k in binds)
        else:
            assert len(binds)==1,(E,name,binds)
        k=binds[0]
        atom=(max(0,rows[k][0]),max(0,rows[k][1]))
        if atom[0]==0:
            assert atom[1]==0 or (i and pref[k]==(0,0,0))
        symbol={'prefix_count':pref[k][0],'F':F,'reference':name,'z':z,'p':p[k]}
        if i==1:
            h_exact=sum((Fraction(1,q-1) for q,flag in zip(p[:k+1],flags[:k+1]) if flag),Fraction())
            symbol['exact_residual']=str(Fraction(pref[k][0],F)-h_exact)
        if i==2:
            h_exact=sum((Fraction(1,q-1) for q,flag in zip(p[:k+1],flags[:k+1]) if flag),Fraction())
            symbol['exact_harmonic_numerator_over_1_plus_log2']=str(h_exact)
        C1,C2=abel(atom,Bi,w),abel(atom,Bi,v)
        term=sub(ONE,add(atom,Bi[-1]))
        normalized=sub(sub(ONE,C2),res)
        assert actual[0]<=C1[1] and actual[1]<=C2[1]
        data={'atom_fixed':atom,'signed_binding_residual_fixed':rows[k],
              'binding_conductor':p[k],'binding_conductors':[p[j] for j in binds],
              'binding_rank':k+1,'first_conductor':p[0],'terminal_conductor':p[-1],
              'exact_atom_expression':symbol,'reference_terminal_fixed':Bi[-1],
              'atom_times_z_fixed':[x*z for x in atom],
              'atom_times_log_E_fixed':prod(atom,lb(E)),
              'atom_times_sqrt_F_fixed':prod(atom,(sqrtF,sqrtF+1)),
              'binding_over_z':str(Fraction(p[k],z)),
              'binding_over_E_to_5_12_fixed':ratio((p[k]*Q,)*2,(scale_512,scale_512+1)),
              'unweighted_nonres_margin_fixed':term,
              'unweighted_witness_margin_fixed':sub(term,res),
              'reciprocal_nonres_margin_fixed':sub(ONE,C1),
              'terminal_normalized_witness_margin_fixed':normalized,
              'terminal_reciprocal_weight_fixed':w[-1],
              'reciprocal_weighted_mass_fixed':[actual[0],actual_hi[0]],
              'terminal_normalized_weighted_mass_fixed':[actual[1],actual_hi[1]],
              'positive_witness_floor_unweighted':max(0,ceiling(F*sub(term,res)[0],Q)),
              'positive_witness_floor_normalized':max(0,ceiling(F*normalized[0],Q))}
        aggregate[name]=data
    return aggregate,resonant,frac(sum(u),F)


def build(config,cust):
    t=targets(config['scales'])
    E=[e for _,e in t]
    z=[[root(e,3)] for e in E]
    primes,low,high,truth=board(max(E),'native')
    owners=cust.store('owner_field',1,[('LPF',low),('GPF',high)])
    del high
    out,omc,hist=center_stats(primes,low,truth,E,z)
    csv=[]
    results=[]
    for i,(scale,e) in enumerate(t):
        F,U,P2,P3,W,m,A,D,Y,ung,bare,squares,p_star,*_=map(int,out[i,0])
        c=z[i][0]
        use=(primes>c)&(primes<=isqrt(e))
        ps=primes[use].tolist()
        g=hist[i,0,0,use].tolist()
        assert P2==P3==D==0 and F-U==W and sum(g)==U
        base={'scale':scale,'target':e,**rail(e%12),'z':c}
        values=crossing(2,F,U,P2,P3,W,m,A,D,p_star)
        env,res,nonres=envelope(e,F,c,ps,g)
        R=sum(n for q,n in res)
        assert U==R+sum(n for q,n in zip(ps,g) if e%q)
        record={**base,**values,'resonant_channels':res,'resonant_U':R,
                'resonant_over_F':str(Fraction(R,F)),'nonresonant_over_F':str(Fraction(U-R,F)),
                'nonresonant_over_F_fixed':nonres,'Abel':env,
                'profile':packed(np.array(list(zip(ps,g)),dtype=np.int64))}
        for tag,data in env.items():
            assert data['positive_witness_floor_unweighted']<=W
            assert data['positive_witness_floor_normalized']<=W
            row={**base,**values,**dict(zip(OMC[1:],map(int,omc[i,1:]))),
                 'experiment':'B6-T1-atom','baseline':tag,'U_res':R,'U_nonres':U-R}
            for k,x in data.items():
                if k.endswith('_fixed'):
                    row[k[:-6]+'_lo'],row[k[:-6]+'_hi']=[str(Fraction(a,Q)) for a in x]
                elif isinstance(x,(str,int)):
                    row[k]=x
            csv.append(row)
        results.append(record)
        if i%6==5: print('boundary atoms',scale,flush=True)
    return {'Q':Q,'owner_field':owners,'OMC_columns':OMC,'OMC':packed(omc),
            'target_rows':results,'cutoff_matrix':z},csv,None


def audit(config,res,state):
    rows=res['target_rows']
    E=[x['target'] for x in rows]
    p,lp,gp,truth=board(max(E),'audit')
    errors=int(digest(lp,gp)!=res['owner_field']['uncompressed_sha256'])
    del gp
    counts,omc,hist=center_stats(p,lp,truth,E,res['cutoff_matrix'])
    errors+=int(np.any(omc!=unpack(res['OMC'])))
    compared=0
    for j,(e,r) in enumerate(zip(E,rows)):
        use=(p>r['z'])&(p<=isqrt(e))
        errors+=int(np.any(np.column_stack((p[use],hist[j,0,0,use]))!=unpack(r['profile'])))
        errors+=int([int(counts[j,0,k]) for k in (0,1,2,3,4)]!=[r[n] for n in ('F','U','P2','P3','W')])
        compared+=int(use.sum())
    return {'audited_targets':len(rows),'audited_conductor_rows':compared,
            'audited_odd_owner_slots':len(lp),'soundness_violations':errors}


if __name__=='__main__':
    run('b6_t1',build,audit,{'scales':SCALES},{'scales':[10**6]})
