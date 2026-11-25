"""Exact R=2 conductor ledger, dyadic splits and certified Abel envelopes."""
from fractions import Fraction
from functools import lru_cache
from math import factorial, isqrt

import numpy as np
from b5_common import packed, rail, root, run, unpack
from b5_exact_log import Q, LN2, ceiling, lb, ln_ratio
from b5_goldbach import OMC, board, center_stats, crossing, digest, targets

SCALES=[10**6,factorial(10),10**7,factorial(11),5*10**7,10**8,5*10**8]
SCALE=10**12


@lru_cache(maxsize=None)
def references(E,z,p):
    A=lb(p)
    B=lb(z)
    mertens=ln_ratio(A,B)
    logEz=lb(E,z)
    logEp=lb(E,p)
    buch=ln_ratio(logEz,logEp)
    w=(logEz[0]*Q//logEp[1],ceiling(logEz[1]*Q,logEp[0]))
    inv=(logEp[0]*Q//logEz[1],ceiling(logEp[1]*Q,logEz[0]))
    # Buchstab reference has the extra divisor (1 + log 2).
    buch=(buch[0]*Q//(Q+LN2[1]),ceiling(buch[1]*Q,Q+LN2[0]))
    return mertens,buch,w,inv


def abel_guard(n,weights):
    exact=sum(n)
    if not n:
        return {'direct':[0,0],'by_parts':[0,0],'scale':Q}
    dl=sum(c*z[0] for c,z in zip(n,weights))
    dh=sum(c*z[1] for c,z in zip(n,weights))
    lo=exact*weights[-1][0]; hi=exact*weights[-1][1]
    s=0
    for i,c in enumerate(n[:-1]):
        s+=c
        lo+=s*(weights[i][0]-weights[i+1][1])
        hi+=s*(weights[i][1]-weights[i+1][0])
    assert max(dl,lo)<=min(dh,hi)
    return {'direct':[dl,dh],'by_parts':[lo,hi],'scale':Q}


def envelope(E,F,z,ps,hits):
    A=(0,0); B=(0,0)
    bind=[None,None]
    additive=[0,0]
    discrete=[0,0]
    resonant=0
    raw=[]
    s=0
    base=0
    base_error=0
    weights=[[],[]]
    reference_upper=[]
    for p,count in zip(ps,hits):
        s+=count
        R=references(E,z,p)
        assert R[0][0]>0 and R[1][0]>0
        # A unit-slope envelope with a single nonnegative boundary atom,
        # and a discrete reference on the nonresonant conductor sequence.
        additive[0]=max(additive[0],(s*Q-F*R[0][1])*SCALE//(F*Q))
        additive[1]=max(additive[1],ceiling((s*Q-F*R[0][0])*SCALE,F*Q))
        reference_upper.append(R[0][1])
        if E%p:
            base+=Q//(p-1)
            base_error+=1
        else:
            resonant+=count
        if base:
            discrete[0]=max(discrete[0],(s-resonant)*Q*SCALE//(F*(base+base_error)))
            discrete[1]=max(discrete[1],ceiling((s-resonant)*Q*SCALE,F*base))
        for i,(lo,hi) in enumerate(R[:2]):
            x=s*Q*SCALE//(F*hi)
            y=ceiling(s*Q*SCALE,F*lo)
            if i==0:
                if y>A[1]: bind[0]=p
                A=(max(A[0],x),max(A[1],y))
            else:
                if y>B[1]: bind[1]=p
                B=(max(B[0],x),max(B[1],y))
        raw.append([p,s])
        for n in (0,1): weights[n].append(R[n+2])
    report={}
    for tag,(a,b),p in zip(('log_log','buchstab'),(A,B),bind):
        report[tag]={'supremum_enclosure':[a,b],'scale':SCALE,'binding_conductor':p,'below_one':b<SCALE,
                     'exceeds_one':a>SCALE,'upper_as_rational':str(Fraction(b,SCALE))}
    edge=isqrt(E)
    report['last_integer_endpoint']=edge
    R=references(E,z,edge)
    report['endpoint_ratio_enclosures']={
        name:[s*Q*SCALE//(F*hi),ceiling(s*Q*SCALE,F*lo)]
        for name,(lo,hi) in zip(('log_log','buchstab'),R[:2])}
    report['unit_slope_additive_log_log_defect']=additive
    report['discrete_nonresonant_supremum']=discrete
    report['resonant_guarded_U']=resonant
    report['constant_abel']=abel_guard(hits,[(Q,Q)]*len(hits))
    report['requested_increasing_weight']=abel_guard(hits,weights[0])
    inverse=abel_guard(hits,weights[1])
    if hits:
        # Transfer the proved nonnegative prefix cap against decreasing
        # weights. Upward rounding is applied to each real contribution.
        bounds=[ceiling(F*(v*SCALE+additive[1]*Q),SCALE) for v in reference_upper]
        iv=weights[1]
        cap=ceiling(bounds[-1]*iv[-1][1],Q)
        for j,bound in enumerate(bounds[:-1]):
            cap+=ceiling(bound*max(0,iv[j][1]-iv[j+1][0]),Q)
        assert inverse['direct'][1]<=cap
        inverse['unit_slope_atom_transfer_upper']=cap
    report['reciprocal_decreasing_weight']=inverse
    return report,raw


def stats(pairs,F):
    if not pairs: return {'conductor_count':0,'variance':None,'minimum':None,'median':None,'maximum':None}
    n=len(pairs)
    a=sorted(pairs)
    mid=Fraction(a[n//2],F) if n%2 else Fraction(a[n//2-1]+a[n//2],2*F)
    return {'conductor_count':n,'minimum':str(Fraction(a[0],F)),'median':str(mid),
            'maximum':str(Fraction(a[-1],F)),
            'variance':str(Fraction(n*sum(x*x for x in a)-sum(a)**2,n*n*F*F))}


def dyadic(E,F,z,ps,g,u):
    top=isqrt(E)
    shells=[]
    lo=z
    begin=0
    while lo<top:
        hi=min(2*lo,top)
        end=int(np.searchsorted(ps,hi,side='right'))
        p=ps[begin:end]
        h=g[begin:end]
        bare=u[begin:end]
        rho=[(q-1)*s for q,s in zip(p,h)]
        subsets=(('all',list(range(len(p)))),
                ('p_divides_E',[j for j,q in enumerate(p) if E%q==0]),
                ('p_coprime_E',[j for j,q in enumerate(p) if E%q]))
        for name,ix in subsets:
            shells.append({'left_excluded':lo,'right_included':hi,'resonance':name,
                           'U':sum(h[j] for j in ix),'unguarded_U':sum(bare[j] for j in ix),
                           **stats([rho[j] for j in ix],F)})
        begin=end;lo=hi
    return shells


def build(config,cust):
    t=targets(config['scales'])
    E=[e for _,e in t]
    z=[[root(e,3)] for e in E]
    primes,low,high,truth=board(max(E),'native')
    owners=cust.store('owner_field',1,[('LPF',low),('GPF',high)])
    out,omc,hist=center_stats(primes,low,truth,E,z,bare=True)
    rows=[]; result=[]
    for i,(scale,e) in enumerate(t):
        F,U,P2,P3,W,m,A,D,Y,ung,bare,squares,p,below,inside,above,hits,x,y,a=map(int,out[i,0])
        c=z[i][0]
        use=(primes>c)&(primes<=isqrt(e))
        ps=primes[use].tolist()
        g=hist[i,0,0,use].tolist()
        un=hist[i,0,1,use].tolist()
        assert P2==P3==D==0 and F-U==W and ung-U==bare==hits
        assert sum(g)==U and sum(un)==ung and max((b-a for a,b in zip(g,un)),default=0)>=0
        assert 2*U-squares>=ung
        sample=[x,y,a,e-a] if x else None
        if sample: assert x<y and x*y==e-a and y*y>e-a
        base={'scale':scale,'target':e,**rail(e%12),'z':c}
        values=crossing(2,F,U,P2,P3,W,m,A,D,p)
        env,psums=envelope(e,F,c,ps,g)
        shells=dyadic(e,F,c,ps,g,un)
        assert sum(r['U'] for r in shells if r['resonance']=='all')==U
        record={**base,**values,'unguarded_U':ung,'extended_unguarded_U_all_prime_factors':2*U-squares,
                'pairs_with_one_bare_crossing':bare,'squares':squares,'sparse_pairs_below_clip':below,
                'sparse_pairs_in_clip':inside,'sparse_pairs_above_clip':above,'sparse_pairs_hit':hits,
                'maximum_unguarded_sparse_pair_overlap':int(bare>0),'bare_example':sample,
                'dyadic':shells,'Abel':env,'profiles':packed(np.array(list(zip(ps,g,un)),dtype=np.int64)),
                'guarded_cumulative':packed(np.array(psums,dtype=np.int64))}
        rows.append({'experiment':'B5-T1-cubic',**base,**values,'unguarded_U':ung,'bare_pairs':bare,
                 'log_log_c_hi':env['log_log']['upper_as_rational'],'buchstab_c_hi':env['buchstab']['upper_as_rational'],
                 'endpoint_log_log_c_hi':str(Fraction(env['endpoint_ratio_enclosures']['log_log'][1],SCALE)),
                 'unit_slope_additive_defect_hi':str(Fraction(env['unit_slope_additive_log_log_defect'][1],SCALE)),
                 'discrete_nonresonant_c_hi':str(Fraction(env['discrete_nonresonant_supremum'][1],SCALE))})
        rows.extend({'experiment':'B5-T1-dyadic',**base,**r} for r in shells)
        result.append(record)
        if i%6==5: print('cubic',scale,flush=True)
    return {'owner_field':owners,'OMC_columns':OMC,'OMC':packed(omc),
            'profiles_columns':['p','guarded_U','unguarded_U'],
            'target_rows':result,'cutoff_matrix':z},rows,None


def audit(config,res,unused):
    rows=res['target_rows']
    E=[x['target'] for x in rows]
    p,lp,gp,truth=board(max(E),'audit')
    n=len(lp)
    errors=int(digest(lp,gp)!=res['owner_field']['uncompressed_sha256'])
    del gp
    counts,omc,hist=center_stats(p,lp,truth,E,res['cutoff_matrix'],bare=True)
    errors+=int(np.any(omc!=unpack(res['OMC'])))
    compared=0
    for j,(e,r) in enumerate(zip(E,rows)):
        x=counts[j,0]
        use=(p>r['z'])&(p<=isqrt(e))
        actual=np.column_stack((p[use],hist[j,0,0,use],hist[j,0,1,use]))
        errors+=int(np.any(actual!=unpack(r['profiles'])))
        errors+=int([int(x[k]) for k in (0,1,4,9,10,13,14,15,16)]!=
                  [r[n] for n in ('F','U','W','unguarded_U','pairs_with_one_bare_crossing',
                          'sparse_pairs_below_clip','sparse_pairs_in_clip','sparse_pairs_above_clip','sparse_pairs_hit')])
        errors+=int(r['BS2_floor']!=int(omc[j,6]) or r['P2']!=0)
        if r['bare_example']:
            a,b,c,d=r['bare_example']
            errors+=int(a*b!=d or c+d!=e or truth[c//2]!=1 or truth[d//2]!=0 or d>=b*b)
        compared+=int(use.sum())
    return {'audited_targets':len(rows),'audited_conductor_rows':compared,'audited_odd_owner_slots':n,
            'audited_bare_crossings':sum(x['pairs_with_one_bare_crossing'] for x in rows),
            'soundness_violations':errors}


if __name__=='__main__':
    run('b5_t1',build,audit,{'scales':SCALES},{'scales':[10**6]})
