"""Support-limited lower weights, wing upper charges and constructive dual laws."""
from fractions import Fraction
from hashlib import sha256
from json import dumps
from math import prod,isqrt
from geometry import address,mass,next_cut,pieces,primes_to,rosser,supported,upper
from dual import enclosure,cube_refinement


def candidate_subtrees(ps,Q,stats,with_errors):
    def node(d,j,positive):
        main,budget=stats[d]
        value=(main if positive else -main)-(budget if with_errors else 0)
        for i in range(j):
            u=d*ps[i]
            if u>Q:break
            if positive:
                value+=node(u,i,False)
            else:
                if i and u*ps[i-1]>Q:break
                gain=node(u,i,True)
                if gain>0:value+=gain
        return value
    running=stats[1][0]
    for j,p in enumerate(ps):
        gain=node(p,j,False)
        assert gain<=0
        running+=gain
        yield running


def wing_series(n,R,Q,ps):
    L=2*n
    blocks=pieces(n,'wings',R)
    weights=[b.value(u) for b in blocks for u in range(b.lo,b.hi+1)]
    ranks=[0]*len(weights)
    assert len(weights)==2*R
    vals={e:sum(weights)*upper(e,0) for e in (4,6)}
    rows=[]
    limited={e:None for e in (4,6)}
    for i,p in enumerate(ps):
        for offset,b in enumerate(blocks):
            for u in range(b.lo+(-n*n-b.lo)%p,b.hi+1,p):
                address(n*n+u,p,n)
                idx=offset*R+u-b.lo
                r=ranks[idx]
                for e in (4,6):
                    vals[e]+=(upper(e,r+1)-upper(e,r))*weights[idx]
                ranks[idx]=r+1
        wup={e:Fraction(vals[e],upper(e,0)) for e in (4,6)}
        for e in (4,6):
            # Full polynomial on this prefix fits Q. Also test every shorter admissible prefix.
            if prod(ps[max(0,i+1-e):i+1])<=Q:
                if limited[e] is None or wup[e]<limited[e][0]:
                    limited[e]=(wup[e],p)
        rows.append({'U4':wup[4],'U6':wup[6],
            'bounded_U4':limited[4][0],'bounded_U6':limited[6][0],
            'bounded_U4_prime':limited[4][1],'bounded_U6_prime':limited[6][1]})
    return rows


def pack(rows,n,ps,normalizer,peak):
    good=[i for i,v in enumerate(rows) if v>0]
    # Every prefix tried, including when the changing wing upper charge is nonmonotone.
    best=max(good,default=-1)
    return {'largest_integer_z':next_cut(ps,best,n) if best>=0 else 1,
            'last_positive_prime':ps[best] if best>=0 else None,
            'positive_prefix_count':len(good),
            'number_scanned':len(ps),
            'normalized_margin_at_last_positive':str(Fraction(rows[best])/normalizer) if best>=0 else None,
            'lower_count_at_last_positive':str(Fraction(rows[best])/peak) if best>=0 else None,
            'grid_sha256':sha256(dumps([str(Fraction(x)/normalizer) for x in rows],separators=(',',':')).encode()).hexdigest()}


def scan(n,Q,name,R=0,coupled=False):
    ps=primes_to(n)
    den=prod(ps)
    blocks=pieces(n,name,R,coupled)
    full=mass(n,blocks)
    stats={}
    increments={p:[0,0] for p in ps}
    for d,fs in supported(ps,Q):
        M=full*(den//d)
        loss=abs(d*mass(n,blocks,d)-full)*(den//d)
        stats[d]=(M,loss)
        if fs:
            c=rosser(fs,Q)
            pair=increments[fs[-1]]
            pair[0]+=c*M-abs(c)*loss
            pair[1]+=c*M
    assert stats[1]==(full*den,0)
    ros=[];ros_main=[];running=full*den;canonical=running
    for p in ps:
        running+=increments[p][0];canonical+=increments[p][1]
        ros.append(running);ros_main.append(canonical)
    tree=list(candidate_subtrees(ps,Q,stats,True))
    tree_main=list(candidate_subtrees(ps,Q,stats,False))
    assert all(a<=b for a,b in zip(ros,tree))
    assert all(a<=b for a,b in zip(ros_main,tree_main))
    peak={'W0':1,'crown':R**3,'W1':(n+int(coupled))**2}[name]
    out={'evidence_class':'CERTIFIED_FINITE','N':n,'Q':Q,'window':name,'R':R,
        'physical_mass':full,'physical_piece_ends':[[n*n+b.lo,n*n+b.hi] for b in blocks],
        'canonical_main_only':{k:pack(v,n,ps,den*full,den*peak) for k,v in
            [('Rosser',ros_main),('subtree',tree_main)]},
        'exact_EM':{k:pack(v,n,ps,den*full,den*peak) for k,v in [('Rosser',ros),('subtree',tree)]}}
    if name=='crown':
        wing=wing_series(n,R,Q,ps)
        charges=('U4','U6','bounded_U4','bounded_U6')
        out['single_shell_deduction']={}
        for family,t in (('Rosser',ros),('subtree',tree)):
            dst={}
            for charge in charges:
                values=[v-den*w[charge] for v,w in zip(t,wing)]
                record=pack(values,n,ps,den*2*n*peak,den*peak)
                selected=record['last_positive_prime']
                if selected is not None:
                    w=wing[ps.index(selected)]
                    record['wing_charge_at_last_positive']=str(w[charge])
                    record['charged_prime_prefix']=w.get(charge+'_prime',selected)
                dst[charge]=record
            out['single_shell_deduction'][family]=dst
        out['wing_upper_at_last_head']={k:str(v) for k,v in wing[-1].items()}
    return out


def histogram_law(n,Q):
    ps=primes_to(n)
    minimal=next(i for i,p in enumerate(ps[:-1]) if p*ps[i+1]>Q)
    baseline=tuple(p for p in ps if p*p<=Q)
    heads=dict.fromkeys((baseline,ps[:minimal]))
    rows=[]
    for head in heads:
        a=cube_refinement(n,Q,enclosure(n,Q,head),head)
        untracked=[p for p in ps if p not in head]
        assert len(untracked)<2 or untracked[0]*untracked[1]>Q
        rows.append({'small':list(head),'law':a})
    found=[r['law']['cutoff'] for r in rows if r['law']['cutoff'] is not None]
    return {'evidence_class':'CERTIFIED_FINITE','bank_ceiling':n,'Q':Q,
         'baseline_v12_exclusion':rows[0]['law']['cutoff'],
         'best_certificate_from_two_splits':min(found) if found else None,'methods':rows}


def safeguards():
    for n in (12,21):
        for R in (2,4):
            for name in ('W0','W1','crown','wings'):
                bs=pieces(n,name,R)
                for d in range(1,6*n+1):
                    assert mass(n,bs,d)==sum(b.value(u) for b in bs for u in range(b.lo,b.hi+1) if (n*n+u)%d==0)
    for e in (4,6):
        from moments import upper_coefficients
        from geometry import score
        for r in range(64):
            assert upper(e,r)==score(upper_coefficients(e),r)>=int(r==0)*upper(e,0)
