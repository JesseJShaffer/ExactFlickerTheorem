"""Fundamental circuits of the actual bounded divisor matrix for collar transitions."""
from atlas import *

def plus(dst,key,x):
    if not x:return
    dst[key]=dst.get(key,0)+x
    if not dst[key]:del dst[key]
def axpy(dst,src,k):
    for s,t in src.items():plus(dst,s,k*t)
def zerosum(v):
    return {k:t for k,t in v.items() if t}
def label(n,positive,mixed):
    if len(positive)!=1:return 'higher_or_cross_donor'
    s,unit=next(iter(positive.items()));assert unit==1
    f=factors(s)
    if len(f)==3 and len(set(f))==3 and all(a*b>2*n for a,b in combinations(f,2)):
        assert mixed=={-1:2,**{-p:-1 for p in f}}
        return 'A'
    if len(f)==4 and len(set(f))==4:
        edges=[(a,b) for a,b in combinations(f,2) if a*b<=2*n]
        deg=Counter(x for e in edges for x in e)
        if len(edges)>=4 and all(deg[x]>=1 for x in f) and all(a*b<=n for a,b in edges) and all(prod(x)>2*n for x in combinations(f,3)):
            expected={-1:3-len(edges),**{-p:deg[p]-1 for p in f},**{-a*b:-1 for a,b in edges}}
            assert mixed==zerosum(expected)
            return 'B'
    return 'higher_or_cross_donor'

def decompose(n,w,law0,law1):
    move={};axpy(move,law1,1);axpy(move,law0,-1)
    piv={};circuits=[];net={};cats=Counter();net_abs=Counter();zlog=0
    for s in sorted(k for k in move if k>0):
        head={s:F(1)}
        high={d:F(1) for d in dd(s,n) if d>n}
        while high:
            d=min(high)
            if d not in piv:
                t=high[d];piv[d]=({k:v/t for k,v in high.items()},{k:v/t for k,v in head.items()})
                break
            u,v=piv[d];t=-high[d];axpy(high,u,t);axpy(head,v,t)
        if high:continue
        # The mixed columns for each d<=N form a unit triangular divisor matrix.
        low={};mixed={}
        for atom,t in head.items():
            for d in dd(atom,n):plus(low,d,t)
        assert all(d<=n for d in low)
        union={d for atom in head for d in dd(atom,n) if d<=n}
        for d in sorted(union,reverse=True):
            t=-low.get(d,0)
            if not t:continue
            mixed[-d]=t
            for e in dd(d,n):plus(low,e,t)
        assert not low
        kind=label(n,head,mixed);mass=move[s];target=mass*mixed.get(-1,0)
        cats[kind]-=target
        net_abs[kind]+=abs(target)
        full={**head,**mixed};audit=Counter()
        for k,t in full.items():
            for d in dd(abs(k),n):audit[d]+=t
        assert not any(audit.values())
        native=logvec(n,full);surrogate=logvec(n,full,True);zlog+=int(not native)
        axpy(net,full,mass)
        circuits.append(dict(pivot_free_donor=s,kind=kind,signed_multiplier=str(mass),
                primitive_coordinates={str(k):str(t)for k,t in full.items()},
                native_log_zero=not native,surrogate_log_zero=not surrogate,
                target_burn=str(-target)))
    assert net==move
    burn=-move.get(-1,0);assert sum(cats.values())==burn
    return dict(N=n,W=w,initial_target=str(law0.get(-1,0)),final_target=str(law1.get(-1,0)),burn=str(burn),
            contributions={k:str(cats[k])for k in ('A','B','higher_or_cross_donor')},
            signed_burn_fractions={k:str(F(cats[k],burn)) if burn else None for k in ('A','B','higher_or_cross_donor')},
            gross_absolute_burn={k:str(net_abs[k])for k in ('A','B','higher_or_cross_donor')},circuits=circuits,
            native_log_zero_count=zlog,exact_reconstructed_coordinates=len(net),high_independent_rank=len(piv))

def run():
    seal()
    rows=[]
    for c in json.loads((HERE/'incidence_index.json').read_bytes()):
        n,w=c['N'],c['W']
        if w!=6 or n not in (512,1024,2048,4096):continue
        by={r['parameter']:law_read(r)for r in c['cases'] if r['family']=='BUF'}
        rows.append(decompose(n,w,by[1],by[c['first_zero']]))
    dump(ROOT/'receipts/w1_kernel_flows.json',dict(evidence_class='CERTIFIED_FINITE',basis='unit lower-divisor mixed columns, then increasing signed active smooth addresses, ascending high-row pivots',rows=rows,
         fraction_note='Signed algebraic contributions relative to the specified basis. They need not lie between zero and one. The equality is in the incidence kernel. Native and surrogate logarithmic charges are checked separately on each circuit.'))
if __name__=='__main__':run()
