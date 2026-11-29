"""Scale-growing terminal cofactor strips and the dynamic-program lower envelope."""
from collections import Counter
from core17 import *
from t1gen import ANCHORS,support_bounds

def rounded(n,A):return ((n+A-1)//A)*A

def measure(shell,widths,target,lastwidth):
    s=shell['S'];end=shell['rows'][0]['end'];c=shell['c'];z=shell['z'];B=shell['dense_cap']
    hi=(s+1)**2-1;lo=s*s+1;seed=primes(c+10000)
    p0=int(seed[seed.searchsorted(z,'right')]);q0=int(seed[seed.searchsorted(c,'right')])
    def scan(W):
        floor=max(1,end-W+1)
        src=primes(max(c+100,hi//(floor*p0)))
        counts=Counter()
        for pv in src[src.searchsorted(z,'right'):src.searchsorted(min(c,hi//(floor*q0)),'right')]:
            p=int(pv);top=min(B//p,hi//(floor*p))
            for qv in src[src.searchsorted(c,'right'):src.searchsorted(top,'right')]:
                q=int(qv);pq=p*q
                start=max(floor,(lo+pq-1)//pq,(q+p-1)//p)|1
                for k in range(start,hi//pq+1,2):counts[k]+=1
        assert max(counts)==end
        first=floor|1
        lp=odd_owners(first,1+(end-first)//2,primes(math.isqrt(end)))
        live={k for k in counts if k>=2 and lp[(k-first)//2]==0}
        return counts,live
    cap=max(max(widths),lastwidth+210,210)
    while True:
        counts,live=scan(cap)
        if len(live)>=target:break
        cap=min(end,2*cap)
        if cap==end and len(live)<target:raise ValueError('exhausted terminal carrier')
    critical=end-sorted(live,reverse=True)[target-1]+1
    adaptive=rounded(max(critical,lastwidth+1,root(s,3)),210)
    if adaptive>cap:counts,live=scan(adaptive)
    rows=[]
    for W in sorted(set([adaptive,critical,max(1,critical-1)]+widths)):
        ks=[k for k in counts if end-k<W]
        def vec(flag):return np.array([counts[k] for k in ks if (k in live)==flag],dtype=np.int64)
        cvec,pvec=vec(False),vec(True);C=len(cvec);g=len(pvec)
        cm,pm=support_bounds(cvec),support_bounds(pvec);N=cm[0]+pm[0];V=cm[1]+pm[1];a=C+g
        floor=max(0,-((math.isqrt(g*C*(a*V-N*N))-g*N)//a)) if a else 0
        all_moments=support_bounds(np.r_[cvec,pvec])
        independent_floor=max(0,all_moments[3]-cm[4])
        assert independent_floor<=g
        assert floor<=pm[0] and (cm[3]<=C<=cm[4]) and pm[3]<=g<=pm[4]
        rows.append(dict(W=W,g=g,C=C,PA=pm[0],c_bounds=cm,prime_bounds=pm,all_bounds=all_moments,active_prime_floor=independent_floor,
           C_over_g=ratio(C,g),pincer=[ratio(cm[3],pm[4]),ratio(cm[4],pm[3])],kappa=ratio(C*cm[1],cm[0]**2),centered_PA=floor))
    gr={r['W']:r['g'] for r in rows}
    assert gr[critical]>=target and gr[critical-1]<target and gr[adaptive]>=target
    ref=shell['rows'][-1];r=next(a for a in rows if a['W']==60060)
    assert [r['g'],r['kappa']]==[ref['g_prime'],ref['kappa']]
    return dict(S=s,B=B,end=end,p0=p0,q0=q0,critical=critical,adaptive=adaptive,g=gr[adaptive],target=target,widths=rows,
                witness_k=sorted((k for k in live if end-k<adaptive),reverse=True))
def run():
    b=old16('t1');rows=[];last=0;lastwidth=0
    for shell in b['shells']:
        s=shell['S'];ws=[60060]+[rounded(t,A) for t in (root(s,3),math.isqrt(s)) for A in (210,840,2310)]
        r=measure(shell,ws,last+1,lastwidth);rows.append(r);last=r['g'];lastwidth=r['adaptive']
    charts=[]
    for c in b['whole_shell_charts']:
        out=[]
        for a in c['anchors']:
            v=optimize(a['stages'],c['m']);assert v['optimal']==a['optimal'] and v['cuts']==a['cuts']
            out.append([a['A'],v['optimal'],v['cuts']])
        best=min(v[1] for v in out)
        assert [a for a,x,_ in out if x==best]==c['minimizers']
        charts.append(dict(S=c['S'],m=c['m'],winning=c['minimizers'],costs=out,excess=[x-best for _,x,_ in out]))
    return dict(shells=rows,charts=charts)

