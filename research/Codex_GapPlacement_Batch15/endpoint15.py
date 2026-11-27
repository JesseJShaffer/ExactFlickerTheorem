"""Full square-shell quotient enumeration restricted only in the cofactor coordinate."""
from common15 import *
from b14_common import conductors
from collections import Counter
def upper_endpoint(s,anchors):
    lo=s*s+1;hi=(s+1)**2-1;c=root(hi,3);z=math.isqrt(math.isqrt((c+1)**3-1))
    cap=(c+1)**3-(c-1)*c*c-1
    ps=conductors(c+max(10000,c//50),'native');j=int(ps.searchsorted(c,'right'));p0=int(ps[ps.searchsorted(z,'right')]);q0=int(ps[j])
    possible=hi//(p0*q0)
    def generate(floor):
        weights=Counter();admitted=0
        assert hi//(floor*p0)<ps[-1]
        for p_n in ps[ps.searchsorted(p0):ps.searchsorted(hi//(floor*q0),'right')]:
            p=int(p_n);end=min(hi//(floor*p),cap//p)
            for q_n in ps[j:ps.searchsorted(end,'right')]:
                q=int(q_n);pq=p*q
                k0=max(floor,(lo+pq-1)//pq,(q+p-1)//p)|1
                for k in range(k0,hi//pq+1,2):
                    assert lo<=p*q*k<=hi and q*q<=p*q*k
                    weights[k]+=1
                admitted+=1
        return weights,admitted
    width=max(anchors)
    while True:
        w,_=generate(possible-width)
        if w:break
        width*=2
    last=max(w);weights,admitted=generate(last-max(anchors)+1)
    assert max(weights)==last
    from t1 import endpoints
    samples=[]
    for A in anchors:
        first=last-A+1;start=first|1;counts=np.zeros((last-start)//2+1,np.uint32)
        for clock_prime in ps[1:ps.searchsorted(math.isqrt(last),'right')]:
            p=int(clock_prime);k=max(p,(start+p-1)//p)|1;counts[(p*k-start)//2::p]+=1
        cg=int((counts>0).sum());sub={k:v for k,v in weights.items() if k>=first}
        r=endpoints(sub);numer=cg*r.get('L',0);den=r.get('Q',0)**2
        samples.append(dict(A=A,physical_first=lo,physical_last=hi,cofactor_first=first,cofactor_last=last,
           geometric_C=cg,geometric_kappa=fraction(numer,den),geometric_pincer=pincer(numer,den),active=r))
    return dict(s=s,p0=p0,q0=q0,theoretical_max=possible,attained_max=last,pq_scanned=admitted,samples=samples)
