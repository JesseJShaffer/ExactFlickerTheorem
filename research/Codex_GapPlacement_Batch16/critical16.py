"""Enumerate every two-level cutoff phase between two small physical scale charts."""
from core16 import *
from b12_budget import bands
from balls16 import iv,I,ends

def spectrum(X,alpha,disjoint):
    width=root(X**alpha,100);start=X+(sum(root(X**a,100) for a in range(60,alpha)) if disjoint else 0)
    lo=start+1;hi=start+width;z=root(hi,4);ps=primes(math.isqrt(hi))
    lower=root(hi**44,100);upper=root(hi**48,100)
    cuts=[lower]+[int(p) for p in ps if lower<p<=upper]
    first=lo+(5-lo)%6;n=(hi-first)//6+1
    edges=np.array(bands(z,math.isqrt(hi)),np.int64);ns=len(edges)
    f=kernel('b13_caps').profiles;a=ctypes.c_void_p;i=ctypes.c_int64
    f.argtypes=[i,i,i,a,i,i,a,i,a,i,a];f.restype=i
    values=[]
    for batch in range(0,len(cuts),12):
        qs=np.asarray(cuts[batch:batch+12],np.int64);nq=len(qs)
        out=np.zeros((2*nq,ns,5),np.int64)
        m=f(first,n,6,ps.ctypes.data,len(ps),z,qs.ctypes.data,nq,edges.ctypes.data,ns,out.ctypes.data)
        for q,row in zip(qs,out[nq:]):
            stages=[dict(hi=int(h),raw=int(v[0]),D=int(v[1])) for h,v in zip(edges,row)]
            values.append([int(q),optimize(stages,m)['ratio']])
    return hi,values

def trace():
    results=[]
    for alpha,disjoint in ((60,False),(65,True)):
        spectra=[spectrum(x,alpha,disjoint) for x in (10**6,10**7)]
        vals=[Q(s[1][0][1]) for s in spectra];events=[]
        for i,(h,rows) in enumerate(spectra):
            for p,r in rows[1:]:
                l,u=ends(iv.ln(I(p))/iv.ln(I(h)))
                events.append((l,u,i,p,h,Q(r)))
        events.sort()
        prev=Q(44,100);phases=[['11/25',vals[1]<=vals[0]]]
        for l,u,i,p,h,r in events:
            assert prev<l<=u<Q(48,100);prev=u
            vals[i]=r;flag=vals[1]<=vals[0]
            if flag!=phases[-1][1]:phases.append([f'log({p})/log({h})',flag])
        results.append(dict(alpha=alpha,disjoint=disjoint,cutoffs=[len(r) for _,r in spectra],
            phase_starts=phases,range=['11/25','12/25'],suffix=phases[-1][0] if phases[-1][1] else None))
    return results
