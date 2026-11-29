"""Resolve boundary cases using smaller log bins and second-order interval quadrature."""
from common20 import *
import adaptive as base
from interval18 import Box,exactiv,expneg,sqrtbox,iv,I,pt
import gmpy2 as gp
def tables(h,kmax):
    j=np.arange(-13*h,4*h+1,dtype=np.int64); t=j.astype(float)/h # h is dyadic
    # Directed MPFR for the base function and both endpoint derivatives.
    def f(i,upper):
        with gp.context(precision=80,round=gp.RoundDown if upper else gp.RoundUp):
            zz=gp.exp(gp.mpfr(int(i))/(2*h))
        with gp.context(precision=80,round=gp.RoundUp if upper else gp.RoundDown):
            v=gp.erfc(zz)
            return np.nextafter(float(v),np.inf if upper else 0)
    lo=np.fromiter((f(i,False) for i in j),float,len(j));hi=np.fromiter((f(i,True) for i in j),float,len(j))
    z=expneg(-Box(t));der=expneg(-z)*sqrtbox(z) # >= |f0'| since sqrt(pi)>1
    dd=(.5+z[1:])*expneg(-z[:-1])*sqrtbox(z[1:])
    result=[Box(lo,hi)]
    # All subintegrals are nonnegative. The standard gamma_n cumsum bound
    # encloses every suffix even if reduction is strictly sequential.
    eps=4*len(j)*2.**-52
    for k in range(1,kmax+1):
        prev=result[-1]
        if k==2:dd=expneg(-z[:-1])*sqrtbox(z[1:])/2
        if k>=3:dd=Box(result[k-3].u[:-1])/4
        local=(prev[:-1]+prev[1:])/(4*h)
        error=dd/(24*h**3)
        a=np.maximum(0,(local-error).l);b=(local+error).u
        lo=np.r_[np.cumsum(a[::-1])[::-1]*(1-eps),0.]
        hi=np.r_[np.cumsum(b[::-1])[::-1]*(1+eps),0.]+1e-22
        result.append(Box(lo,hi*(1+1e-15)))
    return result
def run():
    raw=read(HERE/'t3_adaptive.json')['rows'];todo=[]
    for r in raw:
        for key,t in r['tests'].items():
            if t['first_possible']!=t['first_proved']:todo.append((r,key,t))
    out=[]
    for h in (2048,8192,32768,131072):
        if not todo:break
        base.mesh=h;tab=tables(h,max(t['first_possible'] for r,key,t in todo))
        pending=[]
        for r,key,t in todo:
            D=r['D'];mode=r['medium'];k=t['first_possible']
            def chars(N,physical):
                if mode=='split':return np.ones(N+1,np.int8)
                if mode=='physical':
                    n=np.arange(N+1,dtype=np.int64)
                    return np.where((n%2==0)|(n%5==0),0,np.where(n%4==1,1,-1)).astype(np.int8) if not r['physical_fundamental'] else base.prime_chars(n,D)
                raise ValueError(mode)
            x,N,bins,groups=base.histograms(D,False,chars)
            label=r['label'];w=dict(groups)[label]
            wheel={'ordinary':1,'W2':2,'W6':6,'W30':30,'W210':210,'PX':0}[label]
            prod=iv.pi**2/6 if not wheel else pt(math.prod((F(p*p,p*p-1) for p in (2,3,5,7) if wheel%p==0),start=F(1)))
            c=exactiv(iv.sqrt(iv.pi*x)*prod/2)
            val=(w*Box(tab[k].l[bins+1],tab[k].u[bins])).total()+Box(0,exactiv(2*iv.exp(-(N+1)*x)/(1-iv.exp(-x))).u)
            l,u=(val*c).ints(10**12)
            L=1/iv.ln(I(D)) if key=='log' else I(D)**pt(-F(key))
            a,b=exactiv(L).ints(10**12)
            if u<a or l>=b:
                out.append(dict(D=D,medium=mode,label=label,model=key,k=k,first=k if u<a else t['first_proved'],h=h,debit=[l,u],L=[a,b]))
            else:pending.append((r,key,t))
        todo=pending
    assert not todo
    return dict(scale=10**12,rows=out)
if __name__=='__main__':save('t3_refinement.json',run())
