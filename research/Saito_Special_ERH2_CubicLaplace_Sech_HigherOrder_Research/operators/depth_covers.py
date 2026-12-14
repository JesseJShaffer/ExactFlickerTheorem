"""All-scale proof of sufficient/insufficient status at the four Siegel-target prefixes."""
from ladder import *
from mpmath import iv
from scipy.optimize import minimize_scalar
from time import monotonic

def propose(field,X,f,c):
    # Proposals are untrusted. All tests below use the original irrational
    # x=1/2-c/log(D) with both endpoints directed.
    xx=.5-float(c)/log(field)
    def obj(a):
        return apmargin(field,X,f,a,2)+2*(apH(f,a,xx)-apH(f,a,0))
    l=float(LOW[f]);p=[l]+[float(q/100) for q in range(51,201,2) if q/100>l]+[2.5,3,4,6,8]
    i=max(range(len(p)),key=lambda k:obj(p[k]))
    return max(LOW[f],F(round(1e7*minimize_scalar(lambda t:-obj(t),bounds=(p[max(0,i-1)],p[min(i+1,len(p)-1)]),method='bounded').x),10**7))

def witness(d,X,f,a,x):
    return box(2*H(f,a,x)-budget(d,X,f,a))
@cache
def basic(d,X,f,l):
    c,g=constant(d)
    _,r,j,k=prime(d,X,f,l)
    return -c-g*arch(f,l)+N(r+k-j)

@cache
def pole(f,r):
    return 2*H(f,r,F(1,2))

def certify(d,X,f,c):
    x=N(F(1,2))-N(c)/iv.log(d)
    a=propose(d,X,f,c)
    v=witness(d,X,f,a,x)
    if v[0]>0:return dict(status='witness',a=str(a),margin=v)
    tail=end(basic(d,X,f,F(8)),1)
    assert tail<0
    start=F(1) if f=='K3' else F(1,2);endA=F(8)
    leaves=[];new=None
    def certify_cell(l,r,remaining):
        nonlocal new
        if new:return
        v=end(2*H(f,l,x)+basic(d,X,f,l)-pole(f,r),1)
        if v<0:
            leaves.append((str(l),str(r),int((v*10**12).__ceil__())));return
        if remaining<=0:raise ArithmeticError(f'Parameter cell still unresolved: {d} {X} {f} {c} {l} {r}.')
        mid=(l+r)/2
        g=witness(d,X,f,mid,x)
        if g[0]>0:
            new=dict(status='witness',a=str(mid),margin=g);return
        certify_cell(l,mid,remaining-1);certify_cell(mid,r,remaining-1)
    edges=sorted({start,endA,*[F(k,4)for k in range(2,33)if start<F(k,4)<endA]})
    for l,r in zip(edges,edges[1:]):certify_cell(l,r,26)
    return new if new else dict(status='infeasible_every_scale',tail_upper_1e12=int((tail*10**12).__ceil__()),continuous_cover_upper_1e12=leaves)

def main():
    base=json.loads((ROOT/'depth'/'depth.json').read_text())
    out=[];overlays=[]
    for row in base['minima']:
        d,f=row['D'],row['family']
        for key,th in row['minimum_sufficient_theta2'].items():
            c=F(key);k=th or 5;news=[];proof=None
            while k>1:
                X=isqrt(d**(k-1))
                q=certify(d,X,f,c)
                if q['status']=='infeasible_every_scale':
                    proof=dict(theta2=k-1,X=X,**q);break
                news.append(dict(theta2=k-1,X=X,**q));k-=1
            if news:
                overlays.extend(dict(D=d,family=f,c0=key,**q)for q in news)
            out.append(dict(D=d,family=f,c0=key,minimum_theta2=None if k==5 else k,
                            grid_theta2=th,smaller_prefix_proof=proof,improved_witnesses=news))
    dest=ROOT/'operators'/'depth_covers.json'
    dest.write_text(dumps(dict(evidence_class='CERTIFIED_FINITE',scale=10**12,rows=out,overlays=overlays)))
if __name__=='__main__':main()
