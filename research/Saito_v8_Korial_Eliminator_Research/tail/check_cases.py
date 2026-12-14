"""Small independent checks of a clipped full period and a nonempty scaling case."""
from math import isqrt
from prices import W

def distinct(n):
    p=2;ds=[]
    while p*p<=n:
        if n%p==0:
            ds.append(p)
            while n%p==0:n//=p
        p+=1 if p==2 else 2
    if n>1:ds.append(n)
    return ds

def cases():
    N=1000000;p=2311;A=6
    lo=1000000043430;hi=lo+A*p
    assert lo%(A*p)==0 and N*N<lo<hi<=N*N+2*N+1
    z=isqrt(isqrt(isqrt(N**9)));raw=[0,0];paid=[]
    for m in range(lo,hi,p):
        k=m//p;raw[0]+=W[k%6];raw[1]+=W[(k+1)%6]
        for b in distinct(k):
            j=k//b
            if b>=p and p*b>z and j>2310:paid.append([m,k,j,b,W[j%6],W[(j+1)%6]])
    assert raw==[0,0] and paid==[[1000000054985,432713135,49915,8669,-1,1]]
    q,b,j=30047,30377,30031;M=q*b*j;n=isqrt(M)
    assert distinct(q)==[q] and distinct(b)==[37,821] and n==5235496
    assert n*n<M<=n*n+2*n and q*b>isqrt(isqrt(isqrt(n**9))) and q>30030 and b>=q
    cap=isqrt((n*n+2*n)//((30030+1)**2));assert cap==174
    return {'complete_6q_counterexample':{'tile':[lo,hi],'q':p,'raw_vector':raw,'retained':[paid[0]]},
            'W30030_nonempty_audit':{'n':n,'j':j,'a':q,'b':b,'least_shadow':37,'shadow_cofactor':821,
                                  'address':M,'safe_small_cutoff':cap}}
