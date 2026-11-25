"""Arithmetic-only checks of the V9 physical clipping and factorial reset cover.
No Goldbach witness assumptions. These checks are supplemental to the proofs.
"""
import math

def bounds(H,L,U,q=0):
    return max(3,H//4+1,U-H+1,q+1),min(H-1,L//2)

def ladder(N):
    D=math.factorial(N-1); m=N; end=N*(N+1)
    while m<end:
        nxt=min(end,3*m//2)
        assert m<nxt and 2*nxt<=3*m
        yield m*D,nxt*D
        m=nxt

def audit():
    n=0; f=0; r=0
    for H in range(24,241,2):
        for L in range(H+2,3*H//2+1,2):
            for U in range(L,3*H//2+1,2):
                a,b=bounds(H,L,U)
                if a<=b:
                    assert b<=L//2 and U-a<H
                for E in (L,U,(L+U)//2):
                    x,y=bounds(H,E,E)
                    assert x<=a and b<=y
                    assert max(0,y-x+1)-max(0,b-a+1)<=U-L
                    n+=1
                if U>L:
                    M=L+2*((U-L)//4); l1,h1=bounds(H,L,M); l2,h2=bounds(H,M+2,U)
                    assert l1<=a and b<=h1 and l2<=a and b<=h2
                    f+=1
    for N in range(5,21):
        ls=list(ladder(N)); assert ls[0][0]==math.factorial(N) and ls[-1][1]==math.factorial(N+1)
        assert all(b==c for (_,b),(c,_) in zip(ls,ls[1:]));assert all(a%2==b%2==0 for a,b in ls)
        assert all(b<math.factorial(N)**2 for a,b in ls);r+=len(ls)
    print(f'clip error checks={n}; nested bisections={f}; gap-free factorial rungs={r}')
if __name__=='__main__':audit()
