import sys,math,csv
from pathlib import Path
from bisect import bisect_right
sys.path.insert(0,str(Path(sys.argv[1])/'research/LegendreHardeningLab_v364'))
from eft_set_spec import recursive_prime_wave_bank

def rough(X,c,P):
    h=math.isqrt(X)
    V=[X//i for i in range(1,h+1)]+list(range(X//h-1,0,-1))
    G={x:x-1 for x in V}
    ops=0
    for p in P:
        if p>c or p*p>X:break
        for x in V:
            if x<p*p:break
            G[x]-=G[x//p]-G[p-1]
            ops+=1
    return G[X],ops

def trim(l,r):
    if r<l:return 0,0
    rows=[(1,0,1)]
    for p in (2,3,5,7,11,13):
        more=[]
        for m,a,w in rows:
            for b in sorted({0,(-2)%p}):
                more.append((m*p,a+m*((b-a)*pow(m,-1,p)%p),-w))
        rows+=more
    return sum(w*((r-a)//m-(l-1-a)//m) for m,a,w in rows),len(rows)

def run(n,W,tag):
    P=recursive_prime_wave_bank(n)
    a=n*n//W+1
    b=(n+1)**2//W
    L=a*W;U=b*W-1
    if tag in ['pin','next']:
        L=n*n+1+W*(tag=='next');U=L+W-1
    assert n>=17 and L<=U and n*n<L and U<(n+1)**2
    c=n//2
    assert (c+1)**3>U
    r,ops=rough(U,c,P);s,ops2=rough(L-1,c,P)
    D=len(P)-bisect_right(P,c)
    m=(U-L)//2
    E=max(0,bisect_right(P,m)-bisect_right(P,c))
    l=(L+m-1)//m if E else 1
    u=U//(c+1)-2 if E else 0
    T,crt=trim(l,u)
    K=D+min(E,T)
    return (n,W,tag,L,U+1,(U+1-L)//W,r-s,D,E,l,u,T,K,r-s-K,len(P),ops+ops2,crt,0,0)

out=csv.writer(sys.stdout,lineterminator='\n')
out.writerow('N W tag start end height rough D E lo hi T K margin source_count quotient_updates crt_terms target_queries target_singletons'.split())
for n in [17,23,29,45,46,92,209,210,315,719,720,3465,10000,45045,295367]:
    P=recursive_prime_wave_bank(n)
    v=1
    for p in P:
        if 3*v*p>2*n:break
        w,v=v,v*p
    for W,tag in [(w,'old'),(v,'new')]+([(6,'pin'),(6,'next')] if n in [23,29] else []):
        out.writerow(run(n,W,tag))
