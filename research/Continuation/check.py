from pathlib import Path
from math import isqrt
from itertools import product
def grid(n,w):
    a=n*n//w+1
    return a,(n+1)**2//w-a
def pack(h,edges):
    f=[0]*(h+1)
    for j in range(1,h+1):
        f[j]=max([f[j-1]]+[f[i]+c for i,c in edges.get(j,[])])
    return f[-1]
for h in range(2,10):
    for bits in product((0,1),repeat=h-1):
        g=pack(h,{i+2:[(i,v)] for i,v in enumerate(bits)})
        assert g==sum((len(r)+1)//2 for r in ''.join(map(str,bits)).split('0'))
lines=Path('pairs.txt').read_text().splitlines()
for i in range(0,len(lines),2):
    w,t,s,c,j,k,u,v=map(int,lines[i+1].split())
    d=list(map(int,lines[i].split()[2:]))
    assert lines[i].split()[:2]==['pairs',str(w)] and d==sorted(set(d)) and d[0]==k and d[-1]<=t
    assert min(x for x in d if isqrt(x*w)**2<x*w and (x+2)*w<=(isqrt(x*w)+1)**2)==v
    print(dict(width=w,sources=s,distinct_wave_indices=t+1,singleton_unit_cells=(t+1)*c,halo_inclusive_cells=(t+(t+2**20-1)//2**20)*c,dead_pairs=len(d),target_prime_queries=0))
assert (w,t,d)==(210,419047619,[415437003])
n=isqrt(d[0]*w)
a,h=grid(n,w)
assert (n,a,h)==(295367,415436499,2812)
assert a+h-2<=t
print('shell, first, height, dead offset, lower',n,a,h,d[0]-a,pack(h,{i+2:[(i,1)] for i in range(h-1) if a+i not in d}))
end=isqrt(w*t-1)
assert grid(end,w)[0]<=t<grid(end+1,w)[0]
print('end root',end,'last grid',grid(end,w),'next grid',grid(end+1,w))
for n in range(210,420):
    a,h=grid(n,210)
    assert grid(n+210,210)==(a+2*n+210,h+2)
    if grid(n+1,210)[1]<h:
        print('height drop',n,h,grid(n+1,210)[1])
        break
data={int(lines[i].split()[1]):(list(map(int,lines[i+1].split())),set(map(int,lines[i].split()[2:]))) for i in range(0,len(lines),2)}
stop=1
for w,h,lo,hi in [(2,1,2,3),(2,2,3,5),(6,1,6,9),(6,2,9,16),(6,3,12,29),(24,1,24,72),(30,2,45,366),(210,2,315,295367)]:
    row,dead=data[w]
    j=row[5+h] if h<3 else min(i for i in dead if i+1 in dead)
    assert lo<=stop+1 and 2*lo>=(h+1)*w and grid(hi,w)[0]<j
    stop=hi
    print('first incidence relay',w,h,lo,hi,j)
assert stop>=420 and grid(420,210)[0]>0 and d[0]<t
