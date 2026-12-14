"""Independent physical nibble wave and full exponent-factorization oracle at 13#."""
import json
from pathlib import Path
from math import comb, gcd,isqrt
from collections import Counter
from array import array
ROOT=Path(__file__).resolve().parents[1]
def tri(d,r):
    t=d*(d+1)//2
    return (t if not r else (-1)**d*comb(r-1,d-2)*(r-d)*(r-d-1)//2)
def main():
    W,H=30030,10**6
    residues=[r for r in range(W) if gcd(r,W)==1];lookup={r:i for i,r in enumerate(residues)}
    div=array('I',[0])*(H+1);ps=[]
    for q in range(2,isqrt(H)+1):
        if div[q]:continue
        ps.append(q)
        for n in range(q*q,H+1,q):
            if not div[n]:div[n]=q
    assert ps==[p for p in range(2,isqrt(H)+1) if all(p%d for d in range(2,isqrt(p)+1))]
    hist=Counter();names=Counter();slots=0
    for start in range(0,H+1,W):
        end=min(H,start+W-1);packed=bytearray((len(residues)+1)//2)
        for q in ps:
            if q<=13:continue
            for n in range(max(q*q,((start+q-1)//q)*q),end+1,q):
                pos=lookup.get(n-start)
                if pos is None:continue
                j,bit=pos//2,4*(pos%2)
                assert (packed[j]>>bit)&15<15
                packed[j]+=1<<bit
        for pos,r in enumerate(residues):
            n=start+r
            if n<=1 or n>end:continue
            remaining=n;fac=[]
            while remaining>1:
                p=div[remaining] or remaining;fac.append(p)
                while remaining%p==0:remaining//=p
            rank=sum(q*q<=n for q in fac)
            assert rank==(packed[pos//2]>>(4*(pos%2))&15)
            assert (rank==0)==(div[n]==0);hist[rank]+=1;slots+=1
    def ts(d):return sum(h*tri(d,r) for r,h in hist.items())
    def sh(m):return sum(c*comb(r,m)*tri(5,max(r-m,0)) for r,c in hist.items() if r>=m)
    j=dict(nibble_bytes_per_wave=(len(residues)+1)//2,exact_primes_gt13=hist[0],g3_lb=-(-ts(3)//6),g5_lb=-(-ts(5)//15),g7_lb=-(-ts(7)//28),g6_ub=ts(6)//21,
           g_m1_d6_lb=-(-sh(1)//15),exact_1strike_slots=hist[1],g_m2_d7_lb=-(-sh(2)//15),exact_2strike_slots=hist[2],violations=0)
    assert list(j.values())==[2880,78492,77782,78480,78492,78492,93285,93285,4260,4260,0]
    for a in range(24):
        for b in range(24):
            r=a+b;flag=9*sum((-1)**i*comb(r,i) for i in range(6))+comb(a,2)*comb(b,2)*(r-5)
            assert flag<=9*int(r==0)
    assert 9*(-comb(5,5))+comb(3,2)**2*(6-5)==0
    assert tri(5,6)==0
    (ROOT/'receipts/geode_H1m.json').write_text(json.dumps({'helpc_13p_H1M':j,'rank_hist':hist,'physical_independently_repriced':slots,'g2_grid_points':24**2,
       'wrong_base_at_3_3':9,'correct_value_at_3_3':0},sort_keys=True,indent=2)+'\n')
if __name__=='__main__':main()
