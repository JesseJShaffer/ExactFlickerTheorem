#!/usr/bin/env python3
"""Reconstruct physical A.7 child clips on the stress failures; no resampling."""
from rail_renewal import *
def main():
    root=Path(__file__).parent;bad=list(csv.DictReader((root/'stress_failures.csv').open()));N=7;A=math.factorial(N);P=wave_horizon_primes(A-1);H0=A*A-120000
    F=Arm(3,2,5,2520,P);R=Arm(H0-1,-2,-60000,2520,P)
    # All b <= A^2 (for these addresses > 7). F and R use exact source ownership, not a prime oracle.
    def eval_clip(E,H,d,W):
        s=(E-H-2)//2;l,h=interval(H,W,d,s,'extremis');cnt=Counter()
        S=(E-H0-2)//2
        for i in range(l,h):
            if F.value(i) and R.value(i-S):
                a=3+2*i;cnt[(a%12,(E-a)%12)]+=1
        return (sum(cnt.values()),sum(v for (a,b),v in cnt.items() if b!=1),cnt[SELECT[E%12]])
    out=[]
    for r in bad:
        E,H=map(int,(r['E'],r['H']));old=tuple(int(r[k]) for k in ('full','safe','selected'));d=120;v=eval_clip(E,H,d,720);assert v==old
        vals=[v];bounds=[(H,d)];prev=interval(H,720,d,(E-H-2)//2,'extremis')
        for depth in range(3):
            # physical halves in even coordinates. 30 -> 14 + 16, not fractional cut.
            d1=2*((d//2)//2);d2=d-d1
            if E>H+d1:H+=d1;d=d2
            else:d=d1
            curr=interval(H,720,d,(E-H-2)//2,'extremis');assert curr[0]<=prev[0] and prev[1]<=curr[1];prev=curr
            v=eval_clip(E,H,d,720);assert all(x<=y for x,y in zip(vals[-1],v));vals.append(v);bounds.append((H,d))
        # earlier factorial promotion keeps original reset and widens the actual extremis clip.
        # Same physical primality is certified by the 7! alphabet; no new source needed on this range.
        p=eval_clip(E,int(r['H']),120,5040);assert all(x<=y for x,y in zip(old,p))
        out.append(dict(E=E,family=r['family'],H=r['H'],old_full=old[0],old_safe=old[1],old_selected=old[2],**{f'd{j}_{k}':vals[j][i] for j in (1,2,3) for i,k in enumerate(('full','safe','selected'))},last_delta=d,promoted_full=p[0],promoted_safe=p[1],promoted_selected=p[2]))
    write(root,'repair.csv',out)
    for j in ('old','d1','d2','d3','promoted'):
        print(j,{k:sum(r[f'{j}_{k}']==0 for r in out) for k in ('full','safe','selected')})
    print('examples',out[:3]);print('full_fail',next(r for r in out if r['old_full']==0))
if __name__=='__main__':main()
