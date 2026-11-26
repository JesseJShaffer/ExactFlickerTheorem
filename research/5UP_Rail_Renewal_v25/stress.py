#!/usr/bin/env python3
"""Targeted single-lane falsification on contiguous 7! A.7 resets."""
from rail_renewal import *
def main():
    N=7;A=math.factorial(N);W=math.factorial(N-1);delta=120;k=60;resets=1000;H0=A*A-resets*delta
    P=wave_horizon_primes(A-1);l,h=interval(H0,W,delta,0,'extremis');assert all(interval(H0,W,delta,s,'extremis')==(l,h) for s in range(k))
    F=Arm(3,2,l,h,P);R=Arm(H0-1,-2,l-k*resets+1,h,P)
    # R's local index is signed, but actual physical endpoints are positive and < A^2.
    f={r:lane_array(F,r) for r in RAILS};r={r:lane_array(R,r) for r in RAILS}
    out=[];fail=[]
    for e in range(0,12,2):
        Es=np.arange(H0+2+(e-(H0+2))%12,A*A+1,12,dtype=np.int64);counts={}
        for a,b in lanes(e):
            fl,fh,B,D,_=f[a];rl,rh,C,T,_=r[b];c=(a+b-e)//12;qs=Es//12-c-fl-rl
            # packed direct PA convolution; integer radix > maximum coefficient, no carry.
            low=B-D;up=C-T;v=int.from_bytes(low.astype('<u2').tobytes(),'little')*int.from_bytes(up.astype('<u2').tobytes(),'little')
            digits=np.frombuffer(v.to_bytes(2*(len(low)+len(up)), 'little'),dtype='<u2');assert min(qs)>=0 and max(qs)<len(digits)
            counts[(a,b)]=digits[qs].astype(np.int64)
        full=sum(counts.values());safe=sum(v for (a,b),v in counts.items() if b!=1);chosen=counts[SELECT[e]]
        for i in np.where((chosen==0)|(safe==0)|(full==0))[0]:
            E=int(Es[i]);H=H0+delta*((E-H0-2)//delta);s=(E-H-2)//2;assert interval(H,W,delta,s,'extremis')==(l,h)
            # audit failed targets via trial division on actual physical pairs, not producer.
            def prime(x):return x>=2 and all(x%p for p in P if p*p<=x)
            vals=Counter((a%12,(E-a)%12) for a in range(3+2*l,3+2*h,2) if prime(a) and prime(E-a))
            assert all(vals[key]==v[i] for key,v in counts.items())
            fail.append(dict(E=E,H=H,s=s,family=f'E{e:02}',full=int(full[i]),safe=int(safe[i]),selected=int(chosen[i]),lane_counts=';'.join(f'{a}->{b}:{v[i]}' for (a,b),v in counts.items())))
        out.append(dict(family=f'E{e:02}',targets=len(Es),full_min=int(full.min()),safe_min=int(safe.min()),selected_min=int(chosen.min()),full_zero=int((full==0).sum()),safe_zero=int((safe==0).sum()),selected_zero=int((chosen==0).sum())))
    write(Path(__file__).parent,'stress_summary.csv',out)
    if fail:write(Path(__file__).parent,'stress_failures.csv',fail)
    print('H0',H0,'H1',A*A,'targets',sum(x['targets'] for x in out));print(*out,sep='\n');print('failures',len(fail))
if __name__=='__main__':main()
