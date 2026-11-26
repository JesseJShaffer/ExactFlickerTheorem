"""Same-target promotion split: transport old legal witnesses, then add new ones."""
import json,math
import numpy as np
from reset import R,LANES,SELECT,ROOT,compile_depth,rail_wave,write,ceildiv,wave_horizon_primes,promotion

def main():
    E0=25281602;n=60000;Es=E0+2*np.arange(n);W=720;Wp=5040;P=wave_horizon_primes(5040-1);P8=promotion(7,P)
    D,*_=compile_depth(8,E0,n,P8)
    old=np.zeros_like(D);fresh=np.zeros_like(D);right=np.zeros_like(D)
    for k,(e,ra,rb) in enumerate(LANES):
        ts=np.flatnonzero(Es%12==e);Q=Es[ts]//12;c=(ra+rb-e)//12
        l=max(0,ceildiv(E0-Wp-rb,12));h=ceildiv(int(Es[-1])+1-rb,12)
        _,_,u=rail_wave(rb,l,h,P8);fl=ceildiv(3-ra,12);fh=ceildiv(Wp-ra,12)
        _,_,b=rail_wave(ra,fl,fh,P8)
        for i0 in np.flatnonzero(b):
            i=fl+int(i0);a=12*i+ra;d=min(a,Wp-1-a)//2
            if d<1:continue
            hit=u[Q-c-i-l];v=d*hit
            if min(a,W-1-a)>=2:
                assert d==a//2
                old[ts,k]=np.maximum(old[ts,k],v);right[ts,k]=np.maximum(right[ts,k],a*hit)
            else:fresh[ts,k]=np.maximum(fresh[ts,k],v)
    assert np.array_equal(old,right//2)
    assert np.array_equal(D,np.maximum(old,fresh))
    rows=[]
    for e in range(0,12,2):
        ts=np.flatnonzero(Es%12==e)
        for policy,ks in [('full',[k for k,l in enumerate(LANES) if l[0]==e]),('safe',[k for k,l in enumerate(LANES) if l[0]==e and l[2]!=1]),('preferred',[k for k,l in enumerate(LANES) if l==(e,*SELECT[e])])]:
            a=old[ts][:,ks].max(axis=1);b=fresh[ts][:,ks].max(axis=1);z=D[ts][:,ks].max(axis=1)
            rows.append(dict(family=f'E{e:02}',policy=policy,targets=len(ts),retained_min_width=2*int(a.min()),new_min_width=2*int(b.min()),promoted_min_width=2*int(z.min()),retained_zero=int((a==0).sum()),new_strictly_improves=int((b>a).sum()),all_checks_pass=True))
    write('promotion_transport.csv',rows);print('PASS',len(rows),'rows;',int(np.count_nonzero(D>old)),'lane-target strict improvements')
if __name__=='__main__':main()
