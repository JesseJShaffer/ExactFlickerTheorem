#!/usr/bin/env python3
"""Inspect an actual failed E02 lane and its physically reconstructed child."""
from rail_renewal import *
root=Path(__file__).parent;E=25316042;N=7;A=math.factorial(N);P=wave_horizon_primes(A-1);allrows=[]
for H,delta in [(25316040,120),(25316040,60)]:
    s=(E-H-2)//2;l,h=interval(H,720,delta,s,'extremis');L,U=qclip(3,2,l,h,7);ids=np.arange(L,U);x=12*ids+7;y=E-x;alive=np.ones(len(ids),bool)
    for p in P:
        if p*p>max(x.max(),y.max()):break
        lo=(x%p==0)&(x>=p*p);up=(y%p==0)&(y>=p*p);hit=lo|up
        if not hit.any():continue
        fresh=alive&hit;alive &= ~hit
        allrows.append(dict(E=E,H=H,delta=delta,rail='R7->R7',p=p,lower_raw=int(lo.sum()),upper_raw=int(up.sum()),same_source_overlap=int((lo&up).sum()),new_loss=int(fresh.sum()),surviving=int(alive.sum()),new_qa=';'.join(map(str,ids[fresh])),surviving_qa=';'.join(map(str,ids[alive]))))
    print('delta',delta,'slots',len(ids),'survivors',list(zip(x[alive],y[alive])),'last_new_owner',next(r['p'] for r in reversed(allrows) if r['new_loss']))
    if delta==120:assert not alive.any()
    else:assert alive.sum()==1
write(root,'E02_binding_overlay.csv',allrows)
# terminal narrow carrier check (delta=2): use native Wave-0 alphabet for lower prime headers.
H0=A*A-120000;R=Arm(H0-1,-2,-60000,2520,P);low=set(P);rr=[]
for r in csv.DictReader((root/'stress_failures.csv').open()):
    E=int(r['E']);S=(E-H0-2)//2;cnt=Counter()
    for a in range(3,718,2):
        if a in low and R.value((a-3)//2-S):cnt[(a%12,(E-a)%12)]+=1
    full=sum(cnt.values());legal=sum(v for (a,b),v in cnt.items() if a in RAILS and b in RAILS);safe=sum(v for (a,b),v in cnt.items() if a in RAILS and b in RAILS and b!=1)
    rr.append(dict(E=E,family=r['family'],full_including_prime3=full,full_unit_rails=legal,safe=safe,selected=cnt[SELECT[E%12]]))
write(root,'terminal_clip.csv',rr)
print('terminal failures',{k:sum(r[k]==0 for r in rr) for k in ('full_including_prime3','full_unit_rails','safe','selected')})
