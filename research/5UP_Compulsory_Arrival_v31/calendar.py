#!/usr/bin/env python3
"""Causal PA/K/N birth calendar. Fixed disjoint extremis clips; each upper
address is classified exactly once by native pulses (not per comparison).
At target E only the least-donor header is new per compatible mod6 rail.
Seed pending arrivals from headers born before the observed interval.
"""
from stress import *

def channels(x,P):
    # all x in unit rails; P from 7! alphabet; first-owner and powered mask
    owner=np.zeros(len(x),np.int32);powered=np.zeros(len(x),bool)
    for p in P:
        if p*p>int(x.max()):break
        hit=(x>=p*p)&(pulse(x,p)==1);owner[(owner==0)&hit]=p
        powered |= pulse(x,p*p)==1
    assert not np.any(powered&(owner==0))
    return np.where(owner==0,0,np.where(powered,2,1)).astype(np.int8),owner

def main():
    P=seed(5039);summ=[];binding=[];headers=[];checks=Counter();start=time.monotonic()
    for label,L,U in [('parent',120,600),('child',60,660),('promoted',120,4920)]:
        A=np.arange(L|1,U,2,dtype=np.int64);low=native(A,P);check(A,low,P);A=A[low&np.isin(A%12,list(R))];assert A[-1]<E0//2
        # physical upper samples generated once from native pulse alphabet.
        b0=E0-int(A.max());b1=E1-int(A.min());B=np.arange(b0,b1+1,2,dtype=np.int64);kind,owner=channels(B,P);check(B,kind==0,P)
        # audit square component independently: square divisors (not pure square test).
        sq=np.zeros(len(B),bool)
        for p in P:
            if p*p>b1:break
            if p==2:continue
            q=p*p;f=((b0+q-1)//q)*q
            if f%2==0:f+=q
            if f<=b1:sq[(f-b0)//2::q]=True
        assert np.array_equal(sq,kind==2)
        total=np.zeros((3,COUNT),np.int32);fresh=np.zeros((3,COUNT),np.int32);rail_total=np.zeros((4,3,COUNT),np.int32);nshifts=0;nbirth=0;seedbirth=0
        # Split lower donors by mod6 parent rail. The upper rail of a fixed b
        # is constant; future lower rail alternates, preserving E mod12.
        for r in (1,5):
            aa=A[A%6==r];base=int(aa[0]);offsets=(aa-base)//2;assert np.all(offsets%3==0)
            for s in (1,5):
                Bs=B[B%6==s];idx=(Bs-b0)//2;K=kind[idx];bt=(Bs+base-E0)//2
                assert np.all((Bs+base-E0)%2==0)
                for b,k,t in zip(Bs,K,bt):
                    # current birth classification known at t; schedule all
                    # future arrivals from same b through lower gap offsets.
                    b,k,t=int(b),int(k),int(t);js=t+offsets;ok=(js>=0)&(js<COUNT);js=js[ok]
                    if not len(js):continue
                    total[k,js]+=1;nbirth+=1;seedbirth+=t<0;nshifts+=len(js)
                    if 0<=t<COUNT:fresh[k,t]+=1
                    for ur in (1,5,7,11):
                        jj=js[aa[ok]%12==ur];rail_total[(1,5,7,11).index(ur),k,jj]+=1
                # Record exact gap alphabet and initial/end header shape.
                headers.append(dict(case=label,lower_mod6=r,upper_mod6=s,least_lower=base,donors=len(aa),max_offset_steps=int(offsets[-1]//3),birth_addresses=len(Bs),negative_births=int((bt<0).sum()),lower_gap_steps=';'.join(map(str,np.diff(aa)//6))))
        # Independent per-target actual PA/K/N counts via reflected address.
        # This full comparison is audit only, not used by calendar producer.
        stats=defaultdict(Counter);miss=[];freshonly=[]
        for t in range(COUNT):
            E=E0+2*t;e=E%12;legal=np.isin((E-A)%12,list(R));as_=A[legal];b=E-as_;v=kind[(b-b0)//2]
            expected=np.bincount(v,minlength=3);assert np.array_equal(total[:,t],expected)
            for ir,ur in enumerate((1,5,7,11)):
                assert np.array_equal(rail_total[ir,:,t],np.bincount(v[as_%12==ur],minlength=3))
            due=total[:,t]-fresh[:,t];assert np.all(due>=0);assert fresh[:,t].sum() in (1,2)
            # Header-only actual positive is a genuine new fixed-upper birth,
            # not a failed search for a finite-history ancestor.
            z=stats[e];z.update(targets=1,PA=int(total[0,t]),K=int(total[1,t]),N=int(total[2,t]),fresh_PA=int(fresh[0,t]),fresh_K=int(fresh[1,t]),fresh_N=int(fresh[2,t]),due_PA=int(due[0]),due_K=int(due[1]),due_N=int(due[2]),zero=int(total[0,t]==0),no_due=int(due[0]==0),birth_only=int(total[0,t]>0 and due[0]==0))
            if total[0,t]==0 or due[0]==0:
                miss.append(E)
                binding.append(dict(case=label,E=E,family=f'E{e:02}',PA=int(total[0,t]),K=int(total[1,t]),N=int(total[2,t]),due_PA=int(due[0]),fresh_PA=int(fresh[0,t]),winning_pairs=';'.join(f'{a}+{E-a}' for a,k in zip(as_,v) if k==0),header_support=';'.join(f'{int(aa)}:{E-int(aa)}:{int(kind[(E-int(aa)-b0)//2])}:{int(owner[(E-int(aa)-b0)//2])}' for aa in [min(A[A%6==r]) for r in (1,5) if (E-r)%6 in (1,5)])))
            checks['target_PKN']+=1;checks['rail_PKN']+=4
        for e,z in sorted(stats.items()):summ.append(dict(case=label,family=f'E{e:02}',**z))
        a=Counter();[a.update(z) for z in stats.values()];print(label,dict(a),'header events',nbirth,'seed events',seedbirth,'scheduled incidences',nshifts,flush=True)
        checks['header_events']+=nbirth;checks['initial_backlog_events']+=seedbirth;checks['scheduled_incidences']+=nshifts
    write('calendar_species.csv',summ);write('calendar_binding.csv',binding);write('calendar_headers.csv',headers);(ROOT/'calendar_audit.json').write_text(json.dumps(dict(checks,seconds=time.monotonic()-start),indent=2)+'\n')
if __name__=='__main__':main()
