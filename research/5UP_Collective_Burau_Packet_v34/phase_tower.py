#!/usr/bin/env python3
"""Native Pn+1 replication of packet support. Complete periods are phase
projections, not claims of physical prime-pair coverage beyond legal J1 clips.
No simultaneous-congruence solver; choose each copy by direct source rays."""
from packet import write,excess,deletion_gain,ROOT
import csv, math, json
from collections import defaultdict
import numpy as np

def main():
    # Previous explicit exact packets, supplied in the conversation, and
    # prospectively selected 12! packets when available.
    old={0:[1663,1627,7499,1723,977,5087,811],2:[4813,4909,907,5209,8053,7237,1087],4:[1583,1607,1559,9767,8231,1523,1907],6:[1657,7433,911,1597,4973,3761,727],8:[4831,4987,4903,937,9319,853,829],10:[1601,1637,1493,6659,9803,9851,947,761]}
    banks=[('v33_exact_greedy',e,a) for e,a in old.items()]
    if (ROOT/'packet_donors.csv').exists():
        new=defaultdict(list)
        for r in csv.DictReader((ROOT/'packet_donors.csv').open()):
            if r['case']=='fact12':new[int(r['family'][1:])].append(int(r['a']))
        banks += [('v34_prospective',e,a) for e,a in sorted(new.items()) if a]
    rows=[];kill=[];checks=0
    H=math.factorial(12)
    for case,e,aa in banks:
        E0=H+(e or 12);D=np.array(aa,np.int64);M=1;S=np.ones((len(D),1),bool)
        for q in (5,7,11,13,17):
            # Only complete head phase cycles; all q² guards active here,
            # but the original narrow reset is NOT enlarged by this audit.
            assert E0-int(D.max())>=q*q
            oldcount=S.sum(axis=0);oldgood=oldcount>0;T=np.tile(S,(1,q))
            s=np.arange(M*q,dtype=np.int64);hits=(E0+12*s-D[:,None])%q==0
            new=T&~hits;counts=new.sum(axis=0).reshape(q,M)
            n=np.stack([S[D%q==r].sum(axis=0) for r in range(q)])
            assert np.array_equal(counts.sum(axis=0),(q-1)*oldcount)
            assert np.array_equal(counts.min(axis=0),oldcount-n.max(axis=0))
            extinct=((counts==0)&oldgood).sum(axis=0);assert np.array_equal(extinct,(oldgood&(n.max(axis=0)==oldcount)).astype(int))
            # Cyclic gap energy: replicate the actual old support on a circle.
            # If nonempty, removing points coalesces adjacent cyclic gaps.
            def cyc(mask):
                pts=np.flatnonzero(mask);L=len(mask)
                if len(pts)==0:return None
                d=np.diff(np.r_[pts,pts[0]+L]);return int((d*d).sum())
            prior=cyc(oldgood);rep=cyc(np.tile(oldgood,q));now=cyc(new.any(axis=0));assert prior is None or rep==q*prior
            if rep is not None and now is not None:assert now>=rep
            rows.append(dict(case=case,family=f'E{e:02}',donors=len(D),source=q,old_period=M,new_period=M*q,old_positive=int(oldgood.sum()),new_positive=int(new.any(axis=0).sum()),newly_extinct_copies=int(extinct.sum()),diverse_parents=int((oldgood&(n.max(axis=0)<oldcount)).sum()),min_count=int(counts.min()),old_cyclic_energy=prior,replicated_energy=rep,final_cyclic_energy=now,coalescence_gain=None if rep is None or now is None else now-rep))
            checks+=M;S=new;M*=q
        # Compulsory failure of a fixed packet at a sufficiently long period.
        # For each next source choose the copy that hits the most remaining
        # donors; all previous strike phases retained by M step.
        left=set(aa);s=0;M=1;st=0
        for q in (5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199):
            if not left:break
            # use Python arbitrary integers; no huge phase array allocated
            hits=[{a for a in left if (E0+12*(s+j*M)-a)%q==0} for j in range(q)]
            j=max(range(q),key=lambda j:len(hits[j]));hit=hits[j];assert len(hit)>=(len(left)+q-1)//q
            s+=j*M;M*=q;left-=hit;st+=1
            kill.append(dict(case=case,family=f'E{e:02}',source=q,stage=st,copy=j,phase=s,period=M,removed=len(hit),remaining=len(left),new_strikes=';'.join(map(str,sorted(hit))),inside_original_J60=int(s<60)))
        # This is an arithmetic phase construction; if not finished, state it.
        assert not left or case=='v34_prospective'
        if not left:
            # Lift the final phase to a physical point with all onset guards.
            # For actual previous packets E0 already big enough. No claim of
            # legality beyond original clip/reset, which may be violated.
            used=[r for r in kill if r['case']==case and r['family']==f'E{e:02}']
            for r in used:
                q=r['source'];assert all((E0+12*s-int(a))%q==0 and E0+12*s-int(a)>=q*q for a in r['new_strikes'].split(';') if a)
    write('phase_tower.csv',rows);write('compulsory_phase.csv',kill)
    # Factorial lock: E=N!+e, d=a-e positive and d<=N, so d|E-a,
    # with cofactor>1. Tiny witnesses are excluded by strict clip Δ>e+1.
    # Exact on manageable N, symbolic factorization for arbitrary N.
    locks=[]
    for N in (12,24,60,120):
        A=math.factorial(N)
        for e in (2,4,6,8,10,12):
            for a in range(e+2,N+e+1):
                d=a-e
                assert A%d==0 and (A-d)//d==A//d-1 and A//d-1>1
                locks.append(dict(N=N,offset=e,a=a,divisor=d))
    write('factorial_lock.csv',locks)
    print(json.dumps(dict(banks=len(banks),parent_copy_checks=checks,phase_stages=len(rows),construction_stages=len(kill),factorial_lock_checks=len(locks))))
if __name__=='__main__':main()
