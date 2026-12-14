#!/usr/bin/env python3
"""Exact adversarial controls for the selected-wave receiver."""
import json
from itertools import product
from pathlib import Path
from run import gap_envelope,gaps_energy,Bank,anchor,phase_table,midpoint_band,interval_count,forecast,verify


def envelope_exhaustion():
    cases=0;patterns=0;packed_checks=0;rescues=0
    for n in range(7):
        for ds in (list(range(1,n+2)),[1+(i*i+2*i)%5 for i in range(n+1)]):
            v=[0]
            for d in ds:v.append(v[-1]+d)
            D=v[-1];base=v[1:-1];l,u=1,D-1
            if D==1:D=2;u=1
            for split in range(1<<max(0,n-1)):
                if n:
                    cuts=[0]+[i+1 for i in range(n-1) if split>>i&1]+[n]
                    blocks=[(1 if a==0 else base[a],D-1 if b==n else base[b]-1) for a,b in zip(cuts,cuts[1:])]
                    sizes=[b-a for a,b in zip(cuts,cuts[1:])]
                else:blocks=[(1,D-1)];sizes=[0];cuts=[0,0]
                for caps in product(*(range(k+2) for k in sizes)):
                    G,E,deficit=gap_envelope(l,u,base,blocks,caps)
                    exactG=0;exactE=0
                    for mask in range(1<<n):
                        if any(((mask>>a)&((1<<(b-a))-1)).bit_count()>c for a,b,c in zip(cuts,cuts[1:],caps)):continue
                        path=[0]+[x for i,x in enumerate(base) if not mask>>i&1]+[D]
                        exactG=max(exactG,max(b-a for a,b in zip(path,path[1:])))
                        exactE=max(exactE,gaps_energy(path));patterns+=1
                    assert exactG==G
                    # Convex packed energy envelope.
                    cap=(D//G)*G*G+(D%G)**2
                    assert exactE<=cap<=E;packed_checks+=1
                    assert (G<D)==any(deficit)
                    if G<D and sum(caps)>=n:rescues+=1
                    cases+=1
    return dict(capacity_configurations=cases,admissible_deletion_patterns=patterns,exact_max_gap_checks=cases,packed_energy_checks=packed_checks,local_rescues_with_global_saturation=rescues)


def phase_exhaustion():
    # Deliberately allow arbitrary head-eligible factors, not just primes.
    # This proves the geometry checks are not contingent on a prime oracle.
    mids=0;near=0;phase_checks=0;old=0;new=0
    for N in range(15,129):
        L=N*N+1;U=N*N+2*N;M=6;R=[1,5];P=phase_table(M,R);keys=set()
        for q in range(2,N+1):
            if q%M not in R:continue
            for c in range(max(q+1,(L+q-1)//q),U//q+1):
                if c%M not in R:continue
                m=(q+c)//2;h=(c-q)//2
                assert m*m-h*h==q*c
                if 2*q<=N:
                    assert m not in keys;keys.add(m);mids+=1
                a,b=midpoint_band(m,L,U);hs,g=P[m%M]
                assert a<=h<=b and h%M in hs
                # direct bounded h enumeration used ONLY as control
                K=interval_count(hs,M,a,b)
                assert K==sum(y%M in hs for y in range(a,b+1))
                if 2*g*a+g*g>U-L:assert K<=1;new+=1
                if m*m>=2*N*N+2*N+1:assert K<=1;old+=1
                phase_checks+=1
        # Near-owner key uniqueness on two geometrically contained half-shells
        for l in (L,L+N):
            u=l+N-1
            for q in range(N//2+1,N+1):
                if q%M not in R:continue
                cs=[c for c in range(max(q+1,(l+q-1)//q),u//q+1) if c%M in R]
                assert len(cs)<=1;near+=len(cs)
    return dict(full_shell_midband_keys=mids,half_shell_near_keys=near,allowed_h_phase_counts=phase_checks,old_high_m_unique=old,new_phase_unique=new)


def failed_frames(main):
    # All main forecasts frozen before any inspection of missed frames.
    bank=Bank();out=[]
    for a in main['attempts']:
        if a['live']:continue
        N=a['N'];ps=bank.extend(N);A,R,H=anchor(ps,N);P=1;PR=[0]
        for q in H[:3]:
            PR=sorted(x+j*P for x in PR for j in range(q) if (x+j*P)%q);P*=q
        r,b,low=forecast(N,a['l'],A,R,H,ps,phase_table(P,PR));assert not r['live'];verify(N,r,ps,b,low)
        out.append(dict(N=N,l=r['l'],u=r['u'],forecast='unresolved',actual_prime_count=r['post_audit']['primes'],actual_first=r['post_audit']['first_prime'],A=A,low_survivors=r['low_survivors'],high_gated=r['high_gated'],actual_post_c3=r['post_audit']['actual_post_c3']))
    return out

if __name__=='__main__':
    main=json.loads(Path('RECEIPT.json').read_text())
    data=dict(envelope=envelope_exhaustion(),phase=phase_exhaustion(),missed_frame_controls=failed_frames(main))
    Path('CONTROLS.json').write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
    print(json.dumps(data,indent=2))
