#!/usr/bin/env python3
"""Price every loss at the cubic head on the physical #171 carrier."""
import json
from collections import Counter
from itertools import combinations
from math import prod
from verify_joint_pair_wave import (pulse,prefix_waves,source_bank,proper_flicker_rows,
    grid,profile_from_flicker,profile,root_floor,exact_species,factorial_ruler,HERE,slide)
from verify_reciprocal_least_pair_balance import paired_faces
from verify_tiered_interval import clipped


def read(N,x,S,W,bank,m,examples):
    assert S and S[0]*S[0]*S[0]>N
    full=profile_from_flicker(x,S)
    k=sum(e for p,e in full)
    assert 2<=k<=5 and prod([S[0]]*6)>x
    sf=len(full)==k
    if m['rows']%97==0:
        assert profile(x,bank)==full
        m['reference']+=1
    m['rows']+=1
    pairs=[]
    gains=[]
    for a,b in combinations(S,2):
        d=a*b
        v=x//d
        if d<=N and all(d*p>v or not pulse(p,v) for p in S):
            pairs.append((a,b))
        if d*b>N*N:
            gains.append((a,b))
    loss=len(S)-1-len(pairs)-len(gains)
    assert loss>=0
    if not sf:
        m['repeated_rows']+=1
        m['repeated_loss']+=loss
        key='repeat_'+str(k)+'_'+str(loss)
        if loss and key not in examples:
            p=next(p for p,h in full if h>=2)
            examples[key]=dict(x=x,full=full,species=exact_species(full),p=p,
                grid=grid(x,W,p*p),short=pairs,upper=gains)
        return loss
    m['squarefree_depth_'+str(k)]+=1
    if k!=5:
        assert loss==0,(x,S,full,pairs,gains)
        if k==4:
            short=[(a,b) for a,b in combinations(S,2) if a*b<=N]
            assert len(short)==3 and len(S)==4
            opp={tuple(y for y in S if y!=a and y!=b) for a,b in short if (a,b) not in pairs}
            assert opp==set(gains)
            m['quartet_exchanges']+=len(opp)
        return 0
    assert len(S)==5 and not gains
    a,b,c,d,e=S
    assert e*d<=N and a*b*c>N
    predicted={(d,e),(c,e),(b,e) if b*e>c*d else (c,d)}
    if a*e>c*d:
        predicted.add((a,e))
    assert predicted==set(pairs)
    assert loss==int(a*e<c*d)
    faces=list(paired_faces(N,S))
    assert len(faces)==3 and all(pair[2:]==(2,1,2) for pair in faces)
    assert sum(pair[4] for pair in faces)==clipped(S,N)==6
    m['positive_faces']+=len(faces)
    m['quintet_loss']+=loss
    if loss:
        assert grid(x,W,a*e)==[x//W,x%W,b*c*d,0]
        assert grid(x,W,a*b*e)==[x//W,x%W,c*d,0]
    key='five_'+str(loss)+'_'+str(int(b*e<c*d))
    if key not in examples:
        assert profile(x,bank)==full
        examples[key]=dict(x=x,full=full,species=exact_species(full),short=pairs,faces=faces,
            outer=a*e,middle=c*d,grid=grid(x,W,a*e),lift=grid(x,W,a*b*e))
    return loss


def main():
    records=json.loads((HERE/'joint_pair_wave_receipt.json').read_text())
    assert records['all_checks_ok']
    targets={f['N']:f for f in records['frames']}
    bank=source_bank(max(targets))
    stages=prefix_waves()
    stats=Counter()
    frames=[]
    for N in [*range(2,512),*targets]:
        W=max(w for w in stages if w<=N)
        z=max(2,root_floor(N,3))
        L=N*N
        rows=proper_flicker_rows(N,bank)
        m=Counter()
        examples={}
        points=[1]*(2*N)
        for x,S in rows.items():
            points[x-L-1]=-read(N,x,S,W,bank,m,examples) if S[0]>z else 0
        primes=2*N-len(rows)
        assert sum(points)+m['quintet_loss']+m['repeated_loss']==primes
        stats.update(m)
        if N not in targets:
            stats['prefix_shells']+=1
            continue
        ref=targets[N]['results']['exact']
        assert sum(points)==ref['score'] and slide(points,W)==ref['W']
        frames.append(dict(N=N,z=z,W=W,primes=primes,summary=m,examples=examples,
            ruler=list(factorial_ruler(N)),score=sum(points)))
        print(N,m['squarefree_depth_5'],m['quintet_loss'],m['repeated_loss'],flush=True)
    (HERE/'cubic_edge_loss_receipt.json').write_text(json.dumps(dict(all_checks_ok=True,
        native_operator_receipts=stats,frames=frames),sort_keys=True,indent=2)+'\n')


if __name__=='__main__':
    main()
