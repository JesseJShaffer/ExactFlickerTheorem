#!/usr/bin/env python3
"""Exact +6 two-arm predecessor replay. No new prime decoder; use v27 grid.
Classify NEW target pairs into replay or birth. No implication of universal positivity.
"""
from fractional import *

def main():
    P=seed(5039);g=grid(5040,P,10092);audit_grid(g)
    pa=g['PA'];out=[];example=[];stats=defaultdict(Counter)
    def pairs(E):
        a=rows(E);b=E-a;return set(zip(map(int,a[pa[a]&pa[b]]),map(int,b[pa[a]&pa[b]])))
    for E in range(12,10081-6,2):
        prev=pairs(E);curr=pairs(E+6);l=set();r=set()
        for a,b in prev:
            if pa[a+6]:l.add(tuple(sorted((a+6,b))))
            if pa[b+6]:r.add(tuple(sorted((a,b+6))))
        replay=l|r;assert replay<=curr;birth=curr-replay
        # reverse classification on the actual new target. Header a=3 handled by guards.
        def can_back(x):return x>=9 and bool(pa[x-6])
        assert replay=={(a,b) for a,b in curr if can_back(a) or can_back(b)}
        assert birth=={(a,b) for a,b in curr if not can_back(a) and not can_back(b)}
        # directed endpoint donor set (distinct, diagonal counted once).
        endpoints={x for ab in prev for x in ab};free=sum(bool(pa[x+6]) for x in endpoints)
        assert bool(free)==bool(replay)
        # complete oriented coefficient identity: T(x)=PA(x)PA(x-6), N=PA-T.
        n00=n01=n10=n11=0
        for a,b in curr:
            k=int(can_back(a));j=int(can_back(b));m=1 if a==b else 2
            n00+=m*(not k and not j);n11+=m*(k and j)
            if k!=j:n01+=1;n10+=1
        diag=int((E+6)//2>=3 and (E+6)//2%2==1 and pa[(E+6)//2]);assert n00+n01+n10+n11==2*len(curr)-diag
        # unit rail cross-check: the step preserves the parent mod6 rail set.
        for a,b in replay:
            assert a+b==E+6
        rr=dict(E=E,next_E=E+6,family=f'E{E%12:02}',next_family=f'E{(E+6)%12:02}',previous_pairs=len(prev),distinct_previous_endpoints=len(endpoints),advanceable_endpoints=free,lower_advance=len(l),upper_advance=len(r),duplicate_replay=len(l&r),replay=len(replay),birth=len(birth),next_pairs=len(curr),ordered_birth=n00,ordered_one_back=n01+n10,ordered_two_back=n11)
        out.append(rr);s=stats[E%12];s['targets']+=1;s['replay_zero']+=int(not replay);s['next_zero']+=int(not curr);s['replay']+=len(replay);s['birth']+=len(birth);s['next_pairs']+=len(curr);s['minimum_replay']=min(s.get('minimum_replay',len(replay)),len(replay));s['min_advanceable_endpoints']=min(s.get('min_advanceable_endpoints',free),free)
        if not replay:example.append(dict(E=E,next_E=E+6,previous=';'.join(f'{a}+{b}' for a,b in sorted(prev)),births=';'.join(f'{a}+{b}' for a,b in sorted(birth))))
    # Targeted counterexample: two genuine rough prime-pair donors saturated at E AND E+6.
    Pg=promote(7,P);gg=grid(40320,Pg,40344);found=[]
    for E in range(1008,10081,2):
        z=cbrt(E+6)
        for u,v in ((1,7),(5,11)):
            if (u,(E-u)%12) not in lanes(E%12):continue
            i=np.arange(1,(E//2-v)//12+1);a=12*i+u;b=a+6;x=E-a
            good=gg['PA'][a]&gg['PA'][b]
            for y in (x-6,x,x+6):good&=(gg['lpf'][y]>z)&~gg['PA'][y]
            if good.any():
                j=int(np.flatnonzero(good)[0]);vals=[int(x[j]+d) for d in (-6,0,6)];fs=[gg['support'][y] for y in vals];assert all(len(f)==2 or f[0][1]==2 for f in fs)
                found.append(dict(E=E,E_next=E+6,family=f'E{E%12:02}',a=int(a[j]),a_next=int(b[j]),z=z,upper_values=';'.join(map(str,vals)),factorizations=';'.join('*'.join(f'{p}^{d}' for p,d in f) for f in fs)))
        if len(found)>=6:break
    write(ROOT/'replay.csv',out);write(ROOT/'replay_summary.csv',[dict(family=f'E{e:02}',**s) for e,s in sorted(stats.items())]);
    if example:write(ROOT/'replay_zeros.csv',example)
    if found:write(ROOT/'triple_failure_examples.csv',found)
    print('replay',len(out),'zeros',len(example),'examples',example[:3]);print(*[dict(family=f'E{e:02}',**s) for e,s in sorted(stats.items())],sep='\n');print('triple failures',found[:3])
if __name__=='__main__':main()
