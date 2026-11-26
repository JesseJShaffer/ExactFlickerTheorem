#!/usr/bin/env python3
"""v32: exact combined-shadow header gap and arrival deadlines.
Finite native arithmetic producer and independent audits; no uniform gap claim."""
import math,csv,json,time
from collections import Counter,defaultdict
from pathlib import Path
import numpy as np
from fractional import seed,pulse
ROOT=Path(__file__).parent
E0=25281602;COUNT=60000;E1=E0+2*(COUNT-1)
CASES=(('parent',120,600),('child',60,660),('promoted',120,4920))

def write(name,rows):
    if rows:
        with (ROOT/name).open('w',newline='') as f:
            w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
def kind(x,P):
    owner=np.zeros(len(x),np.int32);powered=np.zeros(len(x),bool)
    for p in P:
        if p*p>int(x.max()):break
        hit=(x>=p*p)&(pulse(x,p)==1);owner[(owner==0)&hit]=p
        powered |= pulse(x,p*p)==1
    assert not np.any(powered&(owner==0))
    return np.where(owner==0,0,np.where(powered,2,1)).astype(np.int8),owner

def independently(L,U,P):
    live=np.ones(U-L,bool);sq=np.zeros(U-L,bool)
    for p in P:
        if p*p>=U:break
        first=max(p*p,((L+p-1)//p)*p);live[first-L::p]=False
        first=((L+p*p-1)//(p*p))*p*p;sq[first-L::p*p]=True
    assert not np.any(live&sq)
    return np.where(live,0,np.where(sq,2,1)).astype(np.int8)

def mask(xs):return sum(1<<int(x) for x in xs)
def first_zero(x):
    y=~x;return (y&-y).bit_length()-1

def burau(v,t):
    # exact project local B_t: (a+b,-tb,tb+c); componentwise integer vectors
    a,b,c=v
    return (tuple(x+y for x,y in zip(a,b)),tuple(-t*y for y in b),tuple(t*y+z for y,z in zip(b,c)))

def audit():
    P=seed(5039);assert P[-1]==5039;rows=[];binding=[];gaps=[];sums=[];lazy_rows=[];checks=Counter();start=time.monotonic()
    for label,L,U in CASES:
        A=np.arange(L|1,U,2,dtype=np.int64);ka,_=kind(A,P);A=A[(ka==0)&np.isin(A%6,[1,5])];assert len(A) and A[-1]<E0//2
        assert np.array_equal(ka,independently(L,U,P)[np.arange(L|1,U,2)-L])
        banks={r:[int(a) for a in A if a%6==r] for r in (1,5)}
        D={r:[(a-aa[0])//6 for a in aa] for r,aa in banks.items()};dm={r:mask(dd) for r,dd in D.items()};span=max(max(v) for v in D.values())
        lo=E0-6*(span+1)-max(aa[0] for aa in banks.values());hi=E1+1;assert hi<=5040**2+1
        # The maximum upper endpoint actually queried is E1-min(a_r), below square horizon.
        hi=E1-int(A.min())+1;assert hi<=5040**2
        B=np.arange(lo,hi,dtype=np.int64);kb,owner=kind(B,P);assert np.array_equal(kb,independently(lo,hi,P));checks['upper_physical_addresses']+=len(B)
        for e in (0,2,4):
            base=E0+(e-E0)%6;n=(E1-base)//6+1;ts=np.arange(-span,n,dtype=np.int64);rr=[r for r in (1,5) if (e-r)%6 in (1,5)]
            words={r:kb[base+6*ts-banks[r][0]-lo] for r in rr}
            # Full actual witness count (audit only). Calendar uses header words, not these counts.
            actual=np.zeros(n,np.int32);Ey=base+6*np.arange(n)
            for r in rr:
                for a in banks[r]:actual+=(kb[Ey-a-lo]==0)
            event=[(int(t),[r for r in rr if words[r][k]==0]) for k,t in enumerate(ts) if any(words[r][k]==0 for r in rr)]
            assert event and event[0][0]<0
            pending=0;prev=event[0][0];hole_count=0;cover=np.zeros(n,bool);stats=defaultdict(Counter);vec=[]
            for j,(t,rs) in enumerate(event):
                pending >>= t-prev;prev=t
                for r in rs:pending|=dm[r]
                end=event[j+1][0] if j+1<len(event) else n
                g=end-t;deadline=first_zero(pending);assert deadline>=1 and g>=1
                length=max(0,min(end,n)-max(t,0));offset=max(0,-t)
                if length:
                    word=(pending>>offset)&((1<<length)-1)
                    for i in range(length):cover[max(t,0)+i]=bool((word>>i)&1)
                    h=length-word.bit_count();hole_count+=h
                    # split every interval by actual mod12 species, not merely parent
                    for i in range(length):
                        s0=max(t,0)+i;f=(base+6*s0)%12;stats[f].update(targets=1,zero=int(not ((word>>i)&1)))
                # only complete interior gaps in target domain, excluding terminal censoring
                if t>=0 and j+1<len(event):
                    shadow_counts=Counter()
                    for q in range(t+1,end):
                        ch=''.join('PKN'[int(words[r][q+span])] for r in rr);assert 'P' not in ch
                        shadow_counts[ch]+=1
                    assert sum(shadow_counts.values())==g-1
                    k=sum(v*key.count('K') for key,v in shadow_counts.items());nn=sum(v*key.count('N') for key,v in shadow_counts.items());assert k+nn==(g-1)*len(rr)
                    vec.append((g,k,nn))
                    f=(base+6*t)%12;z=stats[f];z.update(gaps=1,unsafe_gaps=int(g>deadline),tight_gaps=int(g==deadline),total_K=k,total_N=nn,max_gap=0)
                    z['max_gap']=max(z['max_gap'],g);z['max_deadline']=max(z['max_deadline'],deadline);z['min_slack']=min(z.get('min_slack',10**9),deadline-g)
                    rows.append(dict(case=label,parent=e,E=base+6*t,next_E=base+6*end,family=f'E{f:02}',next_family=f'E{(base+6*end)%12:02}',gap_steps=g,deadline_steps=deadline,slack=deadline-g,K_inc=k,N_inc=nn,shadow_word_counts=';'.join(f'{a}:{b}' for a,b in sorted(shadow_counts.items())),uncovered=g-(pending&((1<<g)-1)).bit_count()))
                    if g>deadline:
                        for h in range(g):
                            if not (pending>>h)&1:
                                E=base+6*(t+h);assert actual[t+h]==0
                                binding.append(dict(case=label,E=E,family=f'E{E%12:02}',last_header=base+6*t,next_header=base+6*end,gap_steps=g,deadline_steps=deadline,first_hole=base+6*(t+deadline),eligible_donors=sum(len(banks[r]) for r in rr),K=sum(kb[E-a-lo]==1 for r in rr for a in banks[r]),N=sum(kb[E-a-lo]==2 for r in rr for a in banks[r])))
                checks['event_intervals']+=1
            assert np.array_equal(cover,actual>0);assert hole_count==int(np.count_nonzero(actual==0));checks['target_deadline_checks']+=n
            # Componentwise B_t invariance for signed gap displacement and K/N totals.
            for i in range(len(vec)-2):
                v=vec[i:i+3];ref=tuple(map(sum,zip(*v)))
                for t in (1,2,-1):assert tuple(map(sum,zip(*burau(v,t))))==ref;checks['burau_vector_checks']+=1
            for f,z in sorted(stats.items()):sums.append(dict(case=label,family=f'E{f:02}',**z))
        # lazy exact positivity certification: use scheduled old PA endpoints first;
        # classify previously unknown physical upper addresses only on a due miss.
        # NO use of full kb in producer; trial floor pulses only. Audit uses kb afterwards.
        P0=tuple(P);cache={};allD=mask((int(a)-int(A.min()))//2 for a in A)
        # all lower odd PA donors allowed; target residue restricts automatically by b rail.
        donor_mask=allD;amin=int(A.min());scheduled=0;lazy=Counter();lazy_species=defaultdict(Counter)
        for t in range(COUNT):
            E=E0+2*t;f=E%12;stat=lazy_species[f]
            if scheduled&1:
                lazy['due_without_query']+=1;stat['due_without_query']+=1;positive=True
            else:
                positive=False;lazy['query_targets']+=1;stat['query_targets']+=1
                for a in A:
                    a=int(a);b=E-a
                    if b%6 not in (1,5):continue
                    if b not in cache:
                        fs=[];z=b
                        for p in P0:
                            if p*p>z:break
                            if pulse(z,p):
                                k=0
                                while pulse(z,p):z//=p;k+=1
                                fs.append((p,k))
                        if z>1:fs.append((z,1))
                        ch=0 if len(fs)==1 and fs[0][1]==1 else 2 if any(k>1 for p,k in fs) else 1
                        cache[b]=ch;lazy['new_queries']+=1;lazy['query_'+str(ch)]+=1;stat['new_queries']+=1;stat['query_'+str(ch)]+=1
                        assert ch==kb[b-lo] # audit ONLY
                    if cache[b]==0:
                        # schedule same physical upper prime across every legal donor,
                        # including other parent streams; clip past events by right shift.
                        shift=(amin-a)//2;assert shift<=0
                        scheduled |= donor_mask>>(-shift);positive=True;break
                if not positive:lazy['zero']+=1;stat['zero']+=1
            assert positive==bool(scheduled&1)
            assert positive==any(kb[E-int(a)-lo]==0 for a in A if (E-int(a))%6 in (1,5))
            stat['targets']+=1;scheduled>>=1
        print(label,dict(lazy),flush=True)
        for e,st in sorted(lazy_species.items()):lazy_rows.append(dict(case=label,family=f'E{e:02}',**{k:st[k] for k in ('targets','due_without_query','query_targets','new_queries','query_0','query_1','query_2','zero')}))
        gaps.append(dict(case=label,targets=COUNT,**lazy,distinct_full_upper_unit_addresses=int(np.count_nonzero(np.isin(B%6,[1,5])))))
        checks['lazy_target_checks']+=COUNT
    write('deadline_intervals.csv',rows);write('deadline_binding.csv',binding);write('deadline_species.csv',sums);write('lazy_summary.csv',gaps);write('lazy_species.csv',lazy_rows)
    (ROOT/'audit.json').write_text(json.dumps(dict(checks=checks,seconds=round(time.monotonic()-start,3)),indent=2)+'\n');print(checks)
if __name__=='__main__':audit()
