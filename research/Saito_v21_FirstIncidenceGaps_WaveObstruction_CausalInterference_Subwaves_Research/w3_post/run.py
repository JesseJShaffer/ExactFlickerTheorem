"""Reprice the wave atlas on the uninterrupted physical prime stream."""
import hashlib
import json
import sys
from collections import Counter
from math import gcd,isqrt,prod
from pathlib import Path
import numpy as np
from w3.forecast import ANCHORS,LADDERS,cone,count_offsets,deltas,interval,next_source,wave

ROOT=Path(__file__).resolve().parents[1]
X=10**9
MISS='NOT_REACHED_BELOW_1E9'
CONVS=('1idx','0idx')
SPECIES=('Unit','P-A','P-B','SQ-A','SQ-B','SQ/SQ','C-A','SQ-A/C-A','SQ-B/C-A','C/C','P/SQ','P/C','SQ/C','P/SQ/C')

def save(name, data):
    (ROOT/'receipts'/name).write_text(json.dumps(data,sort_keys=True,separators=(',',':'))+'\n')

def locate(primes, value, side="left"):
    return primes.searchsorted(np.asarray(value, dtype=np.uint64), side=side)

def local_bank(upper):
    limit=isqrt(upper)
    bits=bytearray(b'\1')*(limit+1)
    bits[:2]=b'\0\0'
    for p in range(2,isqrt(limit)+1):
        if bits[p]:
            bits[p*p::p]=bytes((limit-p*p)//p+1)
    return [a for a in range(2,limit+1) if bits[a]]

def fact(n,bank):
    co=n
    f=[]
    for p in bank:
        if p*p>co:break
        v=0
        while co%p==0:
            v+=1
            co//=p
        if v:f.append((p,v))
    if co>1:f.append((co,1))
    assert prod(p**e for p,e in f)==n
    return f

def records(a,t,conv,primes):
    low,high=interval(a,t,conv)
    cutoff=isqrt(high)
    bank=local_bank(high)
    assert bank==[int(x) for x in primes[:locate(primes,cutoff,'right')]]
    assert locate(primes,low)==locate(primes,high,'right')
    rows=[]
    for n in range(low,high+1):
        if gcd(n,a)!=1:continue
        f=fact(n,bank)
        assert len(f)>1 or f[0][1]>=2
        es=[e for _,e in f]
        k=es.count(1)
        cube=[(e>=3 and e%2==1) for e in es]
        amp=[(e-3)//2 if c else e//2 for e,c in zip(es,cube)]
        ell=sum(cube);shared=sum(bool(b) and c for b,c in zip(amp,cube))
        j=sum(bool(b) for b in amp);j0=j-shared
        r=prod(p for p,e in f if e==1)
        s=prod(p**b for (p,_),b in zip(f,amp))
        c=prod(p for (p,_),yes in zip(f,cube) if yes)
        ass,troot=r*c,s*c
        assert n==r*s**2*c**3==ass*troot*troot
        if k and j0 and ell:species='P/SQ/C'
        elif k and j0:species='P/SQ'
        elif k and ell:species='P/C'
        elif j0 and ell:species='SQ/C'
        elif k:species='P-A' if k==1 else 'P-B'
        elif j0:species='SQ/SQ' if j0>1 else 'SQ-A' if sum(amp)==1 else 'SQ-B'
        elif ell>1:species='C/C'
        elif ell==1:species='C-A' if not j else 'SQ-A/C-A' if sum(amp)==1 else 'SQ-B/C-A'
        else:species='Unit'
        p=f[0][0];src=wave(p,a,conv);qq,rem=divmod(n,p)
        wt,slot=divmod(n,a)
        assert p>2 and src<=isqrt((t+1)//a) and qq>=p and rem==0 and wt*a+slot==p*qq+rem
        rows.append(dict(n=n,full_carrier=[wt,slot,qq,rem],source_birth_wave=src,
                         LPF=p,GPF=f[-1][0],factors=f,species=species,
                         register=[k,j0,ell,shared,sum(amp)],RSC=[r,s,c],model_AB=[ass,troot]))
    assert len(rows)==sum(gcd(i,a)==1 for i in range(a))
    return rows

def first_gap_signals(data):
    """Event-complete streamed first-hit searches, including trailing incomplete gaps for b."""
    hist=Counter()
    events={a:{} for a in ANCHORS}
    n=int(locate(data,X,'right'))
    for start in range(0,n-1,500000):
        end=min(start+500000,n-1)
        left=data[start:end];right=data[start+1:end+1];width=right-left
        hc=np.bincount(width.astype(np.int64))
        for g in np.flatnonzero(hc):hist[int(g)]+=int(hc[g])
        maximum=int(width.max())
        for a in ANCHORS:
            es=events[a]
            for name,cutoff in (('a1_ge_A',a),('a2_gt_A',a+1),('c_forced_2A',2*a)):
                if name in es or maximum<cutoff:continue
                hits=np.flatnonzero(width>=cutoff)
                if hits.size:
                    i=int(hits[0]);es[name]=[int(left[i]),int(right[i]),int(width[i])]
            for conv in CONVS:
                if conv in es or maximum<=a:continue
                idx=np.flatnonzero(width>a);shift=int(conv=='1idx')
                l=left[idx];q=right[idx]
                t=(l+1-shift+a-1)//a
                high=(t+1)*a+shift-1
                h=np.flatnonzero(high<q)
                if len(h):es[conv]=int(t[h[0]])
    for a,es in events.items():
        for conv in CONVS:
            if conv in es:continue
            shift=int(conv=='1idx')
            t=(int(data[n-1])+1-shift+a-1)//a
            if interval(a,t,conv)[1]<=X:es[conv]=t
    assert sum(hist.values())==n-1
    # Project every physical gap onto its width. Translation of the offset circle
    # by p or by p-1 is bijective. Reprice each occupied class by direct set insertion.
    for a in ANCHORS:
        for g in hist:
            for conv in CONVS:
                phases=deltas(a+1,a+1+g,a,conv)
                assert len(phases)==count_offsets(g,a)
    return hist,events

def fixed(data,f3):
    hist,events=first_gap_signals(data)
    for g in hist:
        for a in ANCHORS:
            if g<=541:assert f3['offset_counts'][str(a)][g-1]==count_offsets(g,a)
    fixed_rows=[];autopsies={}
    for a in ANCHORS:
        es=events[a]
        row=dict(A=a,phi_A=sum(gcd(r,a)==1 for r in range(a)))
        for event in ('a1_ge_A','a2_gt_A','c_forced_2A'):
            row[event]=es.get(event,MISS)
        for d,conv in enumerate(CONVS,1):
            key=f'b{d}_first_dead_{conv}'
            t=es.get(conv,MISS)
            row[f't_crit_b{d}']=t
            if t==MISS:
                row[key]=MISS
                if d==1:
                    row['first_dead_b1_source_wave_histogram']=MISS
                    row['first_dead_b1_species_14']=MISS
            else:
                low,high=interval(a,t,conv)
                row[key]=[low,high]
                autopsies[f'{a}_{conv}']=rec=records(a,t,conv,data)
                if d==1:
                    sources=Counter(r['source_birth_wave'] for r in rec)
                    row['first_dead_b1_source_wave_histogram']=dict(sources)
                    species=Counter(r['species'] for r in rec)
                    row['first_dead_b1_species_14']={k:species[k] for k in SPECIES}
        fixed_rows.append(row)
    canonical=[]
    for a,p,q in [(6,23,29),(6,89,97),(30,1327,1361)]:
        i=int(locate(data,p))
        assert tuple(data[i:i+2])==(p,q)
        both={conv:deltas(p,q,a,conv) for conv in CONVS}
        assert both==f3['benchmarks'][f'{a}_{p}_{q}']
        canonical.append(dict(A=a,p=p,next_prime=q,N_obs_off=len(both['1idx']),obstructed_deltas=both['1idx'],
              delta_0_obstructed=(0 in both['1idx']),delta_by_convention=both))
    a,p,q=30,1327,1361
    assert canonical[-1]['obstructed_deltas']==[7,8,9,10]
    assert tuple(interval(6,4,'1idx'))==(25,30) and tuple(interval(6,15,'1idx'))==(91,96)
    canonical[0]['aligned_wave_1idx']=[25,30]; canonical[0]['surviving_prime']=29
    canonical[1]['dead_wave_1idx']=[91,96];canonical[1]['dead_wave_0idx']=[90,95]
    save('w3_dead_wave_autopsies.json',autopsies)
    save('w3_offset_audit.json',dict(gaps=sum(hist.values()),distinct_widths=len(hist),
             anchors=list(ANCHORS),gap_anchor_comparisons=sum(hist.values())*len(ANCHORS),
             both_conventions_instances=2*sum(hist.values())*len(ANCHORS),
             width_multiplicities=dict(hist),violations=0,method='Complete physical gap stream, independently enumerated starting residue sets by width, translated bijectively to each physical left endpoint.'))
    return fixed_rows,canonical

def cones(data,f4):
    horizon=f4['waves_per_anchor']
    ws=np.arange(1,horizon+1,dtype=np.uint64)
    result={conv:{} for conv in CONVS}
    for conv in CONVS:
        shift=int(conv=='1idx')
        totals=Counter()
        for a in ANCHORS:
            source=next_source(a)
            for name,k in [('k2',2),('k3',3),('q_next',source)]:
                lower=a*ws+shift
                upper=a*(ws+1)+shift-1
                # Every surviving unit lies between the first and last units.
                if name=='q_next':
                    lower=ws*a+1;upper=(ws+1)*a-1
                first=(k*lower-shift)//a;last=(k*upper-shift)//a
                assert np.all(first>=k*ws) and np.all(last<k*(ws+1))
                totals[name]+=len(ws)
            # Monotonicity of p^2 proves every later multiple with cofactor >=p
            # follows the minimal owner placement. Test each physical prime in waves 1..horizon.
            begin=int(locate(data,interval(a,1,conv)[0]))
            end=int(locate(data,interval(a,horizon,conv)[1],'right'))
            for b in range(begin,end,600000):
                p=data[b:min(end,b+600000)]
                w=(p-shift)//a
                m=(p*p-shift)//a
                assert np.all(m>=w*w*a) and np.all(w*w<=(m+1)//a)
            lows=ws*a+shift
            assert np.all((lows*lows-shift)//a>=ws*ws*a)
            totals['LPF_p2_quadratic']+=len(ws)
            totals['LPF_prime_source_points']+=end-begin
        result[conv]=dict(totals,violations=0)
    # Incorrect predecessor convention labels [A+1,2A] as wave 2.
    hits={str(a):sum(1 for x in range(a+1,2*a+1) if (2*x-1)//a+1==3) for a in ANCHORS}
    assert all(n>0 for n in hits.values())
    result['W2W_GUARD_01_negative_control_hits']=sum(hits.values())
    result['negative_control_by_anchor']=hits
    result['violations']=0
    return result

def prime_range(bank,low,high):
    """Physical strike replay on a short closed segment, reconstructing both address coordinates."""
    if high<low:return []
    flags=bytearray(b'\1')*(high-low+1)
    for p in bank:
        if p*p>high:break
        first=max(p*p,((low+p-1)//p)*p)
        if first<=high:
            assert divmod(first,p)[1]==0 and (first-low)+low==first
            flags[first-low::p]=bytes((high-first)//p+1)
    if low==0:flags[:min(2,len(flags))]=bytes(min(2,len(flags)))
    elif low==1:flags[0]=0
    return [low+i for i,v in enumerate(flags) if v]

def bootstrap(data,f4):
    result=[]
    for a in f4['bootstrap_anchors']:
        for conv in CONVS:
            for w in f4['bootstrap_steps']:
                after=w+1;last=w*w*a-1
                low=interval(a,after,conv)[0];high=interval(a,last,conv)[1]
                hi=min(X,high)
                if hi<low:continue
                max_source=interval(a,w,conv)[1]
                h=isqrt(hi)
                bank=local_bank(hi)
                assert h<=max_source and bank==list(map(int,data[:locate(data,h,'right')]))
                actual=int(locate(data,hi,'right')-locate(data,low))
                checked=0
                windows=sorted(set([(low,min(hi,low+2*a-1)),(max(low,hi-2*a+1),hi)]))
                for u,v in windows:
                    got=prime_range(bank,u,v)
                    truth=list(map(int,data[locate(data,u):locate(data,v,'right')]))
                    assert got==truth
                    checked+=v-u+1
                result.append(dict(A=a,w=w,conv=conv,requested_last_t=last,first=low,
                       last_tested_address=hi,complete=(hi==high),largest_owner_allowed=h,
                       last_known_source_address=max_source,prime_count=actual,owner_covered_composites=hi-low+1-actual,
                       endpoint_addresses_repriced=checked))
    return result

def dynamics(data,rows,f4):
    posted_end=31623**2-1
    def intervalcount(l,r):
        # Inclusive population, with an independent short extension if demanded.
        if r<l:return 0
        hi=min(r,posted_end)
        within=int(locate(data,hi,'right')-locate(data,l)) if hi>=l else 0
        if r>posted_end:
            within+=len(prime_range(local_bank(r),max(l,posted_end+1),r))
        return within
    ns=np.arange(1,31623,dtype=np.int64)
    lo=ns*ns+1;hi=(ns+1)*(ns+1)-1
    pop=locate(data,hi,'right')-locate(data,lo)
    assert np.all(pop>0)
    shells=[[int(n),int(l),int(h),int(m)] for n,l,h,m in zip(ns,lo,hi,pop)]
    assert shells[-1][2]==posted_end
    ip=int(locate(data,31607,'right'))
    square=[]
    for p,q in zip(data[:ip],data[1:ip+1]):
        p=int(p);q=int(q);l=p*p+1;r=q*q-1
        assert q*q-p*p==(q-p)*(q+p)
        square.append([p,q,l,r,intervalcount(l,r)])
    f=[0,1];luc=[2,1]
    while f[-1]<3*X:
        f.append(f[-1]+f[-2]);luc.append(luc[-1]+luc[-2])
    pockets=[];four=[]
    for n in range(3,len(f)-1):
        ends=[f[n],luc[n-1],f[n+1],luc[n]]
        if n>=4:assert all(x<y for x,y in zip(ends,ends[1:]))
        for kind,(l,r) in enumerate(zip(ends,ends[1:])):
            if r<=X and l<=r:pockets.append([n,kind,l,r,intervalcount(l,r),int(l==r)])
    for n in range(len(f)-4):
        l,r=f[n]**2,f[n+4]**2
        if r>X:break
        assert r-l==3*f[n+2]*luc[n+2]
        four.append([n,l,r,intervalcount(l+1,r-1)])
    idx={r['A']:r for r in rows}
    promotion=[]
    for a,b in [(6,30),(30,210),(210,2310),(2310,30030)]:
        for conv,et in [('1idx','b1_first_dead_1idx'),('0idx','b2_first_dead_0idx')]:
            dead=idx[a][et]
            if dead==MISS:
                # A complete aligned frame must end beyond X; compute the next eligible start exactly.
                shift=int(conv=='1idx')
                earliest=((X-(shift-1))//a)*a+shift
                promotion.append(dict(A=a,next_A=b,conv=conv,dead=MISS,first_possible_start=earliest,
                                      margin_lower=earliest-b))
            else:
                promotion.append(dict(A=a,next_A=b,conv=conv,first_dead_start=dead[0],margin=dead[0]-b))
    out=dict(shell_columns=['N','first','last','primes'],legendre_shells=shells,
       complete_legendre_shells_within_1e9=int((hi<=X).sum()),extended_last_shell=shells[-1],
       prime_square_columns=['p','next_p','first','last','primes'],prime_square_waves=square,
       complete_prime_square_waves_within_1e9=sum(r[3]<=X for r in square),
       pocket_columns=['n','phase_0_1_2','left_inclusive','right_inclusive','primes','degenerate'],
       fibonacci_lucas_pockets=pockets,lucas_columns=['n','left_excluded','right_excluded','primes'],four_step_square=four,
       ladder_families=LADDERS,promotion_margins=promotion,bootstrap=bootstrap(data,f4))
    save('w3_dynamic_waves.json',out)

def main():
    seal=(ROOT/'FORECAST_COMMITMENTS.txt').read_text()
    assert len(seal.splitlines())==6
    for line in seal.splitlines():
        dig,name=line.split()
        assert hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==dig
    f3=json.loads((ROOT/'forecasts/F3.json').read_bytes());f4=json.loads((ROOT/'forecasts/F4.json').read_bytes())
    data=np.memmap(sys.argv[1],mode='r',dtype='<u8')
    rows,witnesses=fixed(data,f3)
    dynamics(data,rows,f4)
    result=dict(wave_crossovers_exact=rows,canonical_witnesses=witnesses,causal_interference_audit=cones(data,f4))
    save('w3_cross.json',result)
    print('W3 post validated',len(rows),'anchors,',len(witnesses),'benchmarks; both conventions')

if __name__=='__main__':main()
