#!/usr/bin/env python3
"""Prospective predecessor-only cross-pair renewal audit.
Current target PA classifications are used ONLY for independent verification
and to advance the history AFTER the certificate is computed.
"""
import csv,gzip,json,time
from collections import Counter,defaultdict,deque
from pathlib import Path
ROOT=Path(__file__).parent
HIST=(1,2,4,8,12,24)
RAILS=(1,5,7,11)
def write(name,rows):
    if not rows:return
    keys=list(dict.fromkeys(k for r in rows for k in r))
    with (ROOT/name).open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=keys);w.writeheader();w.writerows(rows)
def run():
    grid=defaultdict(dict)
    for r in csv.DictReader(gzip.open(ROOT/'rsc_grid.csv.gz','rt')):
        grid[r['clip']][int(r['x'])]=(r['kind'],r['support'])
    cases=defaultdict(list)
    for r in csv.DictReader((ROOT/'v29_targets.csv').open()):cases[r['case']].append(r)
    rows=[];examples=[];sums=defaultdict(Counter);cert_rows=[];start=time.monotonic()
    for name,rr in cases.items():
        print('case',name,flush=True)
        F,G=grid[name+':L'],grid[name+':U'];lo,hi=min(F),max(F);ulo,uhi=min(G),max(G)
        FP={x for x,(k,_) in F.items() if k=='P'};GP={x for x,(k,_) in G.items() if k=='P'}
        history={};first=min(int(r['E']) for r in rr)
        for r in sorted(rr,key=lambda r:int(r['E'])):
            E=int(r['E']);e=E%12;L=max(lo,E-uhi,3);U=min(hi,E-ulo,E//2)
            # For every h use only witnesses already present at E-6h.
            available=min(max(HIST),(E-first)//6);A=set();B=set();same=set();all_hits=set();metrics={};origin={};source_masks=defaultdict(set)
            # Accumulate both fixed-orientation endpoints from prior pairs. All
            # physical prime labels in A/B are already proven by their ancestor.
            for h in range(1,available+1):
                old=history.get(E-6*h,set());Ah={a for a,b in old};Bh={b for a,b in old}
                # Permit legal reverse orientation when physical arms overlap.
                Ah|={b for a,b in old if lo<=b<=hi};Bh|={a for a,b in old if ulo<=a<=uhi}
                A|=Ah;B|=Bh
                
                same|={a for a in Ah if L<=a<=U and E-a in Bh}
                if h not in HIST and h!=available:continue
                # Crossed witnesses, WITHOUT a prime test or current-pair lookup.
                P={a for a in A if L<=a<=U};Q={E-b for b in B if L<=E-b<=U};hits=P&Q
                assert same<=hits
                # Disjoint block cardinality certificate, no individual equality
                # test within each block. Use physical rail q index and complete
                # integer capacity, not cardinality of an unknown prime set.
                # For unit rails only; prime 3 separately from existing ancestors.
                hp={a for a in hits if a%12 not in RAILS or (E-a)%12 not in RAILS}
                margins={}
                for w in (2,4,8) if h==12 else ():
                    p=Counter(((a%12),(a//12)//w) for a in P if a%12 in RAILS and (E-a)%12 in RAILS)
                    q=Counter(((a%12),(a//12)//w) for a in Q if a%12 in RAILS and (E-a)%12 in RAILS)
                    bound=len(hp)
                    for (u,k),v in p.items():
                        cap=max(0,min((U-u)//12+1,(k+1)*w)-max(-((u-L)//12),k*w))
                        assert v<=cap and q[u,k]<=cap
                        bound+=max(0,v+q[u,k]-cap)
                    assert bound<=len(hits);margins[w]=bound
                metrics[h]=(len(hits),len(same),len(P),len(Q),margins)
                if hits and not origin:
                    a=min(hits);origin=dict(a=a,b=E-a,L_ancestor=min(k for k in range(1,h+1) if any(a in pair for pair in history[E-6*k])),U_ancestor=min(k for k in range(1,h+1) if any(E-a in pair for pair in history[E-6*k])))
                all_hits=hits
            # Validate only AFTER prospective computations and then append history.
            actual={(a,E-a) for a in FP if L<=a<=U and E-a in GP};assert len(actual)==int(r['W'])
            assert all((a,E-a) in actual for a in all_hits)
            for h in HIST:
                if available<h:continue
                n,s,lp,up,mm=metrics[h];assert n<=len(actual)
                row=dict(case=name,E=E,family=r['family'],history=h,W=len(actual),known_endpoint_cross=n,same_target_cross=s,distinct_history_required=n-s,known_lower=lp,known_reflected_upper=up,**{f'bound_w{w}':v for w,v in mm.items()});rows.append(row)
                z=sums[name,r['family'],h];z.update(targets=1,current_positive=int(bool(actual)),cross_positive=int(n>0),same_positive=int(s>0),cross_witnesses=n,actual_witnesses=len(actual),distinct_history_witnesses=n-s,**{f'bound_w{w}_positive':int(v>0) for w,v in mm.items()})
                if h==12 and actual and not n:examples.append(dict(case=name,E=E,family=r['family'],W=len(actual),history=h,actual_example=min(actual),known_lower=lp,known_reflected_upper=up))
                if h==12 and n and not s:cert_rows.append(dict(case=name,E=E,family=r['family'],**origin))
            history[E]=actual
    write('arrival_targets.csv',rows);write('arrival_species.csv',[dict(case=k[0],family=k[1],history=k[2],**v) for k,v in sorted(sums.items())]);write('unresolved_h12.csv',examples);write('cross_history_examples.csv',cert_rows)
    agg=defaultdict(Counter)
    for (name,f,h),v in sums.items():agg[h].update(v)
    print(json.dumps(dict(aggregate=agg,seconds=time.monotonic()-start),indent=2));(ROOT/'audit.json').write_text(json.dumps(dict(aggregate=agg,seconds=time.monotonic()-start),indent=2)+'\n')
if __name__=='__main__':run()
