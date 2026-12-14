"""Second integer receiver, long-gap search, contiguous interval boundaries and controls."""
import json
import subprocess
import sys
from pathlib import Path
import numpy as np
from archive import digest
from seal import ROOT,check

def run(mmap,events_path):
    seal=check()
    path=Path(mmap).resolve()
    work=path.parent
    doc=json.loads((ROOT/'receipts/census.json').read_bytes())
    events=json.loads(Path(events_path).read_bytes())['events']
    X=doc['X']
    terms={(p,int(g)) for g,p in doc['first'].items()}|{(e['left_prime'],e['prime_gap_step']) for e in events}
    targets={}
    for p,g in sorted(terms):
        if 2*p<X:continue
        lo,hi=targets.get(g,(p,2*p))
        targets[g]=[min(lo,(p+1)//2),max(hi,2*p)]
    config=work/'high_targets.tsv'
    config.write_text(''.join(f'{g} {lo} {hi}\n' for g,(lo,hi) in sorted(targets.items())))
    upper=max(hi for lo,hi in targets.values())+4096
    exe=work/'high';src=ROOT/'census/high.cpp'
    subprocess.run(['g++','-std=c++20','-O3','-fopenmp','-march=native',str(src),'-o',str(exe)],check=True)
    def get(lo,hi):
        data=subprocess.check_output([str(exe),str(lo),str(hi),str(config)],text=True)
        return [line.split() for line in data.splitlines()]
    # Reconcile the high receiver with every qualifying low side gap on a
    # shared small interval above 1e9 supplied by the separate nibble receiver.
    addresses=np.memmap(path,dtype='<u8',mode='r')
    v=addresses[np.searchsorted(addresses,X):]
    checkrows=get(X,doc['extension'])
    assert checkrows[0][0]=='B' and int(checkrows[0][2])==int(v[0]) and int(checkrows[0][3])==int(v[-1])
    # Independently exercise internal 64-wave and segment boundaries with much
    # greater statistical power on a 70M interval below X.
    from census.high_parity import compare
    parity=compare(exe,work,addresses)
    records=[];maxgap=0;prev=0
    for i in range(0,doc['prime_count'],1000000):
        a=addresses[max(0,i-1):min(doc['prime_count'],i+1000000)]
        gs=np.diff(a)
        mask=gs>=np.maximum.accumulate(np.maximum(gs,maxgap))
        for j in np.flatnonzero(mask):
            g,p=int(gs[j]),int(a[j]);records.append([p,g,'new' if g>maxgap else 'repeat']);maxgap=g
    prev=int(addresses[doc['prime_count']-1])
    contacts=set()
    def handle(p,g,control=True):
        nonlocal maxgap
        if g>=maxgap:
            records.append([p,g,'new' if g>maxgap else 'repeat']);maxgap=g
        if control and g in targets and targets[g][0]<=p<=targets[g][1]:contacts.add((g,p))
    blocks=0
    # A modest outer batch also limits peak memory independent of the domain.
    for lo in range(X,upper+1,100000000000):
        hi=min(upper,lo+100000000000-1)
        rows=get(lo,hi)
        for tag,x,y,*rest in rows:
            if tag=='B':
                first,last=int(y),int(rest[0]);blocks+=1
                if first:
                    handle(prev,first-prev);prev=last
            elif tag=='R':handle(int(y),int(x),False)
            elif tag=='C':contacts.add((int(x),int(y)))
            else:raise ValueError(tag)
        print('Independent long-gap scan through',hi,flush=True)
    limit=max(e['left_prime'] for e in events)
    actual=[r for r in records if r[0]<=limit]
    expected=[[e['left_prime'],e['prime_gap_step'],e['type']] for e in events]
    missing=[r for r in expected if r not in actual]
    additional=[r for r in actual if r not in expected]
    assert not missing,missing
    (work/'high_controls.tsv').write_text(''.join(f'{g} {p}\n' for g,p in sorted(contacts)))
    result=dict(evidence_class='POST_OPENING_INDEPENDENT',seal=seal,span=[X,upper],lo=X,hi=upper,boundary_pair=[int(addresses[doc['prime_count']-1]),int(addresses[doc['prime_count']])],nblocks=blocks,
        targets=targets,contacts=len(contacts),global_record_verification_through_left=limit,
        exhaustive_strict_records=sum(r[-1]=='new' for r in actual),
        exhaustive_repeat_events=sum(r[-1]=='repeat' for r in actual),listed_missing=missing,
        additional_record_starts=sorted(r[0] for r in records if r not in expected),
        records_beyond_last_supplied=[r for r in records if r[0]>limit],
        other_record_ties=additional,first_and_repeats=actual,controls_sha256=digest(work/'high_controls.tsv'),
        independent_overlap=parity)
    (work/'high_coverage.json').write_text(json.dumps(result,sort_keys=True,separators=(',',':'))+'\n')
    (ROOT/'receipts/high_global_search.json').write_bytes((work/'high_coverage.json').read_bytes())
    return result
if __name__=='__main__':run(*sys.argv[1:])
