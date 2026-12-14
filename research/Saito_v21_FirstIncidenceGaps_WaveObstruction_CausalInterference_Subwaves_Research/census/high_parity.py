from pathlib import Path
import numpy as np
import subprocess

def compare(exe,work,addresses):
    lo,hi=900000000,999999999
    allw=work/'compare_widths.tsv'
    allw.write_text(''.join(f'{g} {lo} {hi}\n' for g in range(100,1001,2)))
    out=subprocess.check_output([str(exe),str(lo),str(hi),str(allw)],text=True)
    selected=addresses[np.searchsorted(addresses,lo):np.searchsorted(addresses,hi,side='right')]
    gs=np.diff(selected);truth=set((int(selected[i]),int(gs[i])) for i in np.flatnonzero(gs>=100))
    got=set();previous=0;boundaries=0
    for row in out.splitlines():
        tag,*vals=row.split();v=list(map(int,vals))
        if tag=='B':
            _,first,last=v
            if first:
                if previous and first-previous>=100:got.add((previous,first-previous))
                previous=last
                boundaries+=2
        if tag=='C':g,p=v;got.add((p,g))
    assert got==truth,(len(got),len(truth))
    return dict(span=[lo,hi],all_gap_widths_at_least=100,matching_gap_pairs=len(got),
                prime_addresses_in_overlap=len(selected),block_endpoints=boundaries,
                minimum_address=min(truth)[0],maximum_address=max(truth)[0])
