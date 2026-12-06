from math import lcm
import json
from packing import ROOT,WHEELS,SCALES,solve,write

def run():
    data=json.loads((ROOT/'receipts'/'packing.json').read_bytes())['rows']
    idx={(r['N'],r['W'],r['chiral'],r['native']):r for r in data}
    out=[]
    for n in SCALES:
        for w in WHEELS:
            for native in (False,True):
                odd=w if w%2==0 else 2*w
                agg=idx[n,w,0,native] if w%2==0 else solve(n,odd,0,native)
                unsplit=agg['first_possible_cover'][2]
                ch=[idx[n,w,q,native]['first_possible_cover'][2] for q in (1,3)]
                def key(p):return n+1 if p is None else p
                combined=max([unsplit,*ch],key=key)
                out.append(dict(N=n,W=w,odd_reference_modulus=odd,native=native,unsplit_odd_floor=unsplit,chiral_floors=ch,
                        combined_floor=combined,strict_improvement=key(combined)>key(unsplit)))
    write(ROOT/'receipts'/'chiral_comparison.json',dict(evidence_class='CERTIFIED_FINITE',rows=out,
        improved=sum(r['strict_improvement'] for r in out)))
if __name__=='__main__': run()
