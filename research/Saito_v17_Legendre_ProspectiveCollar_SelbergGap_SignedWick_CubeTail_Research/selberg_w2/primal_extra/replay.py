"""Reconstruct every pinned aggregate primal/dual basis; proposals are outside replay."""
from collections import defaultdict
from tight import *
def main():
    order=defaultdict(list)
    for p in (HERE/'basis_seeds').glob('*.dat'):
        n,b,kind=p.stem.split('_')
        order[int(n),kind].append(int(b))
    out=[]
    for (n,kind),bs in sorted(order.items()):
        payload=assemble(n,kind)
        for b in sorted(bs):out.append(process(n,b,payload,kind))
    dump(ROOT/'receipts/selberg_sharp_bounds.json',dict(evidence_class='CERTIFIED_FINITE',cell_count=len(out),
        one_tick=sum(r['interval_width_ticks']=='1' for r in out),rows=out))
if __name__=='__main__':main()
