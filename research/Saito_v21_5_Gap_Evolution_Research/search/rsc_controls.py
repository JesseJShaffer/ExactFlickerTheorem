"""Reconstruct integer occupancies from script 11's six-place printed comparisons."""
from fractions import Fraction as F
from collections import Counter
from decimal import Decimal, localcontext
from zipfile import ZipFile
from pathlib import Path
import argparse, csv, io, json

def fstr(x):
    return f'{x.numerator}/{x.denominator}'

def calc(path):
    with ZipFile(path) as z:
        rows=csv.DictReader(io.StringIO(z.read('rsc_two_pattern_lab/rsc_two_pattern_full_audit.csv').decode()))
        vals={'native_all_slot':[],'rough_composites_per_control_slot':[],'rough_composites_per_control_composite':[]}
        details=[]
        for row in rows:
            g,H,K,P=[int(row[k]) for k in ('g','H','K','ctrl_primes_found')]
            assert int(row['p1_str'])>H and H==g//2-1
            observed=F(row['d_K_all']); twice=2*H
            scaled=2*K-twice*observed
            # At this precision and these widths only one integer count can round to the archived decimal.
            T=round(scaled); assert twice<F(10**6) and abs(scaled-T)<=F(twice,2*10**6)
            assert 0<=P<=T<=twice and P<twice
            all_slot=F(K,H)-F(T,twice)
            comp_slot=F(K,H)-F(T-P,twice)
            comp_comp=F(K,H)-F(T-P,twice-P)
            assert comp_slot-all_slot==F(P,twice)
            for key,v in zip(vals,[all_slot,comp_slot,comp_comp]):vals[key].append(v)
            details.append([g,H,K,P,T,T-P])
    summary={}
    with localcontext() as ctx:
        ctx.prec=48
        for typ,terms in vals.items():
            N=len(terms);tot=sum(terms);mean=tot/N
            signs=Counter('positive' if x>0 else 'negative' if x<0 else 'zero' for x in terms)
            var=sum((x-mean)**2 for x in terms)/(N-1)
            dec=lambda q: Decimal(q.numerator)/Decimal(q.denominator)
            t=dec(mean)/(dec(var)/N).sqrt()
            summary[typ]=dict(rows=N,signs=dict(signs),mean_display=f'{dec(mean):.9f}',descriptive_paired_t=f'{t:.6f}')
    return dict(summary=summary,columns=['width','odd_gap_slots','gap_rough_composites','control_primes','control_rough_all','control_rough_composites'],rows=details)
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('suite',type=Path);ap.add_argument('output',type=Path);a=ap.parse_args()
    a.output.write_text(json.dumps(calc(a.suite),sort_keys=True,indent=2)+'\n')
