#!/usr/bin/env python3
"""Retain every old packet address; admit only newly exposed physical donors.
Independent final audit after selection. Never read current upper PA in selection.
"""
from packet import *

def main():
    P=seed(40319);bits=native_bits(611753,P);tab=CofactorPrefix(bits,12)
    saved=defaultdict(list)
    for r in csv.DictReader((ROOT/'packet_donors.csv').open()):saved[r['case'],int(r['family'][1:])].append(int(r['a']))
    cases=[('fact12_next_newband',math.factorial(12)+720,720,math.factorial(11)//4,10000,20000,'fact12')]
    for r in csv.DictReader((ROOT/'input_binding.csv').open()):
        E=int(r['E']);cases.append((f'binding_{E}_newband',E-60,120,5040,600,4920,f'binding_{E}'))
    cases.append(('binding_25281600_newband',25281540,120,5040,600,4920,'binding_25281600'))
    rows=[];receipts=[]
    for name,H,delta,W,newlo,upper,prior in cases:
        L=delta;U=min(W-delta,upper);J=delta//12
        for h0 in range(6):
            E0=H+2+2*h0;e=E0%12;E1=E0+12*(J-1);old=saved[prior,e];A=np.arange(L|1,U,2,dtype=np.int64)
            D=A[bits[A]&np.isin(A%12,[u for u,v in lanes(e)])&((A>=newlo)|np.isin(A,old))];assert set(old)<=set(map(int,D));z=cbrt(E1-int(D.min()));clear,K,N,b=clear_matrix(E0,J,D,P,z);nodes,_=hull_groups(E0,J,D,P,z,tab,120,L,U)
            oldsel=np.isin(D,old);oldfloor=packet_floor(oldsel,clear,nodes);sel,floor=select(D,clear,nodes,old);assert np.all(sel[oldsel]);assert np.all(D[sel&~oldsel]>=newlo);assert np.all(floor>=oldfloor)
            lo=int(b.min());hi=int(b.max())+1;live,_,_=upper_audit(lo,hi);truth=live[b-lo];assert np.all(oldfloor<=truth[oldsel].sum(axis=0)) and np.all(floor<=truth[sel].sum(axis=0))
            rows.append(dict(case=name,H=H,Delta=delta,W=W,family=f'E{e:02}',J=J,old_donors=len(old),old_certified=int((oldfloor>0).sum()),old_actual=int((truth[oldsel].sum(axis=0)>0).sum()),new_donors=int((sel&~oldsel).sum()),certified=int((floor>0).sum()),actual=int((truth[sel].sum(axis=0)>0).sum()),min_floor=int(floor.min()),excess_before=excess(oldfloor>0),excess_after=excess(floor>0)))
            for a in D[sel]:receipts.append(dict(case=name,family=f'E{e:02}',a=int(a),old=int(a in old)))
    write('novelty.csv',rows);write('novelty_donors.csv',receipts)
    for base in ('fact12','binding'):
        rr=[r for r in rows if r['case'].startswith(base)];print(base,{k:sum(r[k] for r in rr) for k in ('J','old_donors','old_certified','old_actual','new_donors','certified','actual','excess_before','excess_after')},'safe_frames',sum(all(r['certified']==r['J'] for r in rr if r['case']==c) for c in set(r['case'] for r in rr)))
if __name__=='__main__':main()
