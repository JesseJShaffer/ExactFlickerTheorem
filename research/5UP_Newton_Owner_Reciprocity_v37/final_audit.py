#!/usr/bin/env python3
"""Post-decision check of exact-placement control and source owner identities."""
from hull_newton import *
def main():
    rows=load('source_audit.csv');P=seed(20000);bits=native_bits(20000,P);ids={};receipts={};checks=Counter()
    for r in rows:
        b=int(r['b']);fs=[tuple(map(int,w.split('^'))) for w in r['source'].split(';')];d=int(r['D']);t=int(r['T']);pd,gd,pt,gt=map(int,(r['LPF_D'],r['GPF_D'],r['LPF_T'],r['GPF_T']));ra,rb=map(int,(r['rho_A'],r['rho_B']));assert min(x for x in (pd,pt) if x)==int(r['LPF']);assert max(gd,gt)==int(r['GPF']);od=sum(e%2 for p,e in fs);ot=sum(e//2 for p,e in fs);assert (od+ot,od+int(t>1))==(ra,rb);assert sum(e for p,e in fs)==(2*ra-rb+1 if t>1 else ra);assert d>= (pd**(od-1)*gd if d>1 else 1);assert t>= (pt**(ot-1)*gt if t>1 else 1)
        for p in (5,7,11,int(r['LPF']),int(r['GPF'])):
            es=dict(fs);es[p]=es.get(p,0)+2;ra1,rb1=ranks(tuple(es.values()));assert (ra1,rb1)==(ra+1,rb+int(t==1));checks['pseudo_square_attachment']+=1
        ids[b]=len(fs)==1 and fs[0][1]==1;checks['dual_owner_rows']+=1
    for r in load('receipts.csv'):
        if int(r['k'])==3:receipts[int(r['block']),int(r['rail'])]=int(r['first_E'])
    for r in load('targets.csv'):
        E,U=int(r['E']),int(r['U']);D=np.flatnonzero(bits[720:U])+720;w=0
        for a in D:
            b=E-int(a);key=(b//1440,b%12)
            if key in receipts and receipts[key]<=E:w+=ids[b]
        assert w==int(r['k3_union'])==int(r['k4_union'])==int(r['k5_union']);checks['exact_placement_controls']+=1
    (ROOT/'final_audit.json').write_text(json.dumps(checks,indent=2));print(checks)
if __name__=='__main__':main()
