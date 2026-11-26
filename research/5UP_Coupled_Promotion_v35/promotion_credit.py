#!/usr/bin/env python3
"""Exact positive-part promotion identity on immutable upper-cell receipts.
Evaluate old/new donor banks at SAME target with SAME receipt state. Only
use receipts acquired strictly earlier, or at/before current target in final
ledger. No current upper PA labels. Distinguish genuine mixed-only credit."""
from custody import *

def main():
    T=defaultdict(list);R=defaultdict(list);rows=[];sums=[];checks=0
    for r in csv.DictReader((ROOT/'upper_cell_receipts.csv').open()):
        if r['case']!='fact12_novel' and not r['case'].startswith('binding'):continue
        R[r['case']].append((int(r['first_E']),np.array([int(x) for x in r['clear_addresses'].split(';') if x],np.int64),int(r['late'])))
    for r in csv.DictReader((ROOT/'targets.csv').open()):
        if r['case'] not in R or int(r['frame'])==0:continue
        T[r['case'],int(r['frame'])].append(r)
    bits=native_bits(30000,seed(40319))
    for (case,f),rr in T.items():
        E=np.array([int(r['E']) for r in rr]);L,U,newlo=(int(rr[0][k]) for k in ('L','U','newlo'));out=[]
        for incl in (False,True):
            old=np.zeros(len(E),np.int64);nov=old.copy();joint=old.copy();gain=old.copy();mixed=old.copy()
            for t,S,c in R[case]:
                a=E[:,None]-S;v=(a>=L)&(a<U)&(a<=E[:,None]//2)&(a>=3);v&=bits[np.clip(a,0,len(bits)-1)]&np.isin(a%12,[1,5,7,11]);u=(v&(a<newlo)).sum(axis=1);w=(v&(a>=newlo)).sum(axis=1);o=np.maximum(0,u-c);n=np.maximum(0,w-c);j=np.maximum(0,u+w-c);g=np.maximum(0,w-np.maximum(0,c-u));assert np.array_equal(j-o,g);checks+=len(E)
                active=E>=t if incl else E>t;old+=o*active;nov+=n*active;joint+=j*active;gain+=g*active;mixed+=(j-o-n)*active
            assert np.array_equal(joint, np.array([int(r['floor' if incl else 'due_floor']) for r in rr]));assert np.all(joint==old+gain) and np.all(mixed>=0)
            for i,e in enumerate(E):out.append(dict(case=case,frame=f,E=int(e),state='final' if incl else 'due',old=int(old[i]),novel=int(nov[i]),combined=int(joint[i]),promotion_gain=int(gain[i]),mixed_credit=int(mixed[i]),mixed_only=int(old[i]==nov[i]==0 and joint[i]>0)))
            sums.append(dict(case=case,frame=f,state='final' if incl else 'due',targets=len(E),old_positive=int((old>0).sum()),novel_positive=int((nov>0).sum()),combined_positive=int((joint>0).sum()),repaired_by_growth=int(((old==0)&(joint>0)).sum()),mixed_only=int(((old==0)&(nov==0)&(joint>0)).sum()),positive_gain=int((gain>0).sum()),mixed_credit=int(mixed.sum())))
        rows+=out
    write('promotion_credit.csv',rows);write('promotion_credit_summary.csv',sums);(ROOT/'promotion_credit_audit.json').write_text(json.dumps({'identity_checks':checks,'target_state_checks':len(rows)},indent=2));print('checks',checks,len(rows))
if __name__=='__main__':main()
