#!/usr/bin/env python3
"""Independent ordered replay of frozen receipt counts on the native lower grid.
A receipt is available only at/after first_E. Distinguish full-cell custody,
strict previous A.7 upper overlap, and previously eligible physical addresses.
No upper primality data used; verifies all due floors and Burau split energy.
"""
from custody import *

def ints(row,fields):
    for k in fields:row[k]=int(row[k])
    return row

def main():
    R=defaultdict(list);T=defaultdict(list);out=[];summary=[];gaps=[];checks=Counter()
    for r in csv.DictReader((ROOT/'upper_cell_receipts.csv').open()):
        ints(r,['frame','first_E','block','rail','clear','late','prime_count']);r['S']=np.array([int(x) for x in r['clear_addresses'].split(';') if x],np.int64);R[r['case']].append(r)
    for r in csv.DictReader((ROOT/'targets.csv').open()):
        ints(r,['frame','H','Delta','W','L','U','newlo','E','due_floor','seam_floor','floor','new_cells','actual']);T[r['case']].append(r)
    bits=native_bits(30000,seed(40319))
    for case,rows in T.items():
        prev_eligible=None;prev=None
        for fi in sorted({r['frame'] for r in rows}):
            rr=[r for r in rows if r['frame']==fi];H,delta,W,L,U=(rr[0][k] for k in ('H','Delta','W','L','U'));E=np.array([r['E'] for r in rr],np.int64);J=len(E)
            due=np.zeros(J,np.int64);total=due.copy();seam=due.copy();strict=due.copy();eligible=due.copy();new_due=due.copy();ids=[[] for _ in E];strict_ids=[[] for _ in E];born=[[] for _ in E]
            for rec in R[case]:
                if rec['frame']>fi:continue
                S=rec['S'];C=rec['late'];a=E[:,None]-S[None,:];valid=(a>=L)&(a<U)&(a>=3)&(a<=E[:,None]//2);valid&=bits[np.clip(a,0,len(bits)-1)]&np.isin(a%12,[1,5,7,11]);v=np.maximum(0,valid.sum(axis=1)-C)
                active=E>=rec['first_E'];prior=E>rec['first_E'];total+=v*active;due+=v*prior
                if rec['frame']<fi:
                    seam+=v
                    # Only addresses legal on the previous strict A.7 upper overlap.
                    if W and prev is not None:
                        ph,pd,pw=prev;oldclip=(S>ph-pw+pd)&(S<=ph)
                        sv=np.maximum(0,(valid&oldclip[None,:]).sum(axis=1)-C);strict+=sv
                        ov=np.array([int(b) in prev_eligible for b in S],bool);ev=np.maximum(0,(valid&ov[None,:]).sum(axis=1)-C);eligible+=ev
                        assert np.all(ev<=sv) and np.all(sv<=v)
                        for j in np.flatnonzero(sv):strict_ids[int(j)].append(f"{rec['block']}:{rec['rail']}@{rec['first_E']}")
                for j in np.flatnonzero(v*active):ids[int(j)].append(f"{rec['block']}:{rec['rail']}@{rec['first_E']}")
                for j in np.flatnonzero(v*(E==rec['first_E'])):born[int(j)].append(f"{rec['block']}:{rec['rail']}@{rec['first_E']}")
                new_due+=np.maximum(0,(valid&(a>=rr[0]['newlo'])).sum(axis=1)-C)*prior
                checks['receipt_frame_projections']+=1;checks['receipt_lag_slots']+=J
            assert np.array_equal(total,np.array([r['floor'] for r in rr]));assert np.array_equal(due,np.array([r['due_floor'] for r in rr]));assert np.array_equal(seam,np.array([r['seam_floor'] for r in rr]));checks['target_checks']+=J
            # Existing receipt schedules and newly acquired certificates union.
            # For each acquisition time, project the *entire* rest-of-frame
            # schedule; gap energy splits computed on retained vertices.
            mask=seam>0;gain=0;start=excess(mask);pos=[-1]+list(map(int,np.flatnonzero(mask)))+[J]
            for rec in sorted((r for r in R[case] if r['frame']==fi),key=lambda r:r['first_E']):
                S=rec['S'];a=E[:,None]-S;v=(a>=L)&(a<U)&(a<=E[:,None]//2)&(a>=3);v&=bits[np.clip(a,0,len(bits)-1)]&np.isin(a%12,[1,5,7,11]);support=(v.sum(axis=1)>rec['late'])&(E>=rec['first_E']);new=np.flatnonzero(support&~mask)
                for x in new:
                    import bisect
                    p=bisect.bisect_left(pos,int(x));g=2*(int(x)-pos[p-1])*(pos[p]-int(x));gain+=g;pos.insert(p,int(x))
                mask|=support;checks['calendar_receipt_additions']+=1
                assert excess(mask)==start-gain
            assert np.array_equal(mask,total>0)
            # First uncovered lag for seam-only calendar and final calendar.
            for family in range(0,12,2):
                idx=np.flatnonzero(E%12==family);m=seam[idx]>0;f=total[idx]>0
                a=np.flatnonzero(~m);b=np.flatnonzero(~f)
                gaps.append(dict(case=case,frame=fi,family=f'E{family:02}',J=len(idx),seam_first_uncovered=int(a[0]) if len(a) else len(idx),final_first_uncovered=int(b[0]) if len(b) else len(idx),seam_excess=excess(m),final_excess=excess(f)))
            for i,r in enumerate(rr):out.append(dict(case=case,frame=fi,E=int(E[i]),due_floor=int(due[i]),older_receipt_floor=int(seam[i]),strict_overlap_floor=int(strict[i]),previously_eligible_floor=int(eligible[i]),new_band_due_floor=int(new_due[i]),final_floor=int(total[i]),receipt_ids=';'.join(ids[i]),strict_receipt_ids=';'.join(strict_ids[i]),new_positive_receipt_ids=';'.join(born[i])))
            summary.append(dict(case=case,frame=fi,targets=J,due=int((due>0).sum()),older_receipt=int((seam>0).sum()),strict_overlap=int((strict>0).sum()),previously_eligible=int((eligible>0).sum()),new_band_due=int((new_due>0).sum()),certified=int((total>0).sum()),seam_excess=start,split_gain=gain,final_excess=excess(mask)))
            A=np.flatnonzero(bits[L:U])+L;A=A[np.isin(A%12,[1,5,7,11])];prev_eligible=set()
            for e in E:prev_eligible.update(map(int,e-A[np.isin(A%12,[u for u,v in lanes(int(e)%12)])]))
            prev=(H,delta,W)
    write('schedule_receipts.csv',out);write('seam_summary.csv',summary);write('deadline_species.csv',gaps);(ROOT/'schedule_audit.json').write_text(json.dumps(checks,indent=2));print(checks)
if __name__=='__main__':main()
