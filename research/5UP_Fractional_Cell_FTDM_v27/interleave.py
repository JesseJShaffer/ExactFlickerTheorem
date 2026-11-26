#!/usr/bin/env python3
"""Cross-species TDM stepping, preserving full physical slots and exact PA.
+2 changes lower eligibility, +6 preserves it and swaps upper rails."""
from fractional import *

def main():
    P=seed(5039);P8=promote(7,P);g=grid(40320,P8,10092);out=[];stats=defaultdict(Counter)
    for d in (2,6,12):
        for E in range(72,10081-d,2):
            a=rows(E);b=E-a;b1=b+d;X,R=divmod(E,12);X1,R1=divmod(E+d,12)
            k=np.minimum(6,(a-1)//X);k1=np.minimum(6,(a-1)//X1);migration=int((k!=k1).sum());assert migration<=(12 if X1>X else 0)
            if X1>X:
                for h in range(1,7):assert np.array_equal(a[(k==h)&(k1==h-1)],a[(a>h*X)&(a<=h*X1)])
            L=g['PA'][a];old=L&g['PA'][b];new=L&g['PA'][b1]
            oldlegal=np.isin(a%12,RAILS)&np.isin(b%12,RAILS);newlegal=np.isin(a%12,RAILS)&np.isin(b1%12,RAILS)
            if d in (6,12):assert np.array_equal(oldlegal,newlegal)
            if d==2 and R in (2,8):assert not np.any(oldlegal&newlegal);assert not np.any(old&new&oldlegal)
            if d==6:assert np.array_equal((b%12+6)%12,b1%12)
            # Prime persistence is not same-source composite persistence.
            both=oldlegal&newlegal;bad=both&~g['PA'][b]&~g['PA'][b1];assert np.all(g['lpf'][b[bad]]!=g['lpf'][b1[bad]])
            aa=rows(E+d);added=aa[aa>E//2];ent=int((g['PA'][added]&g['PA'][E+d-added]).sum());rel=int((~old&new).sum());blk=int((old&~new).sum());assert int(old.sum())+rel-blk+ent==int((g['PA'][aa]&g['PA'][E+d-aa]).sum())
            r=dict(step=d,E=E,family=f'E{R:02}',next_family=f'E{R1:02}',old_legal=int(oldlegal.sum()),retained_legal=int(both.sum()),activated=int((newlegal&~oldlegal).sum()),deactivated=int((oldlegal&~newlegal).sum()),retained_PA_PA=int((old&new).sum()),retained_unit_PA_PA=int((old&new&both).sum()),released=rel,blocked=blk,entered=ent,macro_migrating=migration)
            out.append(r);s=stats[d,R];s['targets']+=1;s['retained_unit_PA_PA']+=r['retained_unit_PA_PA'];s['max_migration']=max(s['max_migration'],migration);s['activation']+=r['activated'];s['deactivation']+=r['deactivated']
    write(ROOT/'interleave.csv',out)
    summary=[dict(step=d,family=f'E{r:02}',**v) for (d,r),v in sorted(stats.items())];write(ROOT/'interleave_summary.csv',summary)
    print('steps',len(out),'max migration',max(r['macro_migrating'] for r in out));print(*summary,sep='\n')
if __name__=='__main__':main()
