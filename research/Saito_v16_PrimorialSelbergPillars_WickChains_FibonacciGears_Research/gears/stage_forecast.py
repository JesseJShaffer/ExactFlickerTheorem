"""Committed visible first moments and bulk/terminal eligibility before opening truth."""
import json
from fractions import Fraction as F
from pathlib import Path
from common import head,count,FIB
from prices import SCALE
HERE=Path(__file__).parent
def main():
    rows=[]
    for n in sorted(set(FIB[11:23])|{2**k for k in range(7,16)}):
        U=n*(n+2)
        for w in (2,6):
            C=count(n,w); stages=[];e=F(C)
            for r in head(n):
                if w%r==0:continue
                t=count(n,w,r);phase=r*t-C
                e*=F(r-1,r)
                floor=e.numerator*SCALE//e.denominator
                stages.append([r,t,phase,floor,-(-(e.numerator*SCALE)//e.denominator)])
            near=[r for r in head(n)if n*n<r**3<=U]
            rows.append(dict(N=n,W=w,C=C,stages=stages,possible_cube_exception=near))
    (HERE/'stage_forecast.json').write_text(json.dumps(dict(rows=rows,target_label_queries=0,evidence_class='CERTIFIED_FINITE',
        columns=['r','rough_multiple_count','phase_num','independent_survivor_lower_ticks','independent_survivor_upper_ticks'],scale=SCALE),sort_keys=True,separators=(',',':'))+'\n')
if __name__=='__main__':main()
