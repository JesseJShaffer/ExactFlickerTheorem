"""Combine the sharpest independently certified lower and upper endpoints on the extended grid."""
import csv
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
TICK=1<<66
def load(path,key):
    return json.loads(path.read_bytes())[key]
def main():
    outer=load(ROOT/'pillar_lp/extended_forecast.json','rows')
    raw=load(HERE/'bounds.json','rows')
    high={(r['N'],r['W'],f):v for r in raw for f,v in r['cap_upper_ticks'].items()}
    primary=load(ROOT/'pillar_lp/prospective.json','rows')
    primary_cells={(r['N'],r['W'],v['family']):v['Cstar_ticks'] for r in primary for v in r['cases']
                   if 'Cstar_ticks'in v and v['other'] is None}
    equality={(r['N'],r['W'],r['family']):r['cap_ticks'] for r in load(HERE/'equality/results.json','results')}
    refined={};symbolic=set(equality)
    if (HERE/'refined.json').is_file():
        for r in load(HERE/'refined.json','rows'):
            for f,v in r['cap_upper_ticks'].items():
                k=r['N'],r['W'],f;refined[k]=v
                if r.get('exact_optimum')=='B/H':symbolic.add(k)
    with (HERE/'comparison.csv').open('w',newline='') as fh:
        cs=csv.writer(fh,lineterminator='\n')
        cs.writerow(['N','W','family','Cstar_lower_ticks','Cstar_upper_ticks','tick_denominator','resolution'])
        for row in outer:
            n,w=row['N'],row['W']
            for f,end in sorted(row['families'].items()):
                k=n,w,f
                lo=end['necessary_lower_ticks'];hi=min(high[k],end['largest_possible_finite_cap_upper_ticks'])
                if k in primary_cells:lo=max(lo,primary_cells[k][0]);hi=min(hi,primary_cells[k][1])
                if k in refined:hi=min(hi,refined[k])
                if k in equality:lo=max(lo,equality[k][0]);hi=min(hi,equality[k][1])
                assert 0<lo<=hi
                label='exactly B/H' if k in symbolic else 'one tick' if hi-lo<=1 else 'finite bracket'
                cs.writerow([n,w,f,lo,hi,TICK,label])
if __name__=='__main__':main()
