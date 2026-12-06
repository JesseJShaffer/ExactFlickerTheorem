"""Lossless CSV views of the threshold grid and physical folded-band prices."""
from pathlib import Path
import csv
import json
HERE=Path(__file__).resolve().parent
def main():
    h=json.loads((HERE/'prospective.json').read_bytes())
    with (HERE/'thresholds.csv').open('w',newline='') as f:
        w=csv.writer(f,lineterminator='\n');w.writerow(['N','moments','support','cap','null_face','Cstar_low_times_2^66','Cstar_high_times_2^66','farkas_gap_lower_times_2^66'])
        for t in h['rows']:w.writerow([t['N'],t['moments'],t['support'],t['cap'],t['zero_target'],*t.get('Cstar_ticks',['','']),t.get('farkas_budget_gap_floor_ticks','')])
    with (HERE/'physical_bands.csv').open('w',newline='') as f:
        w=csv.writer(f,lineterminator='\n');w.writerow(['N','lo_d','hi_d','mixed_count','theta_lo_times_2^66','theta_hi_times_2^66','count_rate_lo_times_2^66','count_rate_hi_times_2^66'])
        for r in json.loads((HERE/'physical.json').read_bytes())['rows']:
            for b in r['bands']:w.writerow([r['N'],*b['band'],b['counts'],*b['Ctheta_ticks'],*b['Ccnt_ticks']])
if __name__=='__main__':main()
