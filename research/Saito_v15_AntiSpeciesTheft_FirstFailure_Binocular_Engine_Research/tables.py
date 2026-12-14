"""Lossless integer-tick views of forecast thresholds and physical capacity measurements."""
from pathlib import Path
import json,csv
HERE=Path(__file__).resolve().parent

def main():
    forecast=json.loads((HERE/'species_lp/prospective.json').read_bytes())
    physical=json.loads((HERE/'species_lp/physical.json').read_bytes())
    with (HERE/'species_lp/thresholds.csv').open('w',newline='')as f:
        write=csv.writer(f,lineterminator='\n').writerow
        write(['N','marginals','family','fixed_non_Pven_prime_cap','status','C_low_times_2^66','C_high_times_2^66','Farkas_gap_low_times_2^66'])
        for z in forecast['rows']:
            write([z['N'],z['moments'],z['family'],z['fixed_other'],z['zero_target'],*z.get('Cstar_ticks',['','']),z.get('gap_floor_ticks','')])
    with (HERE/'species_lp/physical_bounds.csv').open('w',newline='')as f:
        write=csv.writer(f,lineterminator='\n').writerow
        write(['N','family','common_C_low_times_2^66','common_C_high_times_2^66','uniform_charge_lower','uniform_dual_lower','combined_lower','separate_band_lower','v14_plain_lower','prime_census'])
        for z in physical['rows']:
            for family,rr in z['families'].items():
                write([z['N'],family,*rr['cap_measurements']['common_C_ticks'],rr['charge_only_lower']['common'],rr['strongest_tested_dual_lower']['common'],rr['combined_lower']['common'],rr['combined_lower']['individual'],z['v14_plain_common_lower'],z['census_P']])
if __name__=='__main__':main()
