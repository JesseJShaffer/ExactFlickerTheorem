#!/usr/bin/env python3
"""Exact native factorial-distance obstruction for the actual v34 packets.
No new prime test, no giant factorial raster, no congruence intersection."""
from packet import ROOT,write
import csv,math

def main():
    r=list(csv.DictReader((ROOT/'packet_donors.csv').open()));rows=[]
    for e in range(0,12,2):
        a=[int(x['a']) for x in r if x['case']=='fact12' and x['family']==f'E{e:02}'];off=e or 12;N=max(a)-off;H=math.factorial(N);W=math.factorial(N-1)//4;E=H+off
        assert H%12==0 and all(720<=x and x+720<W and x<=E//2 for x in a)
        for x in a:
            d=x-off;assert 2<=d<=N and H%d==0 and H//d-1>1 and E-x==d*(H//d-1)
            rows.append(dict(case='v34_prospective',family=f'E{e:02}',factorial_index=N,offset=off,donor=x,divisor=d,strict_clip_valid=1))
    write('fixed_packet_factorial_lock.csv',rows);print('Exact later factorial lock receipts:',len(rows))
if __name__=='__main__':main()
