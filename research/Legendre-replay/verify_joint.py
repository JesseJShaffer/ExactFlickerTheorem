from pathlib import Path
import csv,sys
from collections import Counter
sys.path.insert(0,str(Path(sys.argv[1])/'research'/'OuroborosYTrimAssemblyLab_v365'))
from ouroboros_assembly_core import recursive_prime_wave_bank,scan_shell_factor_towers
bank=recursive_prime_wave_bank(510600)
print('N,start,width,P,T1,slack1')
last=0
for row in list(csv.reader(open('joint.csv')))[1:]:
 n,s,w,c,J,D,K1,m,*_=map(int,row)
 if last!=n:
  rows=scan_shell_factor_towers(n,c,bank)
  last=n
 t=Counter((tw[0]%12 if tw else 0) for x,(tw,u) in rows.items() if s<=x<s+w and x%12==1)
 assert J==t[0]+t[1] and t[1]<=K1 and m<=t[0]
 print(n,s,w,t[0],t[1],K1-t[1],sep=',')
