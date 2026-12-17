from pathlib import Path
import sys,csv,json
sys.path.insert(0,str(Path(sys.argv[1])/'research'/'OuroborosYTrimAssemblyLab_v365'))
from ouroboros_assembly_core import recursive_prime_wave_bank
B=recursive_prime_wave_bank(510600)
R=list(csv.DictReader(open('joint.csv')))
def total(k):return sum(int(x[k]) for x in R)
print(json.dumps(dict(scope='joint.py only, per-frame repeats included',frames=len(R),source_limit=510600,bank_size=len(B),source_primes_through_N=sum(sum(p<=int(x['N']) for p in B) for x in R),tail_R1_source_rows=total('D'),early_multiple_visits=sum(sum((int(x['start'])+int(x['width'])-1)//p-(int(x['start'])-1)//p for p in B if 5<=p<=int(x['c'])) for x in R),target_prime_label_queries=0,unit_physical_frames=0,clips=total('clips'),one_integer_clips=total('width1'),capacity_one_clips=total('capacity1'),validation_shell_positions_separate=sum(2*n for n in set(int(x['N']) for x in R))),indent=2))
