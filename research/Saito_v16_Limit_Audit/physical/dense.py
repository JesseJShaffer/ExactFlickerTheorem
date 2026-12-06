import csv,io,json,subprocess,sys,tempfile
from pathlib import Path
from math import isqrt
def main(out):
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'dense'
        subprocess.run(['c++','-std=c++17','-O2',str(Path(__file__).with_name('dense.cpp')),'-o',str(exe)],check=True)
        rs=[{k:int(v)for k,v in r.items()}for r in csv.DictReader(io.StringIO(subprocess.check_output([exe],text=True)))]
    primes=[p for p in range(3,1100,2) if all(p%d for d in range(2,isqrt(p)+1))]
    sums={}
    for w in (2,6):
        rr=[r for r in rs if r['W']==w]
        cubes={isqrt(p**3):p**3 for p in primes if w%p and 32<=isqrt(p**3)<=4096}
        assert len(rr)==4065 and not any(r['strict_cube_bad'] for r in rr)
        assert cubes=={r['N']:r['first_cube']for r in rr if r['first_cube']}
        sums[w]={'shells':len(rr),'strict_tail_fail_shells':sum(r['strict_bad']>0 for r in rr),
                 'first_strict_tail_failure_from_32':next((r for r in rr if r['strict_bad']),None),
                 'first_strict_tail_failure_from_128':next((r for r in rr if r['strict_bad'] and r['N']>=128),None),
                 'first_inclusive_tail_failure_from_128':next((r for r in rr if r['inclusive_bad'] and r['N']>=128),None),
                 'count_cube_exceptions':sum(r['cube_bad'] for r in rr),
                 'count_for_upper_edge':sum(r['strict_cube_bad']for r in rr),
                 'cube_shell_count_32_to_32768':sum(w%p!=0 and 32<=isqrt(p**3)<=32768 for p in primes)}
    out.write_text(json.dumps(sums,indent=2)+'\n')
if __name__=='__main__':main(Path(sys.argv[1]))
