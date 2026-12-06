"""Independent six-rail and sampled quantile, multiplicity and cube comparison."""
from pathlib import Path
from hashlib import sha256
import math,csv,subprocess,tempfile,json,os
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent.parent
def main():
    seal=ROOT/'FORECAST_COMMITMENTS.txt'
    for line in seal.read_text().splitlines():
        h,p=line.split();assert h==sha256((ROOT/p).read_bytes()).hexdigest()
    assert len(seal.read_text().splitlines())==8
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'independent'
        subprocess.run(['g++','-O3','-std=c++17','-fopenmp',str(HERE/'dense_product.cpp'),'-o',str(exe)],check=True)
        env=dict(os.environ,OMP_NUM_THREADS='3')
        independent=subprocess.check_output([str(exe)],env=env)
        nibble=subprocess.run([str(exe),"150000","nibbles"],env=env,capture_output=True,check=True)
        catalog=subprocess.check_output([str(exe),'150000','cubes'],env=env)
    expected=(HERE.parent/'dense.csv').read_bytes()
    assert expected==independent==nibble.stdout
    packed_slots,prime_slots,multiple_slots,nibble_checks=map(int,nibble.stderr.split())
    # Count the same physical wheel-30 slots independently. Reused W2/W30
    # subranges do not get counted twice in these storage checks.
    def on_rail(x,w):
        residues=[r for r in range(1,w+1) if math.gcd(r,w)==1]
        return x//w*len(residues)+sum(r<=x%w for r in residues)
    slot_count=0;prime_count=0;unique_windows=0
    for record in csv.DictReader(expected.decode().splitlines()):
        n,w,c=map(int,(record["N"],record["W"],record["composites"]))
        if w!=6 and not (w==30 and n>150000):continue
        lo=n*n;hi=lo+2*n
        slot_count+=on_rail(hi,30)-on_rail(lo,30)
        prime_count+=on_rail(hi,w)-on_rail(lo,w)-c
        unique_windows+=1
    assert (packed_slots,prime_slots)==(slot_count,prime_count)
    assert unique_windows==149971 and 0<multiple_slots<packed_slots-prime_slots
    assert nibble_checks>=100
    actual=[tuple(map(int,r)) for r in csv.reader(catalog.decode().splitlines()[1:])]
    ps=[p for p in range(2,3000) if all(p%t for t in range(2,math.isqrt(p)+1))]
    wanted=[(math.isqrt(p**3),w,p,p**3) for w in (2,6,30) for p in ps if w%p and 32<=math.isqrt(p**3)<=150000]
    assert actual==wanted
    (HERE/'cube_catalog.csv').write_bytes(catalog)
    results=dict(evidence_class='RETROSPECTIVE_CONTROL',matched_dense_rows=independent.count(b'\n')-1,
                 exact_fields_per_row=9,mismatches=0,matched_bytes_sha256=sha256(independent).hexdigest(),
                 matched_cube_catalog_sha256=sha256(catalog).hexdigest(),three_wheel_cube_shell_tests=3*(150000-31),
                 cube_exception_counts={str(w):sum(x[1]==w for x in actual) for w in (2,6,30)},
                 off_cube_lower_exceptions=0,above_upper_exceptions=0,
                 independent_storage_modes=['one_bit_primality','four_bit_distinct_small_prime_count'],
                 nibble_bits_per_admissible_address=4,nibble_slots_per_uint64=16,
                 nibble_all_rows_equal=nibble.stdout.count(b'\n')-1,
                 nibble_csv_sha256=sha256(nibble.stdout).hexdigest(),nibble_unique_physical_windows=unique_windows,
                 nibble_admissible_slots=packed_slots,nibble_zero_prime_slots=prime_slots,
                 nibble_single_small_prime_slots=packed_slots-prime_slots-multiple_slots,
                 nibble_multiple_small_prime_slots=multiple_slots,nibble_direct_factor_checks=nibble_checks)
    (ROOT/'receipts/wheel_independent.json').write_text(json.dumps(results,separators=(',',':'),sort_keys=True)+'\n')
if __name__=='__main__':main()
