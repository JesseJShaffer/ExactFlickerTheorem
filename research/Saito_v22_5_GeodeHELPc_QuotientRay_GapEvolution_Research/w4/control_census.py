"""Independent physical gap/control counts with traceable composite tests and recursive order proofs."""
import argparse
from fractions import Fraction
from hashlib import sha256
import csv,gzip,io,json
from math import isqrt
from pathlib import Path
from zipfile import ZipFile
from order import make_prime_certificates,verify_prime_certificates
ROOT=Path(__file__).resolve().parents[1]
REC=ROOT/'receipts';BANK=ROOT/'inputs/Saito_v22_5_Companion_Resources_Bundle.zip'
BASES=(2,3,5,7,11,13,17,19,23,29,31,37)
def rows():
    with ZipFile(BANK) as z:
        key=next(p for p in z.namelist() if p.endswith('/rsc_two_pattern_full_audit.csv'))
        raw=z.read(key)
    d=list(csv.DictReader(io.StringIO(raw.decode())))
    assert len(d)==787 and [int(r['g']) for r in d]==list(range(12,1586,2))
    return d,sha256(raw).hexdigest()
def source_primes(limit):
    bits=bytearray([1])*(limit+1);bits[:2]=bytes(2)
    for p in range(2,isqrt(limit)+1):
        if bits[p]:bits[p*p::p]=bytes((limit-p*p)//p+1)
    ps=[p for p in range(2,limit+1) if bits[p]]
    assert ps==[p for p in range(2,limit+1) if all(p%q for q in range(2,isqrt(p)+1))]
    return ps
def rough_slots(start,n,H,ps):
    """LPF>=H iff no proper source strictly below H. All sampled physical n exceed H."""
    assert start%2 and start>H
    live=bytearray([1])*n
    for q in ps:
        if q>=H:break
        if q==2:continue
        j=(-start*((q+1)//2))%q
        if j<n:live[j::q]=bytes((n-j-1)//q+1)
    return [start+i*2 for i,x in enumerate(live) if x]
def mr_fails(n,a):
    if a>=n:return False
    d=n-1;s=(d&-d).bit_length()-1;d>>=s
    x=pow(a,d,n)
    if x in (1,n-1):return False
    for _ in range(s-1):
        x=x*x%n
        if x==n-1:return False
    return True
def actual_addresses(rs):
    ps=source_primes(800);target=set()
    for row in rs:
        p=int(row['p1_str']);g=int(row['g']);H=g//2-1
        assert H==int(row['H'])
        target.update(rough_slots(p+2,H,H,ps))
        target.update(rough_slots(p+g+2,2*H,H,ps))
    return target
def generate(rs):
    witnesses={};positive=[]
    for n in sorted(actual_addresses(rs)):
        w=next((a for a in BASES if mr_fails(n,a)),0)
        if w:witnesses[str(n)]=w
        else:positive.append(n)
    nodes=make_prime_certificates(positive)
    return dict(composite_mr_base=witnesses,prime_nodes=nodes)
def verify(rs,tree,digest):
    nodes=verify_prime_certificates(tree['prime_nodes']);cert_nodes=len(nodes)
    comp={int(k):v for k,v in tree['composite_mr_base'].items()}
    assert all(a in BASES and mr_fails(n,a) for n,a in comp.items())
    assert not nodes.intersection(comp)
    ps=source_primes(800);gap_count=ctrl_count=total_P=0;used_candidates=set();used_primes=set()
    lines=[];metric=[];physical_addresses=0
    for row in rs:
        p=int(row['p1_str']);g=int(row['g']);h=g//2-1;K0=int(row['K'])
        gr=rough_slots(p+2,h,h,ps);ct=rough_slots(p+g+2,2*h,h,ps)
        assert all(x in comp for x in gr)
        assert all((x in comp)^(x in nodes) for x in ct)
        cp=[x for x in ct if x in nodes];P=len(cp)
        k=len(gr);T=len(ct)
        dv=Fraction(k,h)-Fraction(T-P,2*h);raw=Fraction(k,h)-Fraction(T,2*h)
        assert k==K0 and P==int(row['ctrl_primes_found'])
        # The archived d_K_all was printed to six decimal places, with primes INCLUDED.
        assert abs(raw-Fraction(row['d_K_all']))<=Fraction(1,2000000)
        lines.append([g,h,k,T,P,dv.numerator,dv.denominator])
        metric.append(dv);gap_count+=k;ctrl_count+=T;total_P+=P;physical_addresses+=3*h
        used_primes.update(cp);used_candidates.update(gr);used_candidates.update(ct)
    assert set(comp)==used_candidates-used_primes
    return dict(evidence_class='POST_OPENING_EXACT_PHYSICAL_GAP_AND_CONTROL',
      source_csv_sha256=digest,rows=len(rs),physical_slot_occurrences=physical_addresses,
      physical_gap_K_occurrences=gap_count,physical_control_T_occurrences=ctrl_count,
      physical_control_prime_occurrences=total_P,distinct_certified_control_primes=len(used_primes),
      certificate_nodes_including_two=cert_nodes,distinct_compositeness_witnesses=len(comp),
      columns=['gap','H','K_gap_LPF_ge_H','T_control_LPF_ge_H_including_primes','P_control_primes','repaired_delta_num','repaired_delta_den'],
      K_T_P_by_window=lines,positive_repaired_delta=sum(v>0 for v in metric),
      repaired_delta_mean=str(sum(metric)/len(metric)),K_and_P_source_disagreements=0,
      rounded_d_K_all_outside_half_ulp=0,
      physical_control_rule='2H odd addresses from p+g+2 through p+g+4H inclusive. Every row independently uses the full q<H residue exclusions at physical offsets. All remaining composites have explicit Miller-Rabin compositeness witnesses; every retained prime is verified by a recursive full-order n-1 tree.')
def encode(data):
    return (json.dumps(data,sort_keys=True,separators=(',',':'))+'\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--rebuild-certs',action='store_true');args=parser.parse_args()
    rs,d=rows()
    path=REC/'w4_control_proofs.json.gz'
    if args.rebuild_certs or not path.exists():
        tree=generate(rs)
        with path.open('wb') as target,gzip.GzipFile(filename='',fileobj=target,mode='wb',mtime=0,compresslevel=7) as z:z.write(encode(tree))
    else:tree=json.loads(gzip.decompress(path.read_bytes()))
    out=verify(rs,tree,d)
    (REC/'w4_control_census.json').write_bytes(encode(out))
    print('W4 physical controls:',out['rows'],out['physical_control_prime_occurrences'],out['distinct_compositeness_witnesses'],out['positive_repaired_delta'])
if __name__=='__main__':main()
