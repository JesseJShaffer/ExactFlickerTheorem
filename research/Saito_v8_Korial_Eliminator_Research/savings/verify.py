"""Independent trial-division audit of the symbolic deductions and projections."""
import argparse
from collections import Counter
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json
from bank import DeductionBank
HERE=Path(__file__).resolve().parent

def factors(n):
    fs=[];p=2
    while p*p<=n:
        while n%p==0:fs.append(p);n//=p
        p+=1
    if n>1:fs.append(n)
    return tuple(fs)

def main():
    pa=argparse.ArgumentParser();pa.add_argument('--write',action='store_true');args=pa.parse_args()
    windows=0;shells=0;frames=0;higher=0
    for x in range(2,81):
        h=2*x*x;b=DeductionBank(x,h)
        fs=[()]+[factors(n) for n in range(1,h+1)]
        for left,right in [(0,h),(0,x*x),(x*x,h),(x*x-1,x*x),(h-1,h),(x,x),(1,x)]:
            row=b.interval(left,right);rough=Counter()
            for n in range(max(2,left+1),right+1):
                if len(fs[n])>1 and fs[n][0]>x:rough[fs[n][0],len(fs[n])]+=1
            got={(r['lpf'],int(k)):val for r in row['owners'] for k,val in r['multiplicity_ranks'].items()}
            assert dict(rough)==got and row['rough_composite_debit']==sum(rough.values())
            assert row['exact_prime_count']==sum(len(fs[n])==1 for n in range(left+1,right+1))
            windows+=1
        for n in range(x,isqrt(h+1)):
            if n*n+2*n>h:continue
            positions=[]
            for row in b.pronic_shell(n):
                a=row['lower_half'];z=row['upper_half']
                if a and z and a['deduct'] and z['deduct']:
                    assert z['cofactor']==a['cofactor']+2
                positions.extend(w['product'] for w in (a,z) if w and w['deduct'])
            want=[t for t in range(n*n+1,n*n+2*n+1) if len(fs[t])>1 and fs[t][0]>x]
            assert sorted(positions)==want;shells+=1
        for m in {4,max(4,x),max(4,x*x//2),x*x}:
            if m>x*x:continue
            rec=b.reflected(m)
            want=[a for a in range(3,m) if len(fs[a])==len(fs[2*m-a])==1]
            assert rec['strict_lower_witnesses']==want
            assert rec['post_head_obstructions']==sum(len(fs[a])==1 and len(fs[2*m-a])>1 and fs[2*m-a][0]>x for a in range(3,m))
            frames+=1
    for x in (2,3,5,7,11):
        q=DeductionBank(x,x).q
        top=q**4+q*q
        b=DeductionBank(x,top);fs=[()]+[factors(n) for n in range(1,top+1)]
        for L,U in [(0,top),(q**3-1,q**3),(q**3,q**4),(q**4-1,q**4)]:
            result=b.interval(L,U)
            expect=Counter((fs[t][0],len(fs[t])) for t in range(L+1,U+1) if len(fs[t])>=2 and fs[t][0]>x)
            assert {(r['lpf'],int(k)):v for r in result['owners'] for k,v in r['multiplicity_ranks'].items()}==expect
            assert result['exact_prime_count']==sum(len(fs[t])==1 for t in range(L+1,U+1))
            higher+=1
    b=DeductionBank(67,2*67**2);lane=next(r for r in b.pronic_shell(87) if r['lpf']==71)
    assert [v['product'] for v in (lane['lower_half'],lane['upper_half']) if v['deduct']]==[7597,7739]
    rows=[]
    for x in (2,5,7,11,19,67,100,1000,10000):
        b=DeductionBank(x,2*x*x);row=b.interval(x*x,2*x*x)
        rows.append({k:v for k,v in row.items() if k!='owners'})
    upper=DeductionBank(11,242)
    out=dict(evidence='integer replay, independent trial factorization used only by verification',
        fixed_seed_tests_2_through_80=windows,pronic_shells=shells,reflected_frames=frames,
        higher_rank_windows=higher,example_doubled_annuli=rows,
        example_x11=upper.interval(121,242),example_sharp_pronic=lane)
    dest=HERE/'verified_counts.json';raw=json.dumps(out,indent=2)+'\n'
    if args.write:dest.write_text(raw)
    else:
        assert dest.read_text()==raw
        manifest=HERE/'SHA256SUMS.txt'
        if manifest.exists():
            for line in manifest.read_text().splitlines():
                h,path=line.split('  ',1);assert sha256((HERE/path).read_bytes()).hexdigest()==h
    print(f'PASS {windows} finite windows, {shells} pronic shells, {frames} reflected frames, {higher} higher-rank windows.')
if __name__=='__main__':main()
