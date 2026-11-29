"""Cross the actual native prefix predictions with Lucas-certified endpoints."""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
import json
from math import factorial, gcd, isqrt, lcm, prod
import subprocess

import common22
import spot22

LOCAL = common22.HOME_DIR
CLIPS = LOCAL / 'cross22_t1.json'
RESULT = LOCAL / 'cross22.json'


def check(ok, message):
    if not ok:
        raise ValueError(message)


def emit(path, obj, replay):
    raw = spot22.encoding(obj)
    if replay:
        check(path.read_bytes() == raw, f'{path.name} byte replay mismatch')
    else:
        path.write_bytes(raw)
    print(path.name, sha256(raw).hexdigest(), flush=True)


def compare_shells(spot, replay):
    binary = common22.build('legendre22')
    gaps = common22.sources()
    results = []
    for row in spot['observations']['shells']:
        s, w = row['s'], row['width']
        raw = subprocess.check_output([str(binary), str(s), '0', str(w), str(gaps)])
        owners, charts = {}, {}
        for line in raw.decode('ascii').splitlines():
            tag, *items = line.split()
            ints = [int(x) for x in items]
            if tag == 'O' and len(ints) == 6:
                key = ints[0]
                check(key not in owners, 'duplicate owner ledger')
                owners[key] = ints[1:]
            elif tag == 'A' and len(ints) == 10:
                key = tuple(ints[:2])
                check(key not in charts, 'duplicate chart ledger')
                charts[key] = ints[2:]
            else:
                raise ValueError('unknown source row ' + line)
        expected = {(a,i):v for a,vs,_ in row['charts'] for i,v in enumerate(vs)}
        check(owners == dict(enumerate(row['owners'])), f'S={s} owner mismatch {owners}')
        for label, ledger in expected.items():
            check(charts.get(label) == ledger,
                  f'S={s} chart {label} mismatch {charts.get(label)} vs {ledger}')
        check(set(charts) == set(expected), f'S={s} unexpected source charts')
        results.append(dict(s=s, width=w, owners=[owners[0],owners[1]],
                            chart_lane_cells=len(charts), raw_sha256=sha256(raw).hexdigest()))
        print('native prefix and factor proof agree', s, flush=True)
    evidence = dict(source_cpp_sha256=sha256((LOCAL/'legendre22.cpp').read_bytes()).hexdigest(),
                    source_header_sha256=sha256((LOCAL/'sources22.hpp').read_bytes()).hexdigest(),
                    spot_sha256=sha256((LOCAL/'spot22.json').read_bytes()).hexdigest(), rows=results)
    emit(CLIPS, evidence, replay)


def reduced_phase(anchor, modulus, rhs):
    g = gcd(anchor, modulus)
    if rhs % g:
        return None
    period = modulus//g
    phase = (rhs//g)*pow(anchor//g,-1,period)%period if period>1 else 0
    return phase,period


def kaporials(n):
    # Half factorial, ascending factorial and squarorial checks at each rung.
    rows = []
    for p in (7,11,13):
        length = p//2+1
        k = prod(range(p-length+1,p+1))
        check(k == factorial(p)//factorial(p-length) and k%factorial(length)==0,
              'ascending factorial identity')
        radical = prod(v for v in (2,3,5,7,11,13) if k%v==0)
        check(radical == prod(v for v in (2,3,5,7,11,13) if v<=p),
              'half factorial failed complete primitive source set')
        rows.append((k,radical))
    anchor = factorial(n)
    return [anchor,rows[0][0],rows[1][0],rows[2][0],rows[2][1],
            rows[2][1]**2,lcm(anchor,rows[2][1]**2),4*rows[2][1]]


def check_bank_structure(factors, observations):
    lookup = {(v['n'],v['native'],v['rail'],v['d']):v for v in observations}
    counts = Counter()
    phase_digest = sha256()
    borrow_digest = sha256()
    for k,native,rail,origin,d,triples in spot22.banks():
        row = lookup[k,native,rail,d]
        for arm, target in ((1,factorial(k)+rail),(2,factorial(k)+rail+d)):
            owners = Counter()
            tensor = Counter()
            template = row['old_omc' if arm==1 else 'new_omc']
            for tri in triples:
                a, upper = tri[0],tri[arm]
                lf,uf = factors[a],factors[upper]
                lp,up = lf[0][0],uf[0][0]
                if lp == a and up != upper:
                    check(2 < up <= isqrt(upper),'improper Pven owner')
                    owners[up] += 1
                tensor[(lp==a, up==upper, a%4, upper%4)] += 1
                for anchor in kaporials(k):
                    t,r=divmod(a,anchor)
                    te,re=divmod(target,anchor)
                    borrow=int(r>re)
                    ut,ur=te-t-borrow,re+borrow*anchor-r
                    check((ut,ur)==divmod(upper,anchor), 'quotient-shear borrow')
                    borrow_digest.update(f'{anchor},{target},{t},{r},{ut},{ur},{borrow};'.encode())
                    counts['borrowed' if borrow else 'no_borrow']+=1
                    if anchor%4==0:
                        check(a%4==r%4 and upper%4==ur%4,'chiral slot mismatch')
                    powers = {p:max(1,e) for p,e in lf}
                    for p,e in uf:
                        powers[p] = max(e,powers.get(p,0))
                    for p in (3,5,7):
                        powers.setdefault(p,1)
                    for p,maxe in sorted(powers.items()):
                        check(len({0,target%p})==(1 if target%p==0 else 2),'orbit count')
                        for e in range(1,maxe+2):
                            m=p**e
                            lower = reduced_phase(anchor,m,-r)
                            upper_phase = reduced_phase(anchor,m,target-r)
                            for num,phase in ((a,lower),(upper,upper_phase)):
                                check((num%m==0)==(phase is not None and t%phase[1]==phase[0]),
                                      'physical hit/reduced F37 mismatch')
                                counts['incompatible' if phase is None else 'compatible'] += 1
                                phase_digest.update(
                                    f'{anchor},{target},{a},{num},{p},{e},{phase};'.encode())
                            if gcd(anchor,m)==1:
                                shift=(target*pow(anchor,-1,m))%m
                                check((lower[0]+shift)%m==upper_phase[0],'F37 phase difference')
                                counts['invertible_shifts']+=1
            n,lo,hi,miss,cc,wins=template
            check(lo==wins+miss and wins==lo+hi-n+cc and sum(owners.values())==miss,
                  'A.5 owner conservation')
            check(sum(tensor.values())==n and sum(v for (l,h,*_),v in tensor.items() if l and h)==wins,
                  'A.5 chiral tensor')
            counts['omc_checks']+=1
    return dict(counts=dict(counts),phase_sha256=phase_digest.hexdigest(),
                borrow_sha256=borrow_digest.hexdigest())


def extinction_and_caps(factors):
    # K distinct odd factors must exceed the product of the K least odd primes.
    from_small = (3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61)
    ks=Counter()
    proper=depth=0
    for x,f in factors.items():
        k=len(f)
        check(k<=len(from_small) and prod(from_small[:k])<=prod(p for p,_ in f)<=x,
              'distinct-prime product bound')
        if f[0][0]!=x:
            proper+=1
            q=f[0][0]
            cofactor=f[1:] if f[0][1]==1 else [(q,f[0][1]-1),*f[1:]]
            check(cofactor[0][0]>=q and q<=isqrt(x) and cofactor[-1][0]==f[-1][0],
                  'LPF and GPF source cap')
        for p,e in f:
            check(p**e<=x and (x//p**e)%p,'reciprocal power/depth cap')
            depth+=1
        check((isqrt(x)**2==x)==all(e%2==0 for _,e in f),'square species')
        ks[k]+=1
    ladder=[]
    for pmax,w in ((3,6),(5,30),(7,210),(11,2310),(13,30030)):
        m=4*w
        sources=[p for p in (2,3,5,7,11,13) if w%p==0]
        units={x for x in range(1,m,6) if gcd(x,m)==1}
        squares={u*u%m for u in units}
        check(len(units)==len(squares)*2**len(sources),'extinction ratio')
        hits=immune=0
        for x,f in factors.items():
            if x%6!=1 or gcd(x,m)!=1:
                continue
            if x%m in squares:
                hits+=1
            else:
                immune+=1
                check(any(e%2==1 for _,e in f),'actual square in extinct residue')
        ladder.append([pmax,m,len(units),len(squares),hits,immune])
    return dict(ladder=ladder,distinct_source_counts=sorted(ks.items()),
                proper_owners=proper,exact_depth_checks=depth)


def gold_comparison(spot):
    path=LOCAL/'gold22.json'
    gold=json.loads(path.read_bytes())
    truth={(r['n'],r['native'],r['rail'],r['d']):r['new_omc'] for r in spot['observations']['banks']}
    outputs={}
    for row in gold['factorials']:
        for native,rail,d,*v in row['spot']:
            key=(row['n'],native,rail,d)
            check(key not in outputs, 'duplicate source-bank prefix')
            outputs[key]=v
    check(outputs==truth, 'native bank first-32 OMC mismatch')
    return dict(prefixes=len(truth),omc_fields=6*len(truth),
                gold_sha256=sha256(path.read_bytes()).hexdigest(),
                native_prefixes_sha256=sha256(spot22.encoding(sorted([list(k),v] for k,v in outputs.items()))).hexdigest())


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--t1-only',action='store_true',help='run all five native T1 clips')
    parser.add_argument('--replay',action='store_true',help='compare regenerated bytes')
    args=parser.parse_args()
    spot=json.loads((LOCAL/'spot22.json').read_bytes())
    spot22.verify(spot)
    if args.t1_only:
        compare_shells(spot,args.replay)
        return
    check(CLIPS.is_file(),'run --t1-only first to collect native prefix stdout')
    header=json.loads(CLIPS.read_bytes())
    for field,path in (('source_cpp_sha256',LOCAL/'legendre22.cpp'),
                       ('source_header_sha256',LOCAL/'sources22.hpp'),('spot_sha256',LOCAL/'spot22.json')):
        check(header[field]==sha256(path.read_bytes()).hexdigest(),'stale T1 binding')
    factors=spot22.read_certificates(spot['prime_proofs'],spot['composite_factorizations'],spot22.domain())
    emit(RESULT,dict(shell_receipt_sha256=sha256(CLIPS.read_bytes()).hexdigest(),
                     gold=gold_comparison(spot),full_grid=check_bank_structure(factors,spot['observations']['banks']),
                     species=extinction_and_caps(factors)),args.replay)


if __name__=='__main__':
    main()
