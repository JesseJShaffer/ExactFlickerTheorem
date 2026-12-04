"""Source-first Legendre shell experiment. Run with python3 -B."""
from bisect import bisect_right
from functools import lru_cache
import hashlib
import importlib.util
import json
from math import isqrt
from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent
W3 = next(HERE.parent.glob("Run14B_FullFrontier*/probe_*w3*.py"))
spec = importlib.util.spec_from_file_location("newton_shift_archived_w3", W3)
op = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = op
spec.loader.exec_module(op)
RAILS = (1, 5, 7, 11)


def first_odd_after(x):
    return x + 1 + x % 2


def offsets(origin, width, period, residue):
    first = 1 + (residue - origin - 1) % period
    return list(range(first, width + 1, period))


def predictor(s, sources, earlier_prime, ops):
    origin, width = s*s, 2*s
    top, z = origin + width, isqrt(s)
    primes = sources[:bisect_right(sources,s)]
    head = primes[:bisect_right(primes,z)]
    def on_carrier(n):
        return all(op.b_pulse_z(q, n)==0 for q in head)

    T = {n for n in range(first_odd_after(origin),top+1,2) if on_carrier(n)}
    classes = {key:set() for key in ("pq","pqr","p2q","cube")}
    square_rows = set()
    offers = set()
    rail_offers = {a:0 for a in RAILS}
    next_struck = set()
    next_z = isqrt(s+1)
    offer_count = phase_checks = 0
    example = {}
    max_read = 0
    def precursor_prime(cofactor):
        nonlocal max_read
        assert 1 < cofactor < origin
        max_read = max(max_read,cofactor)
        return earlier_prime(cofactor)

    for i,p in enumerate(primes):
        if p <= z:
            continue
        # Two-factor case: the larger cofactor is strictly beyond S.
        for u in range(first_odd_after(origin//p),top//p+1,2):
            assert u>s and u>p
            if precursor_prime(u):
                classes["pq"].add(p*u)
                op.verify_wave_shear_carrier(720,*divmod(p*u,720),p,u,0,ops)

        # Transport each fixed odd-multiple pulse; e=1 includes every raw strike.
        power,depth = p,1
        while power <= (s+2)**2-1:
            step = 2*power
            cur = offsets(origin,width,step,power)
            phase = 1+(power-origin-1)%step
            new_origin = origin+width+1
            shifted = 1+(phase-(width+1)-1)%step
            nxt = list(range(shifted,width+3,step))
            actual = [power*c-new_origin for c in range(
                first_odd_after(new_origin//power),(new_origin+width+2)//power+1,2)]
            assert nxt==actual
            if depth==1 and p>next_z:
                next_struck.update(new_origin+j for j in nxt)
            for j in cur:
                n=origin+j
                op.verify_wave_shear_carrier(720,*divmod(n,720),power,n//power,0,ops)
            if depth==2:
                assert len(cur)<=1
                for j in cur:
                    n=origin+j
                    u=n//power
                    before=p*u
                    assert before<origin and n-before==p*(p-1)*u
                    if on_carrier(n):
                        square_rows.add(n)
            if s==97 and p==11:
                example[str(depth)]={"stride":step,"phase_now":phase,"phase_next":shifted,
                    "current":[[origin+j,(origin+j)//power] for j in cur],
                    "next":[[new_origin+j,(new_origin+j)//power] for j in nxt]}
            phase_checks+=1
            power*=p
            depth+=1

        # Three sorted factors. A fixed pair p,q offers at most one odd r.
        for q in primes[i:bisect_right(primes,isqrt(top//p))]:
            pq=p*q
            assert pq>s
            r=first_odd_after(origin//pq)
            if r<q or pq*r>top:
                continue
            n=pq*r
            assert n+2*pq>top
            offer_count+=1
            if r%12 in rail_offers:
                rail_offers[r%12]+=1
            if on_carrier(n):
                offers.add(n)
                # Since top < (z+1)^4, a surviving r cannot split into two factors >z.
                key="cube" if p==r else ("p2q" if p==q or q==r else "pqr")
                assert n not in classes[key]
                classes[key].add(n)
                op.verify_wave_shear_carrier(720,*divmod(n,720),pq,r,0,ops)

    comp = set.union(*classes.values())
    assert len(comp)==sum(map(len,classes.values())) and comp<=T
    assert square_rows==classes["p2q"]|classes["cube"]
    triples=classes["pqr"]|square_rows
    assert triples==offers
    # This budget charges all unfiltered triple offers, including composites
    # of the last cofactor, before reading the primality of any destination.
    floor=len(T)-len(classes["pq"])-offer_count
    rail_floor=len(T)-len(classes["pq"])-sum(rail_offers.values())
    assert floor<=rail_floor<=len(T-comp)
    next_head = sources[:bisect_right(sources,next_z)]
    left=(s+1)**2
    next_T = {n for n in range(first_odd_after(left),(s+2)**2,2)
              if all(op.b_pulse_z(q,n)==0 for q in next_head)}
    # A prime that just entered at the square-root cutoff has precisely one
    # odd multiple inside the new shell; the square itself is its left edge.
    birth = None
    if s+1 in sources:
        p=s+1
        n=p*(p+2)
        assert n==(s+2)**2-1 and offsets(left,2*p,2*p,p)==[2*p]
        op.verify_wave_shear_carrier(720,*divmod(n,720),p,p+2,0,ops)
        next_struck.add(n)
        birth=n
    rail={str(a):[sum(n%12==a for n in group) for group in (T,*classes.values(),T-comp)] for a in RAILS}
    record={"S":s,"head_cut":z,"T":len(T),**{k:len(v) for k,v in classes.items()},
            "triple_offers_before_last_factor_test":offer_count,"offers_on_head_carrier":len(offers),
            "odd_triple_offers_by_last_cofactor_prime_rail":{str(a):v for a,v in rail_offers.items()},
            "four_rail_lower_bound":rail_floor,"transported_next_prime_count":len(next_T-next_struck),
            "new_cutoff_source_hit":birth,"new_prefix_prime":next_z if next_z>z and next_z in sources else None,
            "source_only_lower_bound":floor,"prime_count":len(T-comp),"largest_cofactor_read":max_read,
            "odd_prime_rail_T_pq_pqr_p2q_cube_clear":rail,"phase_checks":phase_checks}
    if example:
        record["p11_depth_profiles"]=example
    return T,T-comp,next_T-next_struck,record


def main():
    ops=op.NativeOperatorReceipts()
    shells=sorted(set(range(25,513))|{1000,2000,5000,10000})
    sources=op.generate_primes_pure_pulse(max(shells)+1,ops)
    slots,_=op.build_wave0_coprime_slots(720,ops)
    @lru_cache(None)
    def earlier_prime(u):
        return bool(op.tdm_endpoint_pulse(isqrt(u),u,sources,ops))
    results=[]
    for s in shells:
        T,clear,next_clear,row=predictor(s,sources,earlier_prime,ops)
        # Independent post-prediction validation on this shell's physical raster.
        actual,owner,_=op.generate_tz4_wave_raster(s,sources,slots,ops)
        assert set(actual)==T and clear=={n for n in actual if not owner[n]}
        nx,nx_hits,_=op.generate_tz4_wave_raster(s+1,sources,slots,ops)
        assert next_clear=={n for n in nx if not nx_hits[n]}
        checked={"pq":0,"pqr":0,"p2q":0,"cube":0}
        for n in T-clear:
            u=n
            factors=[]
            for p in owner[n]:
                while op.b_pulse_z(p,u):
                    u//=p
                    factors.append(p)
            if u>1:
                factors.append(u)
            assert len(factors) in (2,3)
            key="pq" if len(factors)==2 else {1:"cube",2:"p2q",3:"pqr"}[len(set(factors))]
            checked[key]+=1
        assert all(row[k]==total for k,total in checked.items())
        assert row["source_only_lower_bound"]<=len(clear)
        assert {n%12 for n in T}<=set(RAILS) and sum(v[-1] for v in row["odd_prime_rail_T_pq_pqr_p2q_cube_clear"].values())==len(clear)
        results.append(row)
    canonical=json.dumps(results,sort_keys=True,separators=(",",":")).encode()
    receipt={"all_checks_ok":True,"tier":"C","results":results,"results_sha256":hashlib.sha256(canonical).hexdigest(),
             "source_sha256":hashlib.sha256(W3.read_bytes()).hexdigest(),
             "native_operator_receipts":{k:v for k,v in ops.to_dict().items() if v>0}}
    out=HERE/"receipt_prime_newton_shift.json"
    out.write_text(json.dumps(receipt,sort_keys=True,separators=(",",":"))+"\n")
    print(receipt["results_sha256"],hashlib.sha256(out.read_bytes()).hexdigest())


if __name__=="__main__":
    main()
