#!/usr/bin/env python3
"""Finite independent controls for the proposed generator-first reconciliation.
No target prime labels in generate(); direct trial reference is post-open only.
No claims of all-scale complexity or Lean elaboration.
"""
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile
from json import dumps
from math import prod, isqrt

ROOT = Path(__file__).resolve().parent
import sys
BUNDLE = Path(sys.argv[1]).resolve() if len(sys.argv)>1 else ROOT.parent / 'Saito_v33_Companion_Resources_Bundle(1).zip'
EXPECTED = '3e23948cefcc653179710752978f546750f245160cbf66cfde95c2482c6a7285'

def source_filter(bank, x):
    return all(x % p for p in bank)

def generate(bank, B, U):
    # Exact proper-owner phase strikes. Bank completeness is an inductive invariant.
    assert 2 <= B <= U < (B+1)**2
    owner = {}
    for q in bank:
        if q*q > U:
            break
        for x in range(max(q*q, ((B+1+q-1)//q)*q), U+1, q):
            if x not in owner:
                owner[x] = q
    new = tuple(x for x in range(B+1,U+1) if x not in owner)
    return tuple(bank)+new, owner

def trial_prime(x):
    return x>=2 and all(x%d for d in range(2,isqrt(x)+1))

def verify_extension(bank, B, U):
    nxt, owners = generate(bank,B,U)
    ref = tuple(x for x in range(2,U+1) if trial_prime(x))
    assert nxt == ref
    assert len(nxt)-len(bank)+len(owners) == U-B
    for x,q in owners.items():
        assert q*q <= x and x % q == 0
        assert all(x % p for p in bank if p < q)
    return nxt, owners

def run():
    custody = {'companion_verified':False}
    if BUNDLE.exists():
        assert sha256(BUNDLE.read_bytes()).hexdigest()==EXPECTED
        with ZipFile(BUNDLE) as z:
            manifest = z.read('MANIFEST_SHA256.txt').decode().splitlines()
            records=[s.split(None,1) for s in manifest if s.strip()]
            assert len(records)==96
            for digest,name in records:
                assert sha256(z.read(name.strip().lstrip('*'))).hexdigest()==digest
            nlean=sum(x.endswith('.lean') for x in z.namelist())
            assert nlean==76
        custody={'companion_verified':True,'sha256':EXPECTED,'payload_hashes':len(records),'lean_sources':nlean}
    H=(2,); W=2; B=(2,); stages=[]; total_positions=0
    while W <= 30030:
        # Source head and physical bank are deliberately separate.
        q=next(x for x in range(2,W+2) if source_filter(H,x))
        assert trial_prime(q) and q<=W+1
        if W>2: assert q<W and q in B
        raw={a for a in range(W) if source_filter(H,a)}
        target=q*W
        replicated={j*W+a for a in raw for j in range(q)}
        strikes={x for x in replicated if x%q==0}
        assert strikes=={q*a for a in raw}
        raw_next=replicated-strikes
        assert raw_next=={a for a in range(target) if source_filter(H+(q,),a)}
        assert len(raw_next)==(q-1)*len(raw)
        assert q in strikes and trial_prime(q)
        if W == 30030: break # explicit finite stage budget
        new,owners=verify_extension(B,W,target)
        stages.append({'W':W,'head':list(H),'bank_count':len(B),'bank_max':B[-1],'q':q,'next_W':target,'next_raw_coset_count':len(raw_next),'next_bank_count':len(new),'new_composite_count':len(owners),'new_prime_count':len(new)-len(B),'target_below_safe_square_frontier':target<(W+1)**2})
        total_positions+=target-W
        H+=(q,);W=target;B=new
    # Independent bank extension from the actual 210-stage bank.
    B210=tuple(x for x in B if x<=210)
    assert len(B210)==46 and B210[-1]==199
    r=next(x for x in range(211, 211+10) if source_filter(B210,x))
    assert r==211
    Bbig,owners=verify_extension(B210,210,r*r-1)
    assert len(Bbig)==4627 and list(Bbig[46:50])==[211,223,227,229]
    assert source_filter(B210,r*r) and not trial_prime(r*r)
    assert 121%11==0 and 121 in {a for a in range(210) if source_filter((2,3,5,7),a)} and 121 not in B210
    assert 7 not in {a for a in range(210) if source_filter((2,3,5,7),a)} and 7 in B210
    # Factorial receiver: finite controls use small n; theorem is independent of sampling.
    from math import factorial
    factorial_cases=0
    for A in range(2,9):
        for d in range(A):
            F=factorial(2*A+d-1)
            assert F%A==0
            j=F//A+1
            for a in range(A):
                h=A+d+a; x=j*A+d+a
                assert x==F+h and x%h==0 and 1<h<x
                factorial_cases+=1
    return {'custody':custody,'classification':'FINITE_CERTIFICATE','stages':stages,'stage_positions_checked':total_positions,'bank210':{'count':len(B210),'max':B210[-1],'next_unknown_prime':r,'safe_endpoint':r*r-1,'extended_bank_count':len(Bbig),'extended_bank_max':Bbig[-1],'P47_to_P50':list(Bbig[46:50]),'P46_primorial':str(prod(B210)),'P50_primorial':str(prod(Bbig[:50])),'P46_primorial_digits':len(str(prod(B210))),'P50_primorial_digits':len(str(prod(Bbig[:50]))),'first_uncovered_square':r*r,'extension_positions_checked':r*r-1-210},'negative_controls':{'raw_coset_composite_121':True,'raw_strike_prime_self_7':True,'first_uncovered_square_44521':True},'factorial_dead_wave_slot_controls':factorial_cases,'reference_discrepancies':0,'lean_compiled':False,'uniform_rank_persistence_proved':False}

if __name__=='__main__':
    (ROOT/'GENERATOR_RECONCILIATION_RECEIPT.json').write_text(dumps(run(),indent=2)+'\n',encoding='utf-8')
