"""Rebuild every physical row and both pronic tests. Only the list of targets is input."""
from fractions import Fraction as F
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path

from extremis import carrier,extend_bank,harmonic,lower,marks,models,pulse,root3

HERE = Path(__file__).resolve().parent
SURVEY = HERE.parent/'v3_35B_Goldbach_Excess_Survey2_Lab/receipt_gb_excess_survey2.json'
FLOOR = 223093290
SUP = F(2430,2057)
SCALE = 1_000_000_000_000_000_000


def reject(s):
    raise ValueError(s)


def digest(v):
    return sha256(f'{v.numerator:x}/{v.denominator:x}'.encode()).hexdigest()


def scaled(v):
    return (v.numerator*SCALE)//v.denominator


def match(v,places):
    return v.numerator*int('1'+'0'*len(places.split('.')[1]))//v.denominator == int(places.replace('.',''))


def check(e,bank,rungs,row):
    c = root3(e)
    head = tuple(p for p in bank if p<=c)
    late = [p for p in bank if c<p<=isqrt(e)]
    p0 = late[0]
    s,hits,nr,hist,examples = carrier(e,head,p0,late)
    qs,div = list(nr),[q for q in late if pulse(e,q)]
    assert len(div)<=2 and s>2
    d = len(hits)
    h0,h = harmonic(qs,rungs)
    left = len(lower(head,p0)[0])
    total = sum(nr.values())
    linear = sum(q*n for q,n in nr.items())
    pair = sum(q*n*(n-1) for q,n in nr.items())
    assert hist[0]-d > 0
    mur = {0:'A1',6:'A1',2:'A2',10:'A2',4:'A3',8:'A3'}[e%12]
    base = dict(E=e,C3=c,p0=p0,P2=p0*p0,sq=isqrt(e),s=s,P_card=left,Q_card=len(qs),Qdiv=div,
                MUR=mur,D=d,sum_nr=total,sum_qnr=linear,T=pair,sum_qnr2=linear+pair)
    assert all(row[k]==v for k,v in base.items()),e
    assert all(hist[i]==row['exp1_linear_zero']['L4_dual_incidence'][k]
               for i,k in enumerate(['m0_cnt','m1_cnt','m2_gpf_dbl_cnt']))
    ss = s*s
    actual_l,actual_p = F(linear,ss),F(pair,ss)
    tilt,max_weight,m3,raw,m1 = models(e,head,p0,s,qs)
    const = SUP*len(qs)/s
    a,b = row['exp1_linear_zero'],row['exp2_pair_and_alpha0']
    exact = dict(H=h0,h_pronic=h,linear_zero=actual_l,pair_zero=actual_p,L2_F28_pade=tilt,
                 L2_const=const,M3_cof_pade=m3,pair0_M3_raw=raw/ss,
                 alpha0_actual_h=h*F(linear+pair,(s-d)*(s-d)))
    for k,v in exact.items():
        src = (row if k in row else a if k in a else b)[k]
        assert digest(v)==src['sha256'] and match(v,src['dec']), (k,e)
    budget = s*(s-1)*(2*F(total,s)-h0) + ss*(1-h-F(d,s))*(1-h-F(d,s))/h - (linear-2*total+s*h0)
    assert budget>0 and match(m1/budget,row['exp4_ablation']['off2_M1b_over_pronic_budget'])
    out = dict(base,hits=hits,incidence=hist,addresses=examples,
               sha={k:digest(v) for k,v in exact.items()},f28_max=str(max_weight),
               off_raw_contains=pair<=raw,off_m1_budget=m1<budget,off_m1_ratio=scaled(m1/budget))
    for name,lc,pc in [('C1',const,F(11,10)*m3/ss),('all',F(11,10)*const,F(5,4)*m3/ss)]:
        product = h*(lc+pc)
        used = product*F(ss,(s-d)*(s-d))
        safe = product*F(ss,(s-2)*(s-2))
        assert product <= used <= safe
        if name=='all' or e>FLOOR:
            assert used <= (F(3685,10000) if name=='C1' else F(5211,10000))
            assert safe <= (F(36887,100000) if name=='C1' else F(53159,100000))
        contains = actual_l <= lc and actual_p <= pc
        if name == 'C1':
            assert match(used,b['a0_envC1_h']) and contains==b['env_C1_contained']
        out[name] = dict(o1=actual_l<=lc,o2=actual_p<=pc,strict=safe<1,passes=contains and safe<1,
                         actual_D=scaled(used),cap_D2=scaled(safe),product=scaled(product),
                         actual_sha=digest(used),cap_sha=digest(safe))
    return out


def main():
    assert __debug__
    data = json.loads(SURVEY.read_bytes(),parse_float=reject,parse_constant=reject)
    targets = sorted((r['E'] for r in data['rows']))
    assert len(set(targets))==len(targets)==72 and all(e>=50 and not e%2 for e in targets)
    bank = extend_bank(isqrt(max(targets)))
    rungs = marks(bank)
    rows = [check(r['E'],bank,rungs,r) for r in data['rows']]
    past = [r for r in rows if r['E']>FLOOR]
    other = [r for r in past if r['MUR']!='A1']
    witnesses = sorted(r['E'] for r in rows if r['D']==2)
    assert witnesses == [250297508,493896118,1015530248]
    report = dict(tight=witnesses,past=len(past),D_bound=sum(r['D']<=2 for r in rows),
                  off_raw_misses=sum(not r['off_raw_contains'] for r in past),
                  off_M1_pass=sum(r['off_m1_budget'] for r in other),A2A3=len(other))
    assert (len(past),len(other),report['off_raw_misses'],report['off_M1_pass'])==(60,39,46,0)
    for name,group in [('C1',past),('all',rows)]:
        assert all(r[name]['passes'] for r in group)
        report[name] = {k:max([r[name][k],r['E']] for r in group) for k in ('actual_D','cap_D2','product')}
        report[name]['pass_count'] = len(group)
    audit = dict(extremisCarrierV=len(rows),armRightCount=sum(r['Q_card'] for r in rows),
                 pairFactorQ_steps=sum(r['p0']//2 for r in rows),
                 ext03AlphaHi=sum(r['Q_card'] for r in rows),pronicHarmonicUpper=len(rows),
                 extremisDivisorHits=sum(r['D'] for r in rows),bank_end=bank[-1])
    result = dict(mission='P3-GB-V335C-ALPHAZERO-BOUNDS',all_checks_ok=True,
                  native_operator_receipts=audit,source_sha256=sha256(SURVEY.read_bytes()).hexdigest(),
                  ratio_floor_scale=SCALE,coordinates=['wave30','slot30','x','q','u','remainder'],
                  summary=report,rows=rows)
    print(json.dumps(result,sort_keys=True,indent=2))


if __name__=='__main__':
    main()
