#!/usr/bin/env python3
"""Regression tests for exact primorial placement, quotient-wave clocks and first-incidence phase study."""
import importlib.util
import math
from pathlib import Path

ROOT=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('pwg', ROOT/'5UP_Primorial_Wave_Gap_Phase_Research_v1.py')
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)

def test_wheels():
    assert [m.wheel(W)[2] for W in m.STAGES]==[8,48,480,5760]
    for W in (30,210,2310):
        for g in (6,34,210,420,630):
            for a in (1,W-1,W//2-1):
                assert m.open_interior(W,a,g)==sum(math.gcd(a+j,W)==1 for j in range(1,g)),(W,a,g)
    assert m.open_interior(210,1,210)==47
    print('PASS wheel-prefix exact open interval and W210 47-slot boundary')

def test_wave_clock():
    p,g,W=1327,34,210
    k,a=divmod(p,W)
    assert math.gcd(a,W)==math.gcd(a+g,W)==1
    for q in (11,13,17):
        inv=pow(W,-1,q)
        for off in range(0,g+1):
            j=(-((a+off)*inv))%q
            assert (p+off)%q==0 if k%q==j else (p+off)%q!=0
            for t in range(0,q+1):
                assert (W*t+a+off)%q == (W*(t+q)+a+off)%q
    print('PASS source q wavelength q primorial waves and Euclidean phase')

def test_stage_lift():
    for p,g in ((1327,34),(101412319996363309069,1854)):
        for W in (30,210,2310,30030):
            a=p%W
            q1,q2=m.smallest_primes_after_stage(W)
            if p<=q2*q2:continue
            info=m.next_wave_audit(p,g,W)
            if info is None:continue
            newW=W*q1*q2
            old=m.open_interior(W,a,g)
            new=sum(math.gcd(p+j,newW)==1 for j in range(1,g))
            assert old-info['new_q_placements']==new, (p,g,W,old,new,info)
    info=m.next_wave_audit(101412319996363309069,1854,210)
    assert (info['W_open_interior'],info['new_q_placements'],info['remaining_after_two_q'])==(421,67,354)
    print('PASS exact two-prime stage lift W->W*q1*q2 without polynomial expansion')

def test_powers():
    assert m.numerical_anchor_period(210,7,2)==7
    assert m.numerical_anchor_period(7560,7,2)==7
    assert m.numerical_anchor_period(210*210,7,2)==1
    assert m.numerical_anchor_period(210,2,2)==2
    assert m.numerical_anchor_period(7560,2,2)==1
    for A in (210,7560,44100):
        for q in (2,3,5,7,11):
            for e in (1,2,3):
                m0=q**e; P=m.numerical_anchor_period(A,q,e)
                assert (A*P)%m0==0
                assert all((A*t)%m0!=0 for t in range(1,P)), (A,q,e,P)
    print('PASS source-power minimal universal phase-return periods')

def test_anchoring():
    p=101412319996363309069
    r=m.phase_record(p,1854,210)
    assert (r['left_residue_a'],r['start_signed_from_anchor'],r['open_W_interior'])==(199,-11,421)
    assert r['middle_anchor_distance']==76
    print('PASS 85th gap anchor and precise primorial wave placement')

def test_data_and_model_rank():
    vals=m.read_dataset(ROOT/'v08_gate1_w210_all_gaps.csv')
    assert len(vals)==94 and (34,1327) in vals
    good=[m.phase_record(p,g,210) for g,p in vals]
    assert len([v for v in good if v])==94
    r=m.summarize_phase(good)[0]
    assert round(r['mean_phase_favorability'],4)==0.5765
    print('PASS 94 archived first-incidence widths and deterministic phase-rank replay')

def test_independent_controls():
    ps=m.v1_prime_generator(ROOT)(20000)
    def isprime(n):
        if n<2:return False
        return all(n%d for d in range(2,math.isqrt(n)+1))
    assert ps==[n for n in range(2,20001) if isprime(n)]
    ctrl=m.control_study(ps,(30,210),min_later=3,max_controls=25)
    assert ctrl and all(0<=r['first_vs_later_open_percentile']<=1 for r in ctrl)
    print('PASS original P(n+1) prime generator vs independent oracle and same-width controls')

if __name__=='__main__':
    for fun in (test_wheels,test_wave_clock,test_stage_lift,test_powers,test_anchoring,test_data_and_model_rank,test_independent_controls): fun()
    print('ALL SEVEN PRIMORIAL-WAVE RESEARCH TEST FAMILIES PASSED')
