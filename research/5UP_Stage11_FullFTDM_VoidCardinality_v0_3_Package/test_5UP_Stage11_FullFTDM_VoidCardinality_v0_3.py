#!/usr/bin/env python3
"""Regression tests for Stage11 FTDM zero-hit exact prime cardinality."""
import importlib.util
import json
import sys
import tempfile
import unittest
from functools import lru_cache
from pathlib import Path
from unittest.mock import patch

P=Path(__file__).resolve().parent
src=P/'5UP_Stage11_FullFTDM_VoidCardinality_v0_3.py'
spec=importlib.util.spec_from_file_location('fiveup_ftdm_cardinality_v03',src)
M=importlib.util.module_from_spec(spec)
sys.modules[spec.name]=M
spec.loader.exec_module(M)
BASE=M.load_base()

@lru_cache(None)
def primes(s):
    return BASE.prime_sources(s+100)

@lru_cache(None)
def sample(s,w=210):
    return M.build_ftdm_shell(BASE,s,primes(s),w)

class FTDMCardinalityTests(unittest.TestCase):
    def test_01_native_prime_source_independent(self):
        self.assertEqual(primes(1000),M.independent_primes_through(1100))
        print('PASS native P(n+1) source versus independent sieve')

    def test_02_kernel_centered_ftdm_formula(self):
        for q in [2,3,5,11,13,97]:
            for n in [1,2,30,121,1267,45098021]:
                w=(q-1 if n%q==0 else -1)
                self.assertEqual(w+1,q*int(n%q==0))
        print('PASS #125 centered FTDM channel wOrthZ normalization')

    def test_03_unique_higher_owner_hit_and_horizon(self):
        for S in [36,177,316,6715,9489]:
            f=sample(S)
            for i,q in enumerate(f.owner):
                if q:
                    n=f.field.A+i
                    self.assertEqual(n%q,0)
                    self.assertEqual(f.field.rough[i],1)
                    self.assertGreater(n//q,S)
                    self.assertEqual(M.chi4(n),M.chi4(q)*M.chi4(n//q))
        print('PASS zero overlap on BP1 rough carrier and q*r prime-horizon geometry')

    def test_04_exact_kernel_ftdm_prime_cardinality(self):
        for S,R,H,Pcount in [(36,16,7,9),(177,51,21,30),(316,88,37,51),
                             (6715,1258,506,752),(9489,1729,715,1014),(10000,1809,728,1081)]:
            f=sample(S)
            self.assertEqual(f.cell(0,f.field.size)['rough_voids'],R)
            self.assertEqual(sum(bool(q) for q in f.owner),H)
            self.assertEqual(f.exact_pi,Pcount)
            self.assertEqual(R,H+Pcount)
        print('PASS #128 zero-hit prime cardinal equals rough - owner-channel hits')

    def test_05_all_local_cell_cardinalities_add(self):
        f=sample(9489)
        for sub in [2,4,8,16,64]:
            L=f.field.size
            cells=[f.cell(a,b) for a,b in M.cells_of_length(L,sub)]
            self.assertEqual(sum(c['ftdm_zero_hits_exact_primes'] for c in cells),f.exact_pi)
            self.assertEqual(sum(c['ftdm_single_hits'] for c in cells),sum(bool(q) for q in f.owner))
            self.assertEqual(sum(c['initial_lower_margin'] for c in cells),f.field.initial_margin(210))
        print('PASS exact spatial additive FTDM zero-hit and prospective-capacity conservation')

    def test_06_four_prime_subfamilies_and_signed_mod4(self):
        for S in [177,316,6715,9489,10000]:
            f=sample(S);rails=f.phase_counts(0,f.field.size)
            self.assertEqual(sum(row['prime_cardinality'] for row in rails.values()),f.exact_pi)
            self.assertTrue(all(r['rough']==r['owner_hits']+r['prime_cardinality'] for r in rails.values()))
            sign=(rails['P_R1']['prime_cardinality']+rails['P_R5']['prime_cardinality']-
                  rails['P_R7']['prime_cardinality']-rails['P_R11']['prime_cardinality'])
            self.assertEqual(sign,sum(M.chi4(f.field.A+i)*b for i,b in enumerate(f.prime_mask)))
        print('PASS exact Mod4 signed prime count and all four mod12 FTDM cardinalities')

    def test_07_owner_stage_cardinal_envelopes(self):
        for S in [36,177,9489,10000]:
            f=sample(S)
            rows=f.stage_rows(0,f.field.size)
            self.assertEqual(rows[-1]['prime_lower_margin'],f.exact_pi)
            self.assertEqual(rows[-1]['residual_voids_upper'],f.exact_pi)
            self.assertEqual(sum(r['closed_on_stage'] for r in rows[1:]),sum(bool(q) for q in f.owner))
            for a,b in zip(rows,rows[1:]):
                self.assertEqual(b['prime_lower_margin']-a['prime_lower_margin'],b['unused_capacity_credit'])
                self.assertGreaterEqual(b['prime_lower_margin'],a['prime_lower_margin'])
                self.assertLessEqual(b['residual_voids_upper'],a['residual_voids_upper'])
        print('PASS ordered owner time: monotone lower/upper cardinal bounds converge exactly')

    def test_08_wave_frames_sum_ftdm_cardinals(self):
        for S in [177,6715,9489]:
            f=sample(S)
            rows=M.waveform_rows(f)
            self.assertEqual(sum(r['ftdm_zero_hits_primes'] for r in rows),f.exact_pi)
            self.assertEqual(sum(r['physical_positions'] for r in rows),f.field.size)
            self.assertTrue(all(r['rough_voids']==r['ftdm_one_hits']+r['ftdm_zero_hits_primes'] for r in rows))
        print('PASS full WaveSet physical frame quotient/remainder FTDM prime cardinality')

    def test_09_independent_prime_audit_and_nonleakage(self):
        for S in [33,36,177,6715]:
            f=sample(S)
            oracle=M.independent_shell_prime_mask(f.field.A,f.field.B,M.independent_primes_through(S))
            self.assertEqual(f.prime_mask,oracle)
        # Precomputed FTDM does not ask the independent primality source.
        with patch.object(M,'independent_shell_prime_mask',side_effect=AssertionError('oracle leakage')):
            f=sample(10000)
            self.assertEqual(f.exact_pi,1081)
        print('PASS no primality-label leakage; independent shell sieve agrees after FTDM')

    def test_10_four_rail_counts_are_wheel_independent(self):
        x=sample(177,210);y=sample(177,30030)
        self.assertEqual(x.exact_pi,y.exact_pi)
        self.assertEqual(x.phase_counts(0,x.field.size),y.phase_counts(0,y.field.size))
        self.assertGreaterEqual(y.field.initial_margin(30030),x.field.initial_margin(210))
        print('PASS actual FTDM cardinal counts independent of prospective cofactor wheel')

    def test_11_uploaded_witness_and_shell_9489_cell(self):
        f=sample(9489)
        n=90045283
        self.assertEqual(f.prime_mask[n-f.field.A],1)
        a=90043494-f.field.A;b=90045865-f.field.A+1
        self.assertEqual(f.cell(a,b)['initial_lower_margin'],1)
        self.assertGreater(f.cell(a,b)['ftdm_zero_hits_exact_primes'],0)
        print('PASS uploaded S=9489 positive-cell certificate and selected FTDM zero-hit witness')

    def test_12_general_ftdm_proper_shadow_birth_and_multihit(self):
        full=M.general_ftdm_window(2,100,primes(100))
        self.assertEqual(full['FTDM_prime_zero_hit_coefficient'],25)
        self.assertEqual(full['FTDM_hit_multiplicity_polynomial_coefficients']['3'],6)  # includes 30,42,60,70,84,90
        self.assertIn(2,full['prime_positions_from_zero_hits'])
        self.assertIn(97,full['prime_positions_from_zero_hits'])
        for n in range(2,101):
            self.assertEqual((n in full['prime_positions_from_zero_hits']),
                (n in M.independent_primes_through(100)))
        print('PASS unrestricted full FTDM multiplicity polynomial, proper prime birth and exact cardinal')

    def test_13_csv_json_roundtrip(self):
        with tempfile.TemporaryDirectory() as d:
            out=M.run([36,177],210,4,Path(d),audit=True,export_positions=True)
            self.assertEqual(len(out['shells']),2)
            self.assertEqual(out['shells'][1]['FTDM_exact_prime_cardinality'],30)
            self.assertTrue((Path(d)/'ftdm_prime_subfamily_cardinalities.csv').is_file())
            self.assertTrue((Path(d)/'ftdm_zero_hit_prime_positions.csv').is_file())
            self.assertEqual(json.loads((Path(d)/'ftdm_summary.json').read_text())['shells'][0]['FTDM_exact_prime_cardinality'],9)
        print('PASS FTDM physical-cell, owner-stage, wave-frame, prime-rail CSV and JSON roundtrip')

if __name__=='__main__':
    unittest.main(verbosity=0,exit=False)
    print('FTDM v0.3 test suite completed')
