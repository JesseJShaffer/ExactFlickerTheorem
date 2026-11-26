#!/usr/bin/env python3
"""Tests for generalized dual-shadow FTDM capacity. No unproved all-S assertion."""
import importlib.util, unittest, math, sys
from pathlib import Path
ROOT=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('fiveup_stage11_v04',ROOT/'5UP_Stage11_DualClock_FTDM_Capacity_v0_4.py')
v=importlib.util.module_from_spec(spec);sys.modules[spec.name]=v;spec.loader.exec_module(v)

class DualClockTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.base=v.load_base();cls.ps=cls.base.prime_sources(50100)
        cls.rows10561=v.analyze(10561,(210,2310,30030,510510),8,64,cls.ps)
        cls.rows15000=v.analyze(15000,(210,2310,30030,510510),8,64,cls.ps)
        cls.rows50000=v.analyze(50000,(210,2310,30030,510510),8,64,cls.ps)
        cls.ghost15000=v.cofactor_ghost_ledger(15000,210,cls.ps)
        cls.ghost50000=v.cofactor_ghost_ledger(50000,210,cls.ps)

    def test_01_fixed_eight_carrier_nogo_at_10561(self):
        a=self.rows10561[0];self.assertEqual(a['global_margin'],-84)
        self.assertEqual(a['rail_margins'],{'P_R1':-12,'P_R5':-19,'P_R7':-13,'P_R11':-40})
        self.assertFalse(a['levels'][0]['positive_carriers']);self.assertFalse(a['levels'][1]['positive_carriers'])
        self.assertEqual(a['levels'][1]['best_rail_margin'],0)
        print('PASS fixed eight-carrier W210 positivity is FALSE at S=10561')

    def test_02_quarter_shell_recovery(self):
        a=self.rows10561[0]
        self.assertEqual(a['certificate']['depth'],2)
        self.assertEqual(a['certificate']['rail'],7)
        self.assertEqual(a['certificate']['margin'],5)
        print('PASS quarter-shell P_R7 +5 recovers first eight-carrier blockage')

    def test_03_wheel_refinement_10561(self):
        a=self.rows10561
        self.assertEqual([r['global_margin'] for r in a],[-84,91,228,323])
        self.assertEqual(a[1]['certificate']['depth'],0)
        print('PASS W210 -> W2310 lifts global margin -84 -> +91')

    def test_04_15000_eight_no_go_and_rescue(self):
        a=self.rows15000
        self.assertEqual(a[0]['global_margin'],-149)
        self.assertEqual(a[0]['rail_margins'],{'P_R1':-66,'P_R5':-19,'P_R7':-19,'P_R11':-45})
        self.assertFalse(a[0]['levels'][1]['positive_carriers'])
        self.assertEqual((a[0]['certificate']['depth'],a[0]['certificate']['margin']),(2,3))
        self.assertEqual(a[1]['global_margin'],89)
        print('PASS S15000 eight-carrier obstruction with spatial and wheel recovery')

    def test_05_ghost_partition_15000(self):
        g=self.ghost15000
        self.assertEqual((g['prospective'],g['actual_owner_hits'],g['ghosts']),(2762,1028,1734))
        self.assertEqual((g['Rz'],g['exact_prime_count_from_dual_screen']),(2613,1585))
        self.assertEqual(sum(g['ghost_by_lpf'].values()),g['ghosts'])
        print('PASS exact prospective = owner-hit + early-shadow ghost partition S15000')

    def test_06_ghost_partition_50000(self):
        g=self.ghost50000
        self.assertEqual((g['prospective'],g['actual_owner_hits'],g['ghosts']),(9278,3191,6087))
        self.assertEqual((g['Rz'],g['exact_prime_count_from_dual_screen']),(7796,4605))
        print('PASS ghost partition reconciles FTDM prime cardinality S50000')

    def test_07_wheel_one_prime_release_matches_lpf_ghost(self):
        for S,rows,g in ((15000,self.rows15000,self.ghost15000),(50000,self.rows50000,self.ghost50000)):
            mg=[x['global_margin'] for x in rows]
            for p,i in ((11,0),(13,1),(17,2)):
                self.assertEqual(mg[i+1]-mg[i],g['ghost_by_lpf'][p],(S,p))
        print('PASS three source-specific wheel credits exactly equal cofactor ghost LPFs 11,13,17')

    def test_08_monotonic_refinement_and_additivity(self):
        for rows in (self.rows10561,self.rows15000,self.rows50000):
            values=[r['global_margin'] for r in rows]
            self.assertEqual(values,sorted(values))
            for r in rows:self.assertEqual(r['global_margin'],sum(r['rail_margins'].values()))
        print('PASS wheel refinement nonnegative and rail additivity')

    def test_09_adaptive_inconclusive_guard(self):
        a=v.analyze(10561,(210,),1,64,self.ps)[0]
        self.assertIsNone(a['certificate'])
        self.assertEqual(len(a['levels']),2)
        print('PASS depth-limited W210 returns INCONCLUSIVE rather than a fabricated certificate')

    def test_10_ghost_sieve_is_not_oracle_in_prospective_budget(self):
        # Re-check selected nonprime cofactors with a fully independent trial-factor oracle.
        g=self.ghost15000
        self.assertGreater(g['ghost_by_lpf'][11],0)
        self.assertGreater(g['ghost_by_lpf'][13],0)
        S=15000;z=self.base.icbrt((S+1)**2-1)
        self.assertLess((S+1)**2//(z+1), (z+1)**2)
        ps=self.ps
        def trialprime(n):return n>=2 and all(n%d for d in range(2,math.isqrt(n)+1))
        for n in [S+1,S+3,S+11,S+20,15101,15401,16001,20011,35011,370021]:
            if n<=S or n> ((S+1)**2-1)//next(q for q in ps if q>z):continue
            factor=next((q for q in ps if q<=z and n%q==0),None)
            self.assertEqual(factor is None,trialprime(n),n)
        print('PASS cofactor cube horizon + independent trial-factor spot checks')

    def test_11_no_prime_label_queries_in_margin(self):
        import inspect
        src=inspect.getsource(v.analyze)+inspect.getsource(v.margin_rail_prefixes)
        self.assertNotIn('is_prime(',src)
        self.assertNotIn('Nat.Prime',src)
        print('PASS initial margin and selection use no candidate prime-label oracle')

    def test_12_50000_wheel_recovers_full_shell(self):
        a=self.rows50000
        self.assertEqual([r['global_margin'] for r in a],[-1482,-613,84,491])
        self.assertEqual([r['certificate']['depth'] for r in a],[4,3,0,0])
        print('PASS S50000 W30030 positive global while W210 needs four levels')

    def test_13_first_post_10000_failure(self):
        # Cross-check the precise frontier using the preceding v0.3a auditor.
        sp=importlib.util.spec_from_file_location('v03a_sweep_test',ROOT/'5UP_Stage11_FTDM_RailHalfShell_Sweep_v0_3a.py')
        sw=importlib.util.module_from_spec(sp);sys.modules[sp.name]=sw;sp.loader.exec_module(sw)
        for S in range(10001,10561):
            row,_=sw.raw_shell_rail_certificate(S,210,self.ps,1)
            self.assertIsNotNone(row['depth'],S)
        row,_=sw.raw_shell_rail_certificate(10561,210,self.ps,1)
        self.assertIsNone(row['depth'])
        print('PASS first eight-carrier failure after S=10000 is exactly S=10561')

    def test_14_completed_ftdm_cardinal_crosscheck(self):
        # Validation only; no such full FTDM mask participates in margin selection.
        sp=importlib.util.spec_from_file_location('v03_ftdm_test',ROOT/'5UP_Stage11_FullFTDM_VoidCardinality_v0_3.py')
        ft=importlib.util.module_from_spec(sp);sys.modules[sp.name]=ft;sp.loader.exec_module(ft)
        mask=ft.build_ftdm_shell(self.base,15000,self.ps,210)
        self.assertEqual(mask.prime_mask.count(1),1585)
        self.assertEqual(mask.rough_prime_count if hasattr(mask,'rough_prime_count') else mask.field.rough.count(1),2613)
        self.assertEqual(sum(bool(x) for x in mask.owner),self.ghost15000['actual_owner_hits'])
        print('PASS independent completed FTDM agrees with 1585 dual-shadow prime cardinal')

if __name__=='__main__':unittest.main(verbosity=1)
