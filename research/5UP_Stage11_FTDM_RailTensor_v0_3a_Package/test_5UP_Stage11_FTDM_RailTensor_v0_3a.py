#!/usr/bin/env python3
"""Independent invariants for 5UP Stage 11 FTDM four-rail tensor v0.3a."""
from __future__ import annotations
import csv, importlib.util, json, sys, tempfile, unittest
from pathlib import Path
HERE=Path(__file__).resolve().parent
SRC=HERE/'5UP_Stage11_FTDM_RailTensor_Capacity_v0_3a.py'
spec=importlib.util.spec_from_file_location('fiveup_stage11_rail_v03a',SRC)
mod=importlib.util.module_from_spec(spec);sys.modules[spec.name]=mod;spec.loader.exec_module(mod)

def read_csv(path):
    with path.open(newline='') as fh:return list(csv.DictReader(fh))

class RailTensorTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp=tempfile.TemporaryDirectory(prefix='5up_stage11_rail_test_')
        cls.out=Path(cls.tmp.name)
        cls.result=mod.produce([36,6715,9489,10000,50000],[210,30030,510510],8,cls.out,audit=True)
        cls.cards=read_csv(cls.out/'ftdm_rail_cell_capacity.csv')
        cls.tensor=read_csv(cls.out/'ftdm_rail_source_cofactor_tensor.csv')
        cls.stages=read_csv(cls.out/'ftdm_rail_owner_release.csv')
        cls.summ=read_csv(cls.out/'ftdm_rail_first_positive.csv')
    @classmethod
    def tearDownClass(cls):cls.tmp.cleanup()
    @classmethod
    def four(cls,S,W,field='initial_prime_lower_margin',cell='whole'):
        return {x['rail']:int(x[field]) for x in cls.cards if int(x['S'])==S and int(x['W'])==W and x['cell']==cell}

    def test_01_klein_four_mod12_source_cofactor_rail_rule(self):
        for a in mod.RAILS:
            self.assertEqual(a*a%12,1)
            for b in mod.RAILS:
                self.assertIn(a*b%12,mod.RAILS)
        print('PASS four-rail source × cofactor phase multiplication')
    def test_02_9489_w210_positive_rail_despite_negative_total(self):
        x=self.four(9489,210)
        self.assertEqual(x,{'P_R1':-29,'P_R5':8,'P_R7':-19,'P_R11':-30})
        self.assertEqual(sum(x.values()),-70)
        print('PASS S=9489 W210 whole negative but P_R5 +8')
    def test_03_6715_w210_rail_rescue(self):
        self.assertEqual(self.four(6715,210),{'P_R1':14,'P_R5':-9,'P_R7':-25,'P_R11':19})
        print('PASS S=6715 W210 P_R1 +14 and P_R11 +19')
    def test_04_10000_w210_rail_rescue(self):
        self.assertEqual(self.four(10000,210),{'P_R1':29,'P_R5':3,'P_R7':-4,'P_R11':-29})
        print('PASS S=10000 W210 P_R1 +29 and P_R5 +3')
    def test_05_50000_w30030_3_rail_certificates(self):
        self.assertEqual(self.four(50000,30030),{'P_R1':57,'P_R5':-23,'P_R7':49,'P_R11':1})
        print('PASS S=50000 W30030 certifies 3 rails')
    def test_06_50000_w510510_all_four_rails(self):
        self.assertEqual(self.four(50000,510510),{'P_R1':140,'P_R5':85,'P_R7':155,'P_R11':111})
        print('PASS S=50000 W510510 certifies 4 rails')
    def test_07_all_rail_caps_valid_and_exact_ftdm_counts(self):
        for row in self.cards:
            self.assertGreaterEqual(int(row['prospective_cofactor_capacity']),int(row['exact_ftdm_owner_hits']))
            self.assertEqual(int(row['rough_voids'])-int(row['exact_ftdm_owner_hits']),int(row['exact_prime_cardinality']))
        print('PASS every cell/rail capacity dominates FTDM owner closures')
    def test_08_complete_stagewise_bounds_and_monotonicity(self):
        cur={}
        for row in self.stages:
            k=(row['S'],row['W'],row['rail']);m=int(row['prime_lower_margin']);pi=int(row['full_FTDM_exact_prime_cardinality'])
            self.assertLessEqual(m,pi);self.assertGreaterEqual(int(row['prime_upper_bound']),pi)
            if k in cur:self.assertGreaterEqual(m,cur[k]);cur[k]=m
        for x in self.summ:
            k=(x['S'],x['W'],x['rail'])
            if k in cur:self.assertEqual(cur[k],int(x['exact_prime_count']))
        print('PASS stagewise margins monotone, ending at exact cardinality')
    def test_09_tensor_pushforward_is_exact_and_prospective(self):
        for S in [36,6715,9489,10000,50000]:
            for W in [210,30030,510510]:
                rows=[x for x in self.tensor if int(x['S'])==S and int(x['W'])==W]
                for a in mod.RAILS:
                    ar=f'P_R{a}'
                    tr=[x for x in rows if x['output_rail']==ar]
                    actual=sum(int(x['exact_ftdm_owner_hits']) for x in tr)
                    cap=sum(int(x['prospective_cofactor_slots']) for x in tr)
                    cr=next(x for x in self.cards if int(x['S'])==S and int(x['W'])==W and x['cell']=='whole' and x['rail']==ar)
                    self.assertEqual(actual,int(cr['exact_ftdm_owner_hits']))
                    self.assertEqual(cap,int(cr['prospective_cofactor_capacity']))
        print('PASS 4x4 FTDM tensor pushforward reproduces each rail')
    def test_10_spatial_additivity(self):
        for S in [36,6715,9489,10000,50000]:
            for W in [210,30030,510510]:
                for a in mod.RAILS:
                    ar=f'P_R{a}'
                    group=[x for x in self.cards if int(x['S'])==S and int(x['W'])==W and x['rail']==ar]
                    whole=next(x for x in group if x['cell']=='whole')
                    cell=[x for x in group if x['cell']!='whole']
                    for f in ['rough_voids','exact_ftdm_owner_hits','prospective_cofactor_capacity','initial_prime_lower_margin','exact_prime_cardinality']:
                        self.assertEqual(int(whole[f]),sum(int(x[f]) for x in cell))
        print('PASS simultaneous spatial and rail additivity')
    def test_11_invalid_wheel_without_full_12_unit_rails_rejected(self):
        with self.assertRaises(ValueError):
            mod.produce([36],[2],8,self.out)
        print('PASS wheels lacking modulo-12 unit domain rejected')
    def test_13_periodic_floor_caps_equal_direct_enumeration(self):
        from math import gcd
        S=9489;A=S*S+1;B=(S+1)**2-1;q=449;W=210
        for output_rail in mod.RAILS:
            direct=sum(1 for r in range(max(S+1,(A+q-1)//q),B//q+1)
                       if gcd(r,W)==1 and (q*r)%12==output_rail)
            self.assertEqual(direct,mod.rail_cofactor_floor_cap(S,A,B,q,W,output_rail))
        print('PASS analytic 2W CRT phase-prefix cap equals explicit r enumeration')
    def test_14_wheel_phase_periods_and_equal_rail_mass(self):
        for W,n in [(210,24),(30030,2880),(510510,46080)]:
            P,table=mod.period_prefix_by_rail(W)
            self.assertEqual(P,2*W)
            self.assertEqual([table[u][P] for u in mod.RAILS],[n]*4)
        print('PASS exact cofactor period 2W and four orthogonal residue masses')
    def test_15_half_shell_rescues_8529_without_full_ftdm_owner_closure(self):
        import importlib.util,sys
        fp=HERE/'5UP_Stage11_FTDM_RailHalfShell_Sweep_v0_3a.py'
        spe=importlib.util.spec_from_file_location('fiveup_stage11_rail_sweep_test',fp)
        sm=importlib.util.module_from_spec(spe);sys.modules[spe.name]=sm;spe.loader.exec_module(sm)
        base=mod.load_ftdm().load_base();ps=base.prime_sources(8700)
        yes,_=sm.raw_shell_rail_certificate(8529,210,ps,1)
        no,_=sm.raw_shell_rail_certificate(8529,210,ps,0)
        self.assertLessEqual(yes['best_whole_rail_margin'],0)
        self.assertIsNone(no['depth'])
        self.assertEqual(yes['depth'],1)
        self.assertGreater(yes['certified_margin'],0)
        print('PASS S=8529 rail-half positive after one bisection, no owner release')
    def test_16_rail_sweep_rechecks_inconclusive_original_margin(self):
        import importlib.util,sys
        fp=HERE/'5UP_Stage11_FTDM_RailHalfShell_Sweep_v0_3a.py'
        spe=importlib.util.spec_from_file_location('fiveup_stage11_rail_sweep_test_two',fp)
        sm=importlib.util.module_from_spec(spe);sys.modules[spe.name]=sm;spe.loader.exec_module(sm)
        base=mod.load_ftdm().load_base();ps=base.prime_sources(10100)
        row,_=sm.raw_shell_rail_certificate(9489,210,ps,1)
        self.assertEqual(row['global_margin'],-70)
        self.assertEqual(row['certification_stage'],'whole_rail')
        self.assertEqual(row['certified_rail'],'P_R5')
        self.assertEqual(row['certified_margin'],8)
        print('PASS rail-rescue sweep agrees with original W210 full-margin ledger')
    def test_12_output_integrity(self):
        obj=json.loads((self.out/'ftdm_rail_summary.json').read_text())
        self.assertEqual(obj['total_rail_cases'],60)
        self.assertEqual(len(self.cards),5*3*9*4)
        self.assertEqual(len(self.tensor),5*3*16)
        print('PASS stable output ledgers, JSON summary and 4x4 cardinal tensor')

if __name__=='__main__':
    unittest.main(verbosity=1)
