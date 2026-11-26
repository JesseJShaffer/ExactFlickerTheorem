#!/usr/bin/env python3
"""Independent regression checks for Stage11 local capacity and constructive descent."""
import importlib.util
import sys
import unittest
from functools import lru_cache
from pathlib import Path
from unittest.mock import patch

HERE=Path(__file__).resolve().parent
src=HERE/'5UP_Stage11_SpatialTemporal_VoidCapacity_v0_2.py'
spec=importlib.util.spec_from_file_location('fiveup_local_capacity_v02',src)
M=importlib.util.module_from_spec(spec)
sys.modules[spec.name]=M
spec.loader.exec_module(M)


@lru_cache(None)
def ps(n):
    return M.prime_sources(n+40)


@lru_cache(None)
def field(s,w=(210,)):
    return M.build_field(s,ps(max(s,33)),w)


class GeneralizedLocalCapacity(unittest.TestCase):
    def test_01_native_prime_source_independent(self):
        primes=ps(1000)
        self.assertEqual(primes[:12],[2,3,5,7,11,13,17,19,23,29,31,37])
        for n in range(2,1001):
            oracle=all(n%d for d in range(2,int(n**.5)+1))
            self.assertEqual(n in primes,oracle,n)
        print('PASS source P(n+1) against independent oracle')

    def test_02_exact_cube_root_and_square_shell(self):
        for s in [33,177,316,608,6715,9489,10000,50000,1000000]:
            A=s*s+1;B=(s+1)**2-1;z=M.icbrt(B)
            self.assertTrue(z**3<=B<(z+1)**3)
            self.assertTrue(s*s<A<=B<(s+1)**2)
        print('PASS arbitrary integer cube horizon and shell bounds')

    def test_03_relaxed_wheel_is_well_formed(self):
        f=field(33,(210,2310,30030))
        self.assertEqual(f.z,10)
        self.assertEqual(f.rough.count(1),15)
        with self.assertRaises(ValueError):M.build_field(10,ps(100),(510510,))
        print('PASS cofactor wheel prime factors <= S; independent of cube horizon')

    def test_04_stage11_compatibility(self):
        for s,rr,cc in [(6715,1258,1259),(9489,1729,1799),(10000,1809,1810)]:
            f=field(s)
            self.assertEqual((f.rough.count(1),sum(f.pressure[210])),(rr,cc))
            self.assertEqual(f.initial_margin(210),rr-cc)
        print('PASS old G6 shell capacity exact count crosswalk')

    def test_05_physical_cell_additivity(self):
        f=field(9489)
        L=f.size
        for a,b,c in [(0,L//2,L),(0,3521,L),(711,9000,14505)]:
            self.assertEqual(f.local_margin(210,a,c),f.local_margin(210,a,b)+f.local_margin(210,b,c))
        print('PASS exact positive-margin conservation under any physical split')

    def test_06_local_certificate_without_time_release(self):
        for s,dep in [(6715,1),(9489,3),(10000,1),(50000,6)]:
            f=field(s)
            self.assertLessEqual(f.initial_margin(210),0)
            c=M.first_positive_dyadic(f,210,10,64)
            self.assertEqual(c['depth'],dep)
            self.assertGreater(c['margin'],0)
            self.assertGreaterEqual(c['cell_width'],64)
        print('PASS noncircular local positive margin recovers negative global shells')

    def test_07_bisection_witness_is_constructive(self):
        for s in [6715,9489,10000,50000]:
            f=field(s)
            c=M.first_positive_dyadic(f,210,10,64)
            with patch.object(M,'independent_prime_oracle',side_effect=AssertionError('oracle used!')):
                p,history=M.descend_to_witness(f,210,c)
            self.assertTrue(f.A<=p<=f.B)
            self.assertEqual(f.rough[p-f.A],1)
            self.assertEqual(f.pressure[210][p-f.A],0)
            self.assertTrue(M.independent_prime_oracle(p,ps(s)))
            self.assertGreaterEqual(len(history),1)
        print('PASS oracle-free proof-preserving dyadic prime witness construction')

    def test_08_local_upper_bound_vs_independent_prime_oracle(self):
        for s in [33,67,88,123,6715]:
            f=field(s)
            for k in range(8):
                a=(k*f.size)//8;b=((k+1)*f.size)//8
                prime_count=sum(M.independent_prime_oracle(n,ps(s)) for n in range(f.A+a,f.A+b))
                self.assertLessEqual(f.local_margin(210,a,b),prime_count,(s,k))
        print('PASS finite local certificate bounds against independent primes')

    def test_09_time_release_crosswalk(self):
        for s,depth,cut in [(6715,1,359),(9489,14,541),(10000,1,467)]:
            x=M.owner_release(field(s),210,20)
            self.assertEqual((x['steps'],x['cutoff']),(depth,cut))
            self.assertGreater(x['margin'],0)
            self.assertTrue(all(e['credit']>=0 for e in x['events']))
        print('PASS ordered shallow-void unused-capacity temporal replay')

    def test_10_bounded_failures_are_recorded(self):
        f=field(9489)
        self.assertIsNone(M.first_positive_dyadic(f,210,0,1))
        f=field(1000000,(210,2310,30030,510510))
        self.assertIsNone(M.first_positive_dyadic(f,210,10,64))
        for w,d in [(210,11),(2310,11),(30030,10),(510510,9)]:
            c=M.first_positive_dyadic(f,w,14,64)
            self.assertIsNotNone(c)
            self.assertEqual(c['depth'],d)
            p,_=M.descend_to_witness(f,w,c)
            self.assertTrue(M.independent_prime_oracle(p,ps(1000000)))
        print('PASS million-scale adversarial depth and honest limited-depth failures')

    def test_11_local_time_and_space_interact(self):
        f=field(9489)
        # Four predetermined physical cells: all four initial margins are <=0.
        bounds=[(k*f.size//4,(k+1)*f.size//4) for k in range(4)]
        self.assertEqual([f.local_margin(210,a,b) for a,b in bounds],[-9,-36,-14,-11])
        first=M.owner_release(f,210,8,*bounds[0])
        self.assertEqual((first['steps'],first['cutoff'],first['margin']),(8,491,1))
        self.assertTrue(all(e['credit']>=0 for e in first['events']))
        self.assertEqual(M.owner_release(f,210,20)['steps'],14)
        print('PASS full two-axis cell/time owner capacity and local release conservation')

    def test_12_constructive_witness_after_temporal_releases(self):
        f=field(9489)
        temporal=M.owner_release(f,210,14)
        self.assertEqual((temporal['steps'],temporal['cutoff'],temporal['margin']),(14,541,6))
        shifted=M.field_after_owner_steps(f,210,14)
        self.assertEqual(shifted.initial_margin(210),6)
        cell=M.first_positive_dyadic(shifted,210,0,1)
        with patch.object(M,'independent_prime_oracle',side_effect=AssertionError('oracle used!')):
            prime,_=M.descend_to_witness(shifted,210,cell)
        self.assertTrue(M.independent_prime_oracle(prime,ps(9489)))
        self.assertGreaterEqual(prime,shifted.A)
        print('PASS two-dimensional positive certificate yields prime after owner releases')

    def test_13_prospective_caps_do_not_use_prime_labels(self):
        f=field(6715)
        for i,pressure in enumerate(f.pressure[210]):
            if pressure>0:self.assertEqual(pressure,int(pressure))
        # The only prime oracle is explicitly separated from the prospective engine.
        with patch.object(M,'independent_prime_oracle',side_effect=AssertionError('leakage')):
            c=M.first_positive_dyadic(f,210,6,64)
            p,_=M.descend_to_witness(f,210,c)
            self.assertEqual(f.pressure[210][p-f.A],0)
        print('PASS no prospective prime-label or post-hoc predictor leakage')


if __name__=='__main__':unittest.main(verbosity=0)
