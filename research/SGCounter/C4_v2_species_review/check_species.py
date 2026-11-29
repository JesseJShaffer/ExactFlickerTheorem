"""Independent finite audit of the C4 v2 consumers. Run with python3 -B."""
import argparse
from collections import Counter, defaultdict
from contextlib import redirect_stdout
from io import StringIO
import json
from math import ceil, gcd
from pathlib import Path
import runpy
import sys
from tempfile import TemporaryDirectory

from mpmath import mp

HERE = Path(__file__).resolve().parent
V2 = HERE.parents[1] / 'C4_Gamorial_LowFreq_v2'
sys.path.insert(0, str(V2))
import v2_common as c
from probe_v2_p3_omega_flattening_and_pythagorean_dft import run_v2_p3
from probe_v2_p1_native_flicker_gw_and_voronoi import run_v2_p1
import run_v2_probes as upstream

SG = runpy.run_path(str(HERE.parent / 'check_gaussian_species.py'))
UNIT = (1,0)


def coarse(exps):
    # Record presence of lin (1), sq (2), cb (4) independently, including shared e >= 5.
    mask = 0
    for e in exps:
        if e == 1:
            mask |= 1
        elif e == 3:
            mask |= 4
        elif e % 2:
            mask |= 6
        else:
            mask |= 2
    if mask == 1:
        return 'PS_PA' if len(exps) == 1 else 'PS_PB'
    return {0:'PS_UNIT',2:'PS_SQ',3:'PS_P_SQ',4:'PS_C',5:'PS_P_C',6:'PS_SQ_C',7:'PS_P_SQ_C'}[mask]


def radial(g):
    sources = sorted(SG['prime_sources'](10000), key=c.gauss_order_key)
    assert sources == g['primes']
    cube = Counter()
    norm_only = Counter()
    band = Counter()
    odd_stage = Counter()
    for z in g['primaries']:
        f = SG['gaussian_factors'](z,sources)
        ex = list(f.values())
        om = sum(ex)
        sp = SG['classify'](ex)
        mu = SG['moebius'](ex)
        assert f == dict(g['factors_map'][z])
        assert (sp, mu, om, coarse(ex)) == (g['species14_map'][z],g['mobius_map'][z],
                                            g['big_omega_map'][z],c.classify_coarse_9(ex))
        assert c.gauss_primary_decompose(c.gauss_flat(z,om))[1] == z
        assert (sp == 'P_A') == (len(ex) == 1 and ex[0] == 1)
        n = c.gauss_norm(z)
        cube[n,sp,coarse(ex),om%4] += 1
        if om >= 2 and 22 <= min(c.gauss_norm(p) for p in f) <= 100:
            band[sp] += 1
        head_ex = [e for p,e in f.items() if c.gauss_norm(p)<=6]
        if all(e==1 for e in head_ex) and len(head_ex)%2:
            odd_stage['odd_rows'] += 1
            odd_stage['PA'] += int(sp=='P_A')
            odd_stage['global_square_bearing'] += int(mu==0)
    for n in range(1,10001):
        for ex in SG['norm_profiles'](SG['rational_factors'](n)):
            norm_only[n,SG['classify'](ex),coarse(ex),sum(ex)%4] += 1
    assert norm_only == cube and band == {'P_B':445, 'SQ_A':17}
    assert dict(g['factors_map'][(9,9)]) == {(1,1):1,(3,0):2}
    return cube, {"addresses":sum(cube.values()), "norm_fine_coarse_phase_cells":len(cube),
                  "fine_species":len({k[1] for k in cube}), "coarse_species":len({k[2] for k in cube}),
                  "band3":band,"P6_local_odd":odd_stage}


def swap_probe(g,r,e):
    # Exchange the owner records of two true addresses, while keeping their norms and phases.
    a,b = (5,0),(3,4)
    mutant = dict(g)
    for key in ('factors_map','species14_map','mobius_map','small_omega_map','big_omega_map'):
        d = dict(g[key])
        d[a],d[b] = d[b],d[a]
        mutant[key] = d
    mutant['single_source_primaries'] = [(a if z==b else z, p, k) for z,p,k in g['single_source_primaries']]
    assert run_v2_p3(r,g,e) == run_v2_p3(r,mutant,e)
    assert run_v2_p1(r,g,e) == run_v2_p1(r,mutant,e)
    def p2_inputs(data):
        return Counter((c.gauss_norm(z), data['mobius_map'][z],
                        tuple((c.gauss_norm(p), k) for p,k in fs)) for z,fs in data['factors_map'].items())
    assert p2_inputs(g) == p2_inputs(mutant) and g['primes'] == mutant['primes']
    bad = []
    for z in (a,b):
        raw = UNIT
        for p,k in mutant['factors_map'][z]:
            for _ in range(k):
                raw = c.gauss_mul(raw,p)
        rebuilt = c.gauss_primary_decompose(raw)[1]
        assert rebuilt != z
        bad.append({"address":z,"reconstructed":rebuilt})
    return {"P1_and_P3_entire_outputs_unchanged":True,
            "P2_radial_inputs_unchanged":True, "physical_reconstruction_failures":bad}


def signed_channels(g,cube):
    # A source-specific fourth-root weight distinguishes the two primes above 5.
    # Aggregation here is at one fixed norm; multiply by 25^(-s) for a Dirichlet term.
    physical = defaultdict(complex)
    for z,fs in g['factors_map'].items():
        if c.gauss_norm(z)==25:
            key = c.classify_coarse_9([k for _,k in fs])
            physical[key] += (1j)**dict(fs).get((2,1),0)
    assert dict(physical) == {'PS_PB':1j,'PS_SQ':0j}
    with mp.workdps(45):
        s = mp.mpc(2,'6.02095')
        full = mp.zeta(4*s)*mp.dirichlet(4*s,[0,1,0,-1])/(mp.zeta(2*s)*mp.dirichlet(2*s,[0,1,0,-1]))
        bytes_by_cut = {}
        radial_weight = {n:mp.mpf(n)**(-s) for n in {k[0] for k in cube}}
        for u in (2500,5000,10000):
            parts = defaultdict(list)
            for (n,fine,pseudo,phase),nr in cube.items():
                if n<=u:
                    parts[fine,pseudo,phase].append(nr*radial_weight[n])
            p = sum(mp.fsum(v)*mp.j**k[2] for k,v in parts.items())
            m = sum(mp.fsum(v)*(-mp.j)**k[2] for k,v in parts.items())
            bytes_by_cut[u] = mp.nstr(abs(p*m-full),15)
    return {"physical_twist_at_norm25":{k:[int(v.real),int(v.imag)] for k,v in physical.items()},
            "same_observable_regrouped_by_fine_and_coarse_species_abs_error":bytes_by_cut}


def compare_bundle(g):
    """Multiply the #158 local series as norm-clipped coefficients, keyed by Gaussian prime ID."""
    head = {(1,1):0,(1,2):0,(2,1):1,(3,0):0}
    cap = 10000
    unit = Counter({(1,0):1})
    def subproduct(mask):
        result = unit.copy()
        for p,turn in head.items():
            n = c.gauss_norm(p)
            nxt = result.copy()
            power, exp = n, 1
            while power <= cap:
                kind = 'L' if exp == 1 else 'Q' if exp%2 == 0 else 'C' if exp == 3 else 'S'
                if kind in mask:
                    for (m,t),v in result.items():
                        if m*power<=cap:
                            nxt[m*power,(t+turn*exp)%4] += v
                power,exp = power*n,exp+1
            result = nxt
        return result
    L,Q,C,LQ,LC,QC,ALL = map(subproduct, ('L','Q','C','LQ','LC','QCS','LQCS'))
    PA = Counter((c.gauss_norm(p),k) for p,k in head.items())
    def linear(*terms):
        result = Counter()
        for sign,part in terms:
            for k,v in part.items():
                result[k] += sign*v
        assert all(v>=0 for v in result.values())
        return +result
    channels = {
        'PS_UNIT':unit,'PS_PA':PA,'PS_PB':linear((1,L),(-1,unit),(-1,PA)),
        'PS_SQ':linear((1,Q),(-1,unit)), 'PS_C':linear((1,C),(-1,unit)),
        'PS_P_SQ':linear((1,LQ),(-1,L),(-1,Q),(1,unit)),
        'PS_P_C':linear((1,LC),(-1,L),(-1,C),(1,unit)),
        'PS_SQ_C':linear((1,QC),(-1,Q),(-1,C),(1,unit)),
        'PS_P_SQ_C':linear((1,ALL),(-1,LQ),(-1,LC),(-1,QC),(1,L),(1,Q),(1,C),(-1,unit))}
    actual = defaultdict(Counter)
    for a,fs in g['factors_map'].items():
        if all(p in head for p,_ in fs):
            tag = coarse([e for _,e in fs])
            t = sum(head[p]*e for p,e in fs)%4
            actual[tag][c.gauss_norm(a),t] += 1
    assert dict(actual) == channels and sum(channels.values(),Counter()) == ALL
    return {"physical_rows":sum(ALL.values()), "norm_limit":cap,
            "physical_sources":[[list(p),t] for p,t in head.items()],
            "matched_coefficients_by_species":{k:len(v) for k,v in channels.items()}}


def exact_modes(w):
    tile = c.voronoi_tile_gauss(w)
    n = c.gauss_norm(w)
    # Characters use r dot (k W)/N(W). Their labels are modulo conjugate(W).
    correct_tile = c.voronoi_tile_gauss(c.gauss_conj(w))
    def classes(modes):
        return {c.gauss_qr(k,c.gauss_conj(w))[1] for k in modes}
    for k in correct_tile:
        if k == (0,0):
            continue
        x,y = c.gauss_mul(k,w)
        h = gcd(n,gcd(x,y))
        order = n//h
        hist = Counter(((a*x+b*y)//h)%order for a,b in tile)
        assert hist == {u:n//order for u in range(order)} and order>1
    return {"physical_slots":n,"distinct_modes_using_primal_representatives":len(classes(tile)),
            "distinct_modes_using_dual_representatives":len(classes(correct_tile)),
            "nontrivial_modes_exact_zero":n-1}


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--replay-v2',action='store_true',help='also rerun four original probes in a temporary directory')
    args=parser.parse_args()
    if not __debug__:
        parser.error('Run without optimization, so checks execute.')
    g=c.gauss_primes_and_factorizations(10000)
    r=c.rational_primes_and_factorizations(4000)
    e=c.eisen_primes_and_factorizations(3000)
    cube,result=radial(g)
    result['controlled_mutation']=swap_probe(g,r,e)
    result.update(signed_channels(g,cube))
    result["nine_channel_Gaussian_source_lift"]=compare_bundle(g)
    result['character_coverage']={str(w):exact_modes(w) for w in [(-5,5),(-15,15),(1,3)]}
    assert 128**3==8**7 and ceil(8**(7/3))==129
    assert all(c.gauss_norm(p)!=129 for p in g['primes'])
    result['cutoff_at_m8']={"exact":128,"v2":129,"additional_source_count":0}
    ref=json.loads((V2/'c4_v2_probe_receipt.json').read_text())
    if args.replay_v2:
        with TemporaryDirectory() as d, redirect_stdout(StringIO()):
            old=upstream.HERE
            try:
                upstream.HERE=Path(d)
                upstream.main()
                fresh=json.loads((Path(d)/'c4_v2_probe_receipt.json').read_text())
            finally:
                upstream.HERE=old
        result['original_probes_exact_payload_match']={k:(v==fresh[k]) for k,v in ref.items() if k.startswith('V2_P')}
        assert all(result['original_probes_exact_payload_match'].values())
    print(json.dumps(result,sort_keys=True,indent=2))


if __name__=='__main__':
    main()
