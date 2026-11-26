#!/usr/bin/env python3
"""5UP Stage 11 full FTDM zero-hit cardinality bridge v0.3.

Source-aligned formulas, for S>=33 and any physical shell cell J:
  T = cube-root-rough positions in J
  Q = primes z<q<=S
  h_q(T) = # {n in T: q|n}

Stage-11 single-square-shell zero-self-overlap ensures h_Q(n) in {0,1}.
The exact full-channel FTDM spectrum is
  F_T(u) = sum_{n in T} u**h_Q(n)
         = (#primes in J) + (#higher-owner composites in J)*u.
Thus #primes(J) = #T - sum_{q in Q} h_q(T).

The already-proved prospective cofactor wheel margin is a certified lower
bound, while the current number of surviving unclosed voids is an upper
bound. Both bounds converge to the exact cardinality at the final source.

No primality test on shell coordinates or cofactors enters the FTDM count.
The optional independent segmented-sieve oracle runs AFTER the counts.
"""
from __future__ import annotations
import argparse, csv, importlib.util, json, sys
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path
from math import isqrt

HERE=Path(__file__).resolve().parent
BASE=HERE/'5UP_Stage11_SpatialTemporal_VoidCapacity_v0_2.py'


def load_base():
    if not BASE.is_file():raise FileNotFoundError(f'Missing original v0.2 engine: {BASE}')
    spec=importlib.util.spec_from_file_location('fiveup_stage11_baseline_v02_for_ftdm',BASE)
    mod=importlib.util.module_from_spec(spec)
    sys.modules[spec.name]=mod
    spec.loader.exec_module(mod)
    return mod


def chi4(n:int)->int:
    if n%2==0:return 0
    return 1 if n%4==1 else -1


def prime_rail(n:int)->str:
    return {1:'P_R1',5:'P_R5',7:'P_R7',11:'P_R11'}.get(n%12,'P_Lower')


def independent_primes_through(n:int)->list[int]:
    if n<2:return []
    sieve=bytearray(b'\x01')*(n+1)
    sieve[:2]=b'\x00\x00'
    p=2
    while p*p<=n:
        if sieve[p]: sieve[p*p::p]=b'\x00'*((n-p*p)//p+1)
        p+=1
    return [i for i in range(2,n+1) if sieve[i]]


def independent_shell_prime_mask(a:int,b:int,ps:list[int])->bytearray:
    out=bytearray(b'\x01')*(b-a+1)
    for q in ps:
        if q*q>b: break
        first=max(q*q,((a+q-1)//q)*q)
        if first<=b: out[first-a::q]=b'\x00'*((b-first)//q+1)
    return out


def general_ftdm_window(a:int,b:int,primes:list[int])->dict:
    """Full proper-shadow FTDM polynomial on ANY [a,b] with 2<=a<=b.

    P_[a,b](u)=sum_{n=a}^b u^(# proper prime-divisor channels hit).
    The u^0 coefficient equals the prime cardinal. Unlike BP1 rough
    square-shell carriers, coefficients of u^2,u^3,... may be nonzero.
    """
    if not (2<=a<=b):raise ValueError('general-window requires 2<=a<=b')
    sq=isqrt(b)
    if not primes or primes[-1]<sq:raise ValueError('supply complete prime sources through floor(sqrt(b))')
    hits=[0]*(b-a+1)
    for q in primes:
        if q>sq:break
        # q itself is NOT a proper shadow hit (prime birth preserved).
        first=max(2*q,((a+q-1)//q)*q)
        for n in range(first,b+1,q):hits[n-a]+=1
    hist=Counter(hits)
    result={'A':a,'B':b,'sqrt_B':sq,'physical_cardinality':b-a+1,
            'FTDM_prime_zero_hit_coefficient':hist[0],
            'FTDM_hit_multiplicity_polynomial_coefficients':
                {str(k):hist[k] for k in sorted(hist)},
            'prime_positions_from_zero_hits':
                [a+i for i,h in enumerate(hits) if h==0]}
    assert sum(hist.values())==b-a+1
    return result


def prefix(mask)->list[int]:
    acc=[0]; s=0
    for a in mask:
        s+=a;acc.append(s)
    return acc


def interval(prefix_:list[int],a:int,b:int)->int:
    return prefix_[b]-prefix_[a]


def cells_of_length(n:int,cells:int)->list[tuple[int,int]]:
    if cells<=0 or cells>n: raise ValueError('require 1<=cells<=shell length')
    return [(i*n//cells,(i+1)*n//cells) for i in range(cells)]


@dataclass
class FTDMShell:
    field:object
    wheel:int
    owner:list[int]
    small_owner:list[int]
    prime_mask:bytearray
    rough_prefix:list[int]
    prime_prefix:list[int]
    owner_sources:list[int]

    @property
    def S(self): return self.field.S

    @property
    def exact_pi(self): return self.prime_prefix[-1]

    def cell(self,a:int,b:int)->dict:
        f=self.field
        h=Counter(self.owner[a:b]); owned=(b-a)-h[0]
        rough=interval(self.rough_prefix,a,b)
        small=(b-a)-rough
        sq_power=sum(bool(q and (f.A+i)%(q*q)==0) for i,q in enumerate(self.small_owner[a:b],a))
        cube_power=sum(bool(q and (f.A+i)%(q*q*q)==0) for i,q in enumerate(self.small_owner[a:b],a))
        pi=interval(self.prime_prefix,a,b)
        assert rough-pi==owned, (f.S,a,b,rough,pi,owned)
        assert small+owned+pi==b-a
        cap=int(sum(f.pressure[self.wheel][a:b]))
        margin=rough-cap
        assert margin<=pi<=rough
        return {'lo':f.A+a,'hi':f.A+b-1,'a':a,'b':b,
                'physical_count':b-a,'small_shadow_closed':small,
                'small_shadow_qsquare_divisible':sq_power,
                'small_shadow_qcube_divisible':cube_power,
                'rough_voids':rough,
                'ftdm_single_hits':owned,
                'ftdm_zero_hits_exact_primes':pi,
                'ftdm_zero_hit_coeff':pi,'ftdm_one_hit_coeff':owned,
                'prospective_cofactor_capacity':cap,
                'initial_lower_margin':margin,'initial_lower_clamped':max(margin,0),
                'initial_upper':rough}

    def phase_counts(self,a:int,b:int)->dict:
        f=self.field;out={}
        for rail in ['P_R1','P_R5','P_R7','P_R11']:
            ns=[i for i in range(a,b) if prime_rail(f.A+i)==rail]
            r=sum(f.rough[i] for i in ns)
            h=sum(bool(self.owner[i]) for i in ns)
            p=sum(self.prime_mask[i] for i in ns)
            assert r-h==p
            out[rail]={'rough':r,'owner_hits':h,'prime_cardinality':p}
        return out

    def stage_rows(self,a:int,b:int,tag:str='whole')->list[dict]:
        f=self.field; C=self.cell(a,b)
        hits=Counter(self.owner[a:b]);U=C['prospective_cofactor_capacity']
        R=C['rough_voids'];M=R-U;out=[]
        out.append({'S':f.S,'wheel':self.wheel,'cell':tag,'stage':0,
                    'source_q':f.z,'closed_on_stage':0,'cofactor_cap_on_stage':0,
                    'unused_capacity_credit':0,'residual_voids_upper':R,
                    'prime_lower_margin':M,'prime_lower_clamped':max(0,M),
                    'exact_prime_cardinality':C['ftdm_zero_hits_exact_primes']})
            # Actual FTDM hits are uniquely owned. We remove ONLY one source at a time.
        for j,q in enumerate(self.owner_sources,1):
            hit=hits[q]
            cap=0
            rlo,rhi=max(f.S+1,(f.A+a+q-1)//q),(f.A+b-1)//q
            is_unit = ftdm_coprime_fn(self.wheel)
            for r in range(rlo,rhi+1):
                if is_unit(r):cap+=1
            if hit>cap: raise AssertionError('FTDM owner exceeds prospective cap')
            R-=hit;U-=cap;M=R-U
            out.append({'S':f.S,'wheel':self.wheel,'cell':tag,'stage':j,
                        'source_q':q,'closed_on_stage':hit,'cofactor_cap_on_stage':cap,
                        'unused_capacity_credit':cap-hit,'residual_voids_upper':R,
                        'prime_lower_margin':M,'prime_lower_clamped':max(0,M),
                        'exact_prime_cardinality':C['ftdm_zero_hits_exact_primes']})
            assert M<=C['ftdm_zero_hits_exact_primes']<=R
        assert U==0 and R==C['ftdm_zero_hits_exact_primes'] and M==R
        return out


def ftdm_coprime_fn(wheel:int):
    from math import gcd
    return lambda n:gcd(n,wheel)==1


def build_ftdm_shell(base,S:int,primes:list[int],wheel:int):
    field=base.build_field(S,primes,(wheel,))
    # First-owner provenance of ALL early shadows. This is distinct from raw
    # multiple-divisor hits and from Exact Species classification.
    small_owner=[0]*field.size
    for q in primes:
        if q>field.z:break
        first=max(q*q,((field.A+q-1)//q)*q)
        for n in range(first,field.B+1,q):
            i=n-field.A
            if small_owner[i]==0:small_owner[i]=q
    for i in range(field.size):
        if bool(small_owner[i])==bool(field.rough[i]):
            raise AssertionError('early-shadow provenance disagrees with rough screen')
    owner=[0]*field.size
    owners=[p for p in primes if field.z<p<=S]
    # Only raw FTDM proper-divisor hits. No checking of shell primality.
    for q in owners:
        first=max(q*q,((field.A+q-1)//q)*q)
        for n in range(first,field.B+1,q):
            i=n-field.A
            if field.rough[i]:
                if owner[i]:raise AssertionError(f'FTDM double hit at n={n}, owners={owner[i]},{q}')
                owner[i]=q
    prime_mask=bytearray(int(bool(field.rough[i]) and owner[i]==0) for i in range(field.size))
    R=field.rough.count(1)
    H=sum(bool(q) for q in owner)
    pi=prime_mask.count(1)
    if R!=H+pi:raise AssertionError('full FTDM conservation failed')
    for i,q in enumerate(owner):
        if q:
            n=field.A+i
            r=n//q
            if r<=S or n!=q*r: raise AssertionError('Stage11 cofactor horizon failed')
            if chi4(n)!=chi4(q)*chi4(r):raise AssertionError('chi4 not multiplicative')
    return FTDMShell(field,wheel,owner,small_owner,prime_mask,prefix(field.rough),prefix(prime_mask),owners)


def waveform_rows(s:FTDMShell)->list[dict]:
    f=s.field
    frames=defaultdict(lambda:[0,0,0,0,0,0])
    for i in range(f.size):
        n=f.A+i
        frame=n//s.wheel
        v=frames[frame]
        v[0]+=1;v[1]+=f.rough[i];v[2]+=bool(s.owner[i]);v[3]+=s.prime_mask[i]
        v[4]+=chi4(n)*s.prime_mask[i]
        v[5]+=bool(s.small_owner[i])
    out=[]
    for k,(total,rough,hits,primes,signed,small) in sorted(frames.items()):
        assert rough==hits+primes and total==rough+small
        out.append({'S':f.S,'wheel':s.wheel,'frame':k,'phase_origin':k*s.wheel,
                    'physical_positions':total,'early_small_shadow_hits':small,
                    'rough_voids':rough,'ftdm_one_hits':hits,
                    'ftdm_zero_hits_primes':primes,'signed_mod4_prime_count':signed})
    return out


def run(shells:list[int],wheel:int,cells:int,out_dir:Path,audit:bool=False,
        export_positions:bool=False,export_voids:bool=False)->dict:
    base=load_base()
    ps=base.prime_sources(max(shells)+100)
    if audit:
        oracle_ps=independent_primes_through(max(shells)+100)
        if ps!=oracle_ps:raise AssertionError('native P(n+1) prime sources differ from Eratosthenes')
    out_dir.mkdir(parents=True,exist_ok=True)
    cards=[];steps=[];frames=[];position_rows=[];void_rows=[];summary=[];small_source_rows=[]
    for S in shells:
        if S<33: raise ValueError('S>=33; earlier shells covered in kernel finite prefix')
        f=build_ftdm_shell(base,S,ps,wheel)
        whole=f.cell(0,f.field.size)
        phase=f.phase_counts(0,f.field.size)
        whole['S']=S;whole['W']=wheel;whole['cell_id']='whole'
        whole['mod4_plus']=phase['P_R1']['prime_cardinality']+phase['P_R5']['prime_cardinality']
        whole['mod4_minus']=phase['P_R7']['prime_cardinality']+phase['P_R11']['prime_cardinality']
        whole['mod4_signed_prime_count']=whole['mod4_plus']-whole['mod4_minus']
        cards.append(whole)
        railcards=[]
        for rail,counts in phase.items():
            railcards.append({'S':S,'W':wheel,'cell_id':'whole','rail':rail,**counts})
        for k,(a,b) in enumerate(cells_of_length(f.field.size,cells)):
            row=f.cell(a,b)
            row.update({'S':S,'W':wheel,'cell_id':f'cell_{k+1}_{cells}'})
            cards.append(row)
            for rail,counts in f.phase_counts(a,b).items():
                railcards.append({'S':S,'W':wheel,'cell_id':row['cell_id'],'rail':rail,**counts})
        # Early shadows contain the square/cube-power divisibility overlays;
        # these are not disjoint Exact Species classes and are not recharged
        # into the higher-owner BP2 ledger.
        small_ct=Counter(f.small_owner)
        for q in sorted(small_ct):
            if q==0:continue
            sq=sum(1 for i,a in enumerate(f.small_owner) if a==q and (f.field.A+i)%(q*q)==0)
            cube=sum(1 for i,a in enumerate(f.small_owner) if a==q and (f.field.A+i)%(q*q*q)==0)
            small_source_rows.append({'S':S,'W':wheel,'small_LPF_owner':q,
                                       'first_shadow_positions':small_ct[q],
                                       'q_squared_divisibility_overlay':sq,
                                       'q_cubed_divisibility_overlay':cube})
        # Also report exact shell counts from FTDM source channel summation.
        steps.extend(f.stage_rows(0,f.field.size))
        frames.extend(waveform_rows(f))
        if export_voids:
            stage_by_prime={q:k for k,q in enumerate(f.owner_sources,1)}
            for i,b in enumerate(f.field.rough):
                if not b:continue
                n=f.field.A+i; q=f.owner[i]
                void_rows.append({'S':S,'n':n,'wheel':wheel,'wave_frame':n//wheel,
                                  'wave_phase':n%wheel,'mod4_chi4':chi4(n),
                                  'prime_subfamily':prime_rail(n),
                                  'void_state':'closed_high_owner' if q else 'true_prime_void',
                                  'closing_LPF':q if q else '',
                                  'prime_cofactor':n//q if q else '',
                                  'owner_stage':stage_by_prime[q] if q else '',
                                  'shallow_first_two_sources':int(bool(q) and stage_by_prime[q]<=2),
                                  'exact_species':'P-B (distinct semiprime)' if q else 'prime'})
        if export_positions:
            for i,b in enumerate(f.prime_mask):
                if b:
                    n=f.field.A+i
                    position_rows.append({'S':S,'n':n,'FTDM_wave':n//wheel,
                                          'FTDM_phase':n%wheel,'mod4':n%4,
                                          'prime_subfamily':prime_rail(n)})
        if audit:
            oracle=independent_shell_prime_mask(f.field.A,f.field.B,ps)
            if oracle!=f.prime_mask:raise AssertionError(f'FTDM mask disagrees with segmented sieve at S={S}')
        entry={'S':S,'W':wheel,'z':f.field.z,'A':f.field.A,'B':f.field.B,
               'early_small_shadow_closed':whole['small_shadow_closed'],
               'early_square_power_shadow_positions':whole['small_shadow_qsquare_divisible'],
               'early_cube_power_shadow_positions':whole['small_shadow_qcube_divisible'],
               'initial_rough_voids':whole['rough_voids'],
               'FTDM_total_single_hits':whole['ftdm_single_hits'],
               'FTDM_exact_prime_cardinality':f.exact_pi,
               'original_capacity_margin':whole['initial_lower_margin'],
               'mod4_signed_prime_count':whole['mod4_signed_prime_count'],
               'prime_subfamilies':{r:d['prime_cardinality'] for r,d in phase.items()},
               'first_10_FTDM_zero_hit_positions':[
                    f.field.A+i for i,b in enumerate(f.prime_mask) if b][:10]}
        summary.append(entry)
        print(f"S={S:7d} z={f.field.z:5d}: Rz={whole['rough_voids']:5d}, "
              f"FTDM owner hits={whole['ftdm_single_hits']:5d}, "
              f"exact pi={f.exact_pi:5d}, "
              f"cofactor lower={whole['initial_lower_margin']:6d}, "
              f"rail counts={entry['prime_subfamilies']}")
        if S==shells[0]:rail_out=list(railcards)
        else:rail_out.extend(railcards)
    def writecsv(name,rows):
        path=out_dir/name
        if not rows:return
        with path.open('w',newline='') as fh:
            writer=csv.DictWriter(fh,fieldnames=list(rows[0]))
            writer.writeheader();writer.writerows(rows)
    writecsv('ftdm_cell_cardinalities.csv',cards)
    writecsv('ftdm_owner_stage_bounds.csv',steps)
    writecsv('ftdm_wave_frames.csv',frames)
    writecsv('ftdm_early_shadow_provenance.csv',small_source_rows)
    writecsv('ftdm_prime_subfamily_cardinalities.csv',rail_out)
    if export_positions:writecsv('ftdm_zero_hit_prime_positions.csv',position_rows)
    if export_voids:writecsv('ftdm_void_coordinate_histories.csv',void_rows)
    result={'version':'0.3','shells':summary,'wheel':wheel,'cell_partition':cells,
            'source':'ExactFlickerTheorem #125 wOrthZ/channelHitCount + #128 subset-exact disjoint BP2 ownership',
            'all_S_identity':'RoughCard = PrimeCard + sum_{z<q<=S} FTDM_channelHitCount',
            'proof_status':'exact Stage11 kernel-derived identity for any valid shell/cell; all-S positivity/G6 not claimed',
            'oracle_policy':'no primality predicate on shell coordinates; independent segmented sieve only optional after cardinality'}
    (out_dir/'ftdm_summary.json').write_text(json.dumps(result,indent=2)+'\n')
    return result


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--shells',type=int,nargs='+',default=[36,177,316,608,1000,6715,9489,10000])
    ap.add_argument('--wheel',type=int,default=210)
    ap.add_argument('--cells',type=int,default=8)
    ap.add_argument('--audit',action='store_true',help='After counting, independently segmented-sieve shell for validation')
    ap.add_argument('--export-prime-positions',action='store_true')
    ap.add_argument('--export-void-coordinates',action='store_true')
    ap.add_argument('--general-window',type=int,nargs=2,metavar=('A','B'),
                    help='Also compute the full proper-shadow FTDM spectrum for arbitrary [A,B]')
    ap.add_argument('--out-dir',type=Path,default=Path('stage11_full_ftdm_cardinality_v0_3'))
    args=ap.parse_args()
    run(args.shells,args.wheel,args.cells,args.out_dir,args.audit,args.export_prime_positions,args.export_void_coordinates)
    if args.general_window:
        a,b=args.general_window
        ps=load_base().prime_sources(isqrt(b)+100)
        window=general_ftdm_window(a,b,ps)
        if args.audit:
            oracle=independent_shell_prime_mask(a,b,independent_primes_through(isqrt(b)))
            if [a+i for i,p in enumerate(oracle) if p]!=window['prime_positions_from_zero_hits']:
                raise AssertionError('general FTDM window disagrees with independent sieve')
        (args.out_dir/'ftdm_general_window_spectrum.json').write_text(json.dumps(window,indent=2)+'\n')
        print(f"General window [{a},{b}]: FTDM exact prime cardinality={window['FTDM_prime_zero_hit_coefficient']}"
              f"; hit-multiplicity polynomial={window['FTDM_hit_multiplicity_polynomial_coefficients']}")

if __name__=='__main__':main()
