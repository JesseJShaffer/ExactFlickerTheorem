"""Generate the source cap and triple-correction ledger before any target classification."""
from fractions import Fraction as F
from hashlib import sha256
from math import isqrt
from pathlib import Path
from tempfile import TemporaryDirectory
import gzip
import json
import subprocess

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
SEAL='ce16e4fc0a90acb68f6fba6a9c43b8497849eca82f5423760a3299f82ebb707e'
SCALE=1<<88
A19=19399380
TARGETS=[base+offset for base in (720,30030,510510,518400,9699690,77597520,223092870) for offset in (0,2,4)]
PRIM={720:120,30030:720,510510:60060,518400:60060,9699690:1021020,77597520:A19,223092870:A19}
PRIMARY={e:PRIM[max(x for x in PRIM if x<=e)] for e in TARGETS}
FRAMES=sorted({(e,a) for e in TARGETS for a in (PRIMARY[e],A19,2*A19) if a<=e//2})
ALPHAS=('alpha_0_unweighted','alpha_1_inv_p','alpha_2_catalan','alpha_2_shifted_tail')
SCREENS=('B_2y','B_3y','B_4y','B_cbrtE')

def checked_seal():
    data=(ROOT/'FORECAST_COMMITMENTS.txt').read_bytes()
    assert sha256(data).hexdigest()==SEAL
    for line in data.decode().splitlines():
        h,rel=line.split('  ');assert sha256((ROOT/rel).read_bytes()).hexdigest()==h

def run_native(stages):
    args=[str(n) for frame in FRAMES for n in frame]
    output={}
    with TemporaryDirectory() as tmp:
        exe=Path(tmp)/'kernel'
        subprocess.run(['g++','-std=c++17','-O3',str(HERE/'kernel.cpp'),'-o',str(exe)],check=True)
        for stage in stages:
            output[stage]=subprocess.check_output([exe,stage,*args])
            if stage=='cap':
                h=sha256(output[stage]).hexdigest()
                (HERE/'PREOPEN_CAP_SHA256.txt').write_text(f'{h}  source_cap_and_q_u_v_corrections.stdout\n')
    return output

def interval(row,i):
    return row[1+2*i],row[2+2*i]

def decimal_bound(x, up, places=11):
    d=10**places
    ticks=-(-x.numerator*d//x.denominator) if up else x.numerator*d//x.denominator
    return str(ticks//d)+'.'+str(ticks%d).zfill(places)

def enclosure(num,den,i):
    if not den[0]:return None
    lo,hi=interval(num,i);L,U=interval(den,i)
    assert lo<=hi and 0<L<=U
    return [decimal_bound(F(lo,U),False),decimal_bound(F(hi,L),True)]

def carrier(x,A,q):
    k,r=divmod(x,A);u,rem=divmod(x,q)
    assert 0<=r<A and 0<=rem<q and x==k*A+r==q*u+rem
    return dict(n=x,A=A,t_wave=k,r_slot=r,q=q,u_cof=u,rem=rem,within_square_cutoff=q<=isqrt(x))

def witness(E,A,p,q,u,v):
    assert q!=u and q!=v and u<=v and p>=A and q*u*v==E-p
    return dict(p=p,q=q,u=u,v=v,lower=carrier(p,A,3),reflected=carrier(E-p,A,q),cofactor=carrier(u*v,A,u))
def small_exact(E,A,y):
    def prime(n):return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
    den=[F(0)]*4;num=den.copy()
    for p in range(A,E//2+1):
        if not prime(p):continue
        n=E-p
        if any(n%q==0 for q in range(2,y+1) if prime(q)):continue
        pure=any(n%q==0 and q<n//q and prime(q) and prime(n//q) for q in range(2,isqrt(n)+1))
        for i,d in enumerate((1,p,p*p,(p-A+6)*(p-A+6))):
            w=F(4 if p%4==1 else 1,d);den[i]+=w;num[i]+=w*int(pure)
    return [m/d for m,d in zip(num,den)]

def read(raw):
    stats={};meta={};witnesses={};physical={};waves={}
    for buf in raw.values():
        for line in buf.decode('ascii').splitlines():
            tok,*words=line.split()
            E,A,*r=map(int,words);key=(E,A)
            if tok in ('C','T','F'):
                field,*data=r;assert len(data)==9;stats[tok,E,A,field]=data
            elif tok=='B':meta[key]=r
            elif tok=='W':
                i,p,q,u,v=r;witnesses[E,A,i]=witness(E,A,p,q,u,v)
            elif tok=='O':physical[key]=r
            elif tok=='G':
                W,B,positive,loss,pooled,face,ceil,local,winners=r
                assert pooled+face==9*winners and ceil==max(0,-(-pooled//9)) and ceil<=local<=winners
                waves[E,A,W]=dict(blocks=B,blocks_with_prime_pairs=positive,blocks_under_counting=loss,summed_numerator=pooled,exact_2_2_face=face,pooled_lower=ceil,wave_rounded_lower=local,physical_prime_pairs=winners,retention_fraction=str(F(local,winners)) if winners else None)
            else:raise ValueError(tok)
    return stats,meta,witnesses,physical,waves

def analyze(raw):
    stats,meta,witnesses,physical,waves=read(raw)
    rows={};all_nonempty=[];base_nonempty=[];high_nonempty=[];regimes={}
    worst_local={w:(0,0) for w in (720,30030,60060)}
    for E,A in FRAMES:
        field=lambda stage,i:stats[stage,E,A,i]
        D=field('C',0);T=field('T',17)
        assert T==field('F',17)
        assert D==field('T',0)
        assert all(D[k]==sum(field('T',i)[k] for i in (17,18,19,20)) for k in range(9))
        B=meta[E,A];y=B[0];bs=B[1:5];maxowners=B[5:9];extinction=B[9];wp,wq,wu,wv=B[10:14]
        assert max(bs[:3])==4*y and bs[3]**3<=E<(bs[3]+1)**3
        phys=physical[E,A];sample=None
        if phys[0]:
            p,n,q,t=phys[:4];sample=dict(lower=carrier(p,A,3),reflected=carrier(n,A,q))
            assert p+n==E and q<t and n==q*t
        assert T[0]==sum(phys[4:])
        screens={}
        for i,name in enumerate(SCREENS):
            ii=field('C',1+i);cc=field('C',5+i);fi=field('C',9+i);fc=field('C',13+i)
            # Identical atom-level tick floor/ceil and multiplicity paths imply exact integer identities.
            assert all(ii[k]==T[k]+fi[k] and cc[k]==T[k]+fc[k] for k in range(9))
            assert maxowners[i]<=(E-A)//((bs[i]+1)*(bs[i]+1))
            if extinction:assert (fc[0]==0)==(bs[i]>=extinction)
            if bs[i]==bs[3]:assert fi==fc
            screens[name]=dict(B=bs[i],owner_ceiling=(E-A)//((bs[i]+1)*(bs[i]+1)),max_leaked_owner=maxowners[i],
                retained_owner_incidences=ii[0],one_charge_count=cc[0],false_owner_incidences=fi[0],false_one_charge_count=fc[0],
                Catalan_one_charge_cap=enclosure(cc,D,2),Catalan_incidence_cap=enclosure(ii,D,2),
                corrected_preopening_P2_count=cc[0]-fc[0],corrected_P2_ratio=enclosure([cc[k]-fc[k] for k in range(9)],D,2),
                leak_sample=witnesses.get((E,A,i)))
        wvtab={str(w):waves[E,A,w] for w in (720,30030,60060)}
        assert all(c['physical_prime_pairs']==field('T',18)[0] for c in wvtab.values())
        weights={name:enclosure(T,D,i) for i,name in enumerate(ALPHAS)}
        extra=None
        if E<=724:
            x=small_exact(E,A,y)
            for i,val in enumerate(x):
                assert F(interval(T,i)[0],interval(D,i)[1])<=val<=F(interval(T,i)[1],interval(D,i)[0])
            extra=list(map(str,x))
        if D[0]:
            lo,hi=interval(T,2);L,U=interval(D,2)
            assert 2*hi<L or 2*lo>U
            below=2*hi<L;item=dict(E=E,A=A,below_half=below,ratio=weights['alpha_2_catalan'])
            all_nonempty.append(item)
            if A==PRIMARY[E] and E in PRIM:base_nonempty.append(item)
            if E>=223092870:high_nonempty.append(item)
        else:below=None
        if A==PRIMARY[E]:
            R=str(E%12);regimes.setdefault(R,[0,0,0,0])
            regimes[R][0]+=field('T',18)[0]
            for j,w in enumerate((720,30030,60060)):
                old=worst_local[w];v=waves[E,A,w]
                worst_local[w]=(old[0]+v['wave_rounded_lower'],old[1]+v['physical_prime_pairs'])
                regimes[R][1+j]+=v['wave_rounded_lower']
        q0=next(q for q in range(y+1,2*y+1) if all(q%t for t in range(2,isqrt(q)+1)))
        geometric_B=isqrt((E-A)//q0)
        assert q0*(geometric_B+1)*(geometric_B+1)>E-A and extinction<=geometric_B
        rows[f'{E}@{A}']=dict(uniform_for_this_geometry_safe_B=geometric_B,first_owner_prime=q0,E=E,A=A,primary=A==PRIMARY[E],positive_tail=[A,E//2],y=y,
            supply=D[0],physical_P2=T[0],physical_prime_pairs=field('T',18)[0],
            physical_squares=field('T',19)[0],physical_triples=field('T',20)[0],
            reflected_P2_raw_rail_counts=dict(zip(('R1','R5','R7','R11'),phys[4:])),
            physical_sample=sample,weights=weights,below_half=below,cofactor_screens=screens,
            first_extinction_B_at_or_above_smallest_screen=max(min(bs),extinction),
            maximal_leaking_cofactor_min_factor_witness=witness(E,A,wp,wq,wu,wv) if wp else None,
            wave_local=wvtab,small_exact_ratio=extra)
    final=rows[f'223092870@{A19}'];cal=rows[f'77597520@{A19}']
    # Exact local v23 counts crosscheck archived on these same (E,A) fibers.
    assert (cal['supply'],cal['physical_P2'],cal['physical_prime_pairs'])==(787493,378287,369092)
    assert F(cal['weights']['alpha_2_catalan'][0])>=F('0.4810001023') and F(cal['weights']['alpha_2_catalan'][1])<=F('0.4810001030')
    def show(v):return '['+', '.join(v)+']'
    ss={k:f"{v['false_owner_incidences']} false incidences; {v['false_one_charge_count']} false unique; cap {show(v['Catalan_one_charge_cap'])}" for k,v in final['cofactor_screens'].items()}
    N,D=worst_local[720]
    shared=dict(kernel_uint16_small_uint32_lpf_hardened=True,max_E_tested=max(TARGETS),
      anchored_tail_p2_share_at_23_primorial=show(final['weights']['alpha_2_catalan']),
      anchored_tail_p2_below_half_all_tested=all(i['below_half'] for i in all_nonempty),
      triple_cofactor_leakage_reduction_by_B=ss,wavelocal_g2_goldbach_retention_pct=str(F(100*N,D)),
      tail_decay_alpha_sensitivity_E77M={k:show(v) for k,v in cal['weights'].items()},
      w2_guards=['Finite positive tail and eta=2; different E or bisection changes the measure.',
          'Strict half holds on all listed base targets and both nonempty 23#-family anchors. Some +2/+4 early offsets exceed one half.',
          'The pre-opening source triple correction counts leaked q*u*v from prime sources; cube-root cofactor screening leaves a finite allowed window.',
          'The G2 key is the integer retained percentage on primary targets at width 720; second anchor rows are not pooled. General rational source masses are kept unrounded.',
          'The two literal large anchors yield empty tails at earlier small targets. Empty denominators are recorded and excluded from inequalities.'])
    details=dict(schema='SAITO_S24_W2',evidence_class='finite_exact_and_directed_rational',
        cap_input_target_label_queries=0,stage_order=['cap_and_triple_source_correction','commit_sha256','rank_moments','direct_squarecutoff_opening','independent_fixed_gpf_F34'],
        dtype_mutations={'source_257_at_cap_127':'stored_257_clear; old_1_rejected','small_limit':65535,'lpf_65537_squared':'65537 retained; old low 16 bits = 1','lpf_limit':4294967295},
        anchor_selection='Primary v23 progression, largest primorial target fixes 2*19#; both requested anchors retained where A<=floor(E/2).',
        both_literal_anchors_geometry_outside_window=[dict(E=e,A=a) for e in TARGETS for a in (A19,2*A19) if a>e//2],
        weight_units='common factor 2, tick scale 2^88, eta=2 fixed; midpoint orientation lower odd prime p and reflected y-rough E-p',
        sealed_source_stream_sha256=sha256(raw['cap']).hexdigest(),stream_sha256={k:sha256(x).hexdigest() for k,x in raw.items()},
        below_half_all_nonempty=all(i['below_half'] for i in all_nonempty),below_half_base_progression=all(i['below_half'] for i in base_nonempty),
        below_half_all_23hash=all(i['below_half'] for i in high_nonempty),nonempty_over_half=[i for i in all_nonempty if not i['below_half']],
        pooled_primary_wave_results={str(w):dict(certified=n,observed=d,retention_pct=str(F(100*n,d))) for w,(n,d) in worst_local.items()},
        primary_goldbach_counts_by_E_mod12_then_wave_width_720_30030_60060=regimes,
        covered_targets=TARGETS,rows=rows,shared=shared)
    return shared,details

def produce(raw):
    shared,detail=analyze(raw)
    for name,data in [('shared.json',shared),('RESULTS.json',detail)]:
        (HERE/name).write_text(json.dumps(data,sort_keys=True,indent=2)+'\n')
    with (HERE/'integer_tables.txt.gz').open('wb') as out:
        with gzip.GzipFile(filename='',mode='wb',fileobj=out,mtime=0,compresslevel=9) as gz:
            for stage in ('cap','geode','open','fixed'):gz.write(raw[stage])

if __name__=='__main__':
    checked_seal()
    produce(run_native(('cap','geode','open','fixed')))
    print('W2 verified four prospective cofactor caps and source-triple corrections, integer G2 waves, square-cutoff openings and fixed-GPF parity through 23#+4.')
