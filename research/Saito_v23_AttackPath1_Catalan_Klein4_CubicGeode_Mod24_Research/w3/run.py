"""Build the physical mod-24 ring, primorial supports and cofactor-mask receipts."""
import argparse
from fractions import Fraction as F
import gzip
from hashlib import sha256
import json
from math import comb,gcd,isqrt,prod
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from t5 import ELLS,bank,measure,pricing

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
SEAL='178d6b831d743d2d109f6f201629b5a21d2244f821aaa7a24cac30f2aedabe5e'
UNITS=(1,5,7,11,13,17,19,23)
LEFT=(1,7,13,19,5,11,17,23)
RIGHT=(5,11,17,23,7,13,19,25)
SPECIES=('unit','P-A','P-B','SQ-A','SQ-B','SQ/SQ','C-A','SQ-A/C-A','SQ-B/C-A','C/C','P/SQ','P/C','SQ/C','P/SQ/C')
RAILS=('P_Lower','R1','R5','R7','R11')

def checkseal():
    p=ROOT/'FORECAST_COMMITMENTS.txt'
    if sha256(p.read_bytes()).hexdigest()!=SEAL:raise ValueError('forecast commitment mismatch')
    for line in p.read_text().splitlines():
        h,f=line.split('  ',1)
        if sha256((ROOT/f).read_bytes()).hexdigest()!=h:raise ValueError(f)

def g2(a,b):
    R=a+b
    return 9*sum((-1)**i*comb(R,i) for i in range(6))+comb(a,2)*comb(b,2)*(R-5)

def lane(v):
    assert len(v)==357,len(v)
    pairs,win,one,two,hi,sl,sr=v[:7];ab=v[7:11];rank=v[11:111];spe=v[111:307];half=v[307:]
    num=sum(g2(i//10,i%10)*a for i,a in enumerate(rank));low=max(0,-(-num//9))
    assert sum(spe)==sum(ab)==sum(rank)==pairs==one+two+hi+win and rank[0]==win==spe[15] and low<=win
    assert sum(half)>=one+2*two and ab[0]>=win+one+two
    return dict(pairs=pairs,PP=win,P2_and_P=one,P2_and_P2=two,higher=hi,square_left=sl,square_right=sr,absorber_neither_right_left_both=ab,
        species_by_arms={f'{SPECIES[i//14]}|{SPECIES[i%14]}':a for i,a in enumerate(spe) if a},rank_by_arms={f'{i//10},{i%10}':a for i,a in enumerate(rank) if a},
        P2_factor_subfamilies_by_arm={f'{("L","R")[i//25]}:{RAILS[i%25//5]}*{RAILS[i%5]}':a for i,a in enumerate(half) if a},
        g2_numerator=num,g2_denominator=9,integer_lower=low,retained_q=str(F(low,win)) if win else None)

def paired(ls):
    res={}
    for key,a in [('C',ls[:4]),('T',ls[4:]),('Wminus_C',[ls[1],ls[3]]),('interior_T',ls[4:7]),('seam_T',[ls[7]])]:
        num=sum(v['g2_numerator'] for v in a);p=sum(v['PP'] for v in a);lo=max(0,-(-num//9));split=sum(x['integer_lower'] for x in a)
        res[key]=dict(pairs=sum(v['pairs'] for v in a),PP=p,pooled_geode_num=num,pooled_geode_lower=lo,sum_face_bounds=split,retained_fraction=str(F(lo,p)) if p else None,
            strict_P2_and_P=sum(v['P2_and_P'] for v in a),double_strict_P2=sum(v['P2_and_P2'] for v in a),higher=sum(v['higher'] for v in a),
            absorber_T_gt_1=sum(v['pairs']-v['absorber_neither_right_left_both'][0] for v in a))
    return res

def localized(v):
    assert len(v)==10
    return {name:dict(low=v[k],nonempty_waves=v[2+k],positive_floor_waves=v[4+k],true_winners=v[6+k],waves_two_or_more_winners=v[8+k],retained=str(F(v[k],v[6+k])) if v[6+k] else None) for k,name in enumerate(('C','T'))}

def parse(text):
    ring={};stages={}
    for line in text.splitlines():
        k,*s=line.split();v=list(map(int,s))
        if k=='R':
            N,N1,pig,viol=v[:4];h=v[4:260];pc=v[260:268];sq=v[268:276];x=v[276:301];local=localized(v[301:]);assert N==N1==sum(h)==sum(x) and len(x)==25 and viol==0
            assert pc==[sum(c for m,c in enumerate(h) if m>>i&1) for i in range(8)]
            assert sum(c for m,c in enumerate(h) if m.bit_count()>=5)==pig
            L,U=24,24*(N+1)-1;squares={r:0 for r in (1,9)}
            for i in range(isqrt(L-1)+1,isqrt(U)+1):
                if i%2:squares[(i*i)%24]+=1
            assert sq==[squares[1],0,0,0,0,0,0,0]
            ring[N]=dict(waves=N,window=[L,U],halo=U+2,waves_with_at_least_five=pig,pigeonhole_failures=viol,occupancy_bitmasks=h,prime_per_unit_slot=pc,
                        unit_squares_per_slot=sq,all_odd_squares_per_residue=squares,cousin_winner_count_by_twin_winner_count=x,wavewise_G2=local,lanes=[])
        elif k=='L':
            N,i=v[:2];r=ring[N];assert len(r['lanes'])==i;r['lanes'].append(lane(v[2:]))
        elif k=='S':
            i,ret,j,nd=v[:4];r=stages.setdefault(i,{}).setdefault(ret,{'base':[],'kept':[]});which='kept' if nd else 'base';assert len(r[which])==j;r[which].append(lane(v[4:]))
        elif k=='X':
            i,ret,B,j,q,n=v[:6];stages[i][ret].update(B=B,j=j,q=q,compared_24_waves=n,next_source_erasures=v[6:14],wavewise_G2_base=localized(v[14:24]),wavewise_G2_kept=localized(v[24:34]),physical_T5_retained_by_lane=v[34:42]);assert len(v)==42
        else:raise ValueError(k)
    for N,r in ring.items():
        assert len(r['lanes'])==8;r['combined']=paired(r['lanes']);assert r['lanes'][1]['square_left']==r['lanes'][1]['square_right']==r['lanes'][3]['square_left']==r['lanes'][3]['square_right']==0
    ref=ring[10000];assert (ref['combined']['C']['PP'],ref['combined']['T']['PP'],ref['waves_with_at_least_five'],ref['unit_squares_per_slot'][0])==(2483,2499,201,162)
    summary=[]
    for stage,pair in stages.items():
        a,b=pair[0],pair[1];W=a['B']//4;qs=[int(x) for x in bank(40)[:stage]];assert prod(qs)==W and a['q']==int(bank(40)[stage]);assert b['j']==a['j']+a['q'] and b['compared_24_waves']==a['B']//24
        vals={}
        for r in (a,b):
            r['combined_base']=paired(r['base']);r['combined_kept']=paired(r['kept'])
            for i in range(8):assert r['base'][i]['pairs']-r['kept'][i]['pairs']==r['next_source_erasures'][i]
        for key in ['C','T','Wminus_C','interior_T','seam_T']:
            A,B=a['combined_kept'][key],b['combined_kept'][key];assert A['pairs']==B['pairs'];H=A['pairs']-A['PP'];H1=B['pairs']-B['PP'];assert B['PP']-A['PP']==H-H1
            vals[key]=dict(masked_capacity=A['pairs'],S_initial=A['PP'],H_initial=H,S_return=B['PP'],H_return=H1,S_delta=B['PP']-A['PP'])
        for key in ('T','C'):assert a['combined_base'][key]['pairs']==4*prod(x-2 for x in qs if x>=5)
        summary.append(dict(stage=stage,W=W,head=qs[-1],aligned_support=a['B'],wave_j=a['j'],return_wave=b['j'],next_q=a['q'],H=a['B']*a['j']-1,
            upper_physical_including_halo=(b['j']+1)*b['B']+1,return_total_identity=vals,slot_sets_compared_bytewise=True,base=a,returned=b))
    return ring,summary

def stage_t5(stages):
    import numpy as np
    ps=bank(max(r['upper_physical_including_halo']//r['next_q'] for r in stages)+5)
    for r in stages:
        q=r['next_q'];earlier=[p for p in ELLS if p<q]
        for kind in ('base','returned'):
            block=r[kind];L=block['j']*block['B'];U=L+block['B'];P=ps[int(np.searchsorted(ps,max(q+1,(L-4)//q))):int(np.searchsorted(ps,(U+4)//q,side='right'))];n=q*P;result={}
            for name,lo,h,ids in [('T',n-np.where(n%6==1,2,0),2,slice(4,8)),('C',n-np.where(n%6==5,4,0),4,slice(0,4))]:
                use=(L<=lo)&(lo<U);steps=pricing(use,lo,h,earlier,q,P);c0=int(use.sum());final=steps[-1][1]-steps[-1][2] if steps else c0
                by_lane=block['physical_T5_retained_by_lane'][ids];assert sum(by_lane)==final
                result[name]=dict(q=q,earlier=earlier,initial=c0,retained=final,physical_source_counts_by_lane=by_lane,steps=steps)
            block['T5']=result

def independent_species(ring):
    from collections import Counter
    N=10000;U=24*(N+1)+1;small=list(range(U+1));cache={};wave_values=[[0,0] for _ in range(N+1)]
    for p in range(2,isqrt(U)+1):
        if small[p]==p:
            for k in range(p*p,U+1,p):
                if small[k]==k:small[k]=p
    def parts(m):
        if m in cache:return cache[m]
        n=m;fs=[]
        while n>1:
            p=small[n];e=0
            while n%p==0:e+=1;n//=p
            fs.append((p,e))
        singles=sum(e==1 for _,e in fs);even=sum(e%2==0 for _,e in fs);odd=sum(e%2==1 and e>1 for _,e in fs)
        if not even and not odd:k=1 if len(fs)==1 else 2
        elif not singles and not odd:k=5 if even>1 else (3 if fs[0][1]==2 else 4)
        elif not singles and not even:k=9 if odd>1 else (6 if fs[0][1]==3 else 7 if fs[0][1]==5 else 8)
        else:k={(True,True,False):10,(True,False,True):11,(False,True,True):12,(True,True,True):13}[bool(singles),bool(even),bool(odd)]
        rank=sum(p*p<=m for p,_ in fs);ab=any(e>1 for _,e in fs)
        pair=None
        if singles==len(fs)==2:
            tags=['P_Lower' if p<=5 else 'R'+str(p%12) for p,e in fs];pair='*'.join(tags)
        cache[m]=(SPECIES[k],rank,ab,pair);return cache[m]
    for i,(l,r) in enumerate(zip(LEFT,RIGHT)):
        sp=Counter();rnk=Counter();ab=Counter();rails=Counter()
        for t in range(1,N+1):
            x,y=parts(24*t+l),parts(24*t+r);sp[x[0]+'|'+y[0]]+=1;rnk[f'{x[1]},{y[1]}']+=1;ab[2*x[2]+y[2]]+=1
            wave_values[t][i//4]+=g2(x[1],y[1])
            if x[3]:rails['L:'+x[3]]+=1
            if y[3]:rails['R:'+y[3]]+=1
        ref=ring[N]['lanes'][i]
        assert dict(sp)==ref['species_by_arms'] and dict(rnk)==ref['rank_by_arms'] and dict(rails)==ref['P2_factor_subfamilies_by_arm'] and [ab[j] for j in range(4)]==ref['absorber_neither_right_left_both']
    for k,key in enumerate(("C","T")):
        assert sum(max(0,-(-v[k]//9)) for v in wave_values)==ring[N]["wavewise_G2"][key]["low"]
    return dict(waves=N,wavewise_G2_disagreements=0,pairs=8*N,arm_occurrences=16*N,distinct_physical_addresses=len(cache),rank_species_absorber_semiprime_labels_disagreements=0)

def independent_ring(ring):
    # One independently generated prime table. This pass never factors, assigns ranks, or invokes C++.
    ps=bank(24*4200001+1);p=bytearray(24*4200001+2)
    import numpy as np
    view=np.frombuffer(p,dtype=np.uint8);view[ps]=1
    result=[]
    for N,r in ring.items():
        counts=[int(np.count_nonzero(view[24+a:24*(N+1)+a:24]&view[24+b:24*(N+1)+b:24])) for a,b in zip(LEFT,RIGHT)]
        assert counts==[l['PP'] for l in r['lanes']];result.append(dict(N=N,eight_direct_prime_pair_counts=counts))
    return result

def carrier_cards():
    values=[25,29,31,35,49,175,1215,4725,100800023,100800025,1280359081]
    ps=bank(isqrt(max(values)));cards=[]
    for m in values:
        remainder=m;parts=[]
        for q0 in ps:
            q=int(q0)
            if q>remainder//q:break
            if remainder%q:continue
            e=0
            while remainder%q==0:e+=1;remainder//=q
            parts.append((q,e))
        if remainder>1:parts.append((remainder,1))
        q=parts[0][0];u,rem=divmod(m,q);r=m%24;t=m//24
        R=prod(p for p,e in parts if e==1);C=prod(p for p,e in parts if e>=3 and e%2);S=prod(p**((e-(3 if e%2 else 0))//2) for p,e in parts if e>=2)
        assert prod(p**e for p,e in parts)==m==24*t+r==q*u+rem==R*S*S*C**3==(R*C)*(S*C)**2
        cards.append(dict(address=m,physical_modulus=24,t_wave=t,r_slot=r,q=q,u_cof=u,rem=rem,source_is_proper=q<=m//q,
                          prime_powers=parts,R=R,S=S,C=C,A_squarefree=R*C,T=S*C))
    return cards

def fmt_pct(q):
    q=F(q)*100;return str(q)

def emit(path,data):path.write_text(json.dumps(data,sort_keys=True,indent=2)+'\n')

def main():
    checkseal()
    with TemporaryDirectory() as td:
        exe=Path(td)/'walk';subprocess.run(['c++','-O3','-std=c++17',str(HERE/'ring.cpp'),'-o',str(exe)],check=True)
        t=subprocess.check_output([str(exe)],text=True)
    ring,stages=parse(t);stage_t5(stages);species_check=independent_species(ring);control=independent_ring(ring);T=measure();top=T['frames'][-1];ss=top['summary'];GG=ss['C']['gram'];key=stages[-1]['base']['combined_base']['C']
    with (HERE/'t5_frames.json.gz').open('wb') as f,gzip.GzipFile(filename='',mode='wb',fileobj=f,mtime=0,compresslevel=6) as z:z.write((json.dumps(T,sort_keys=True,separators=(',',':'))+'\n').encode())
    guards=['Square lock covers the eight units modulo 24. Unrestricted odd multiples of three square to slot 9.','R3 is the source-count threshold M>ceil(C_before/(ell-1)); cohort and face determine violations. The earlier 132 and 444 are reported for a distinct 39B support.','A seam is a choice of wave origin; erasing an edge also changes the cofactor denominator. The shared-seed and rotated equal-size face controls are reported separately.','Physical rank and all residual moments are post-opening; no uniform #118 or analytic prime-pair lower bound was established.']
    cross=dict(mod24_waves_tested=4200000,odd_squares_locked_to_slot_1_mod24_only=False,cousin_6k1_6k5_zero_seam_crossings=True,pigeonhole_5plus_primes_forces_cousin_violations=0,pure_W_minus_pairs_7_11_and_19_23_zero_squares=True,
        t5_single_window_r3_violations_twin_vs_cousin24={'twin_6kpm1':ss['T']['r3'],'cousin_mod24_interior':ss['C']['r3']},
        multi_anchor_t5_j_ell_cancel_pct={f'ell_{ell}':fmt_pct(q) for ell,q in zip(ELLS[:4],GG['cancellation'][:4])},multi_anchor_gram_variance_bound=str(GG['upper_integer_sqrt'])+'/'+str(GG['B']),
        p5_2d_diag_m2_bilateral_cousin24_survival_pct=fmt_pct(key['retained_fraction']),w3_guards=guards)
    emit(HERE/'crosscheck.json',cross)
    obj=dict(evidence_class='POST_OPENING_EXACT_PHYSICAL_SQUARE_CUTOFF_AND_FINITE_GRAM',seal_sha256=SEAL,slots=UNITS,lanes=list(zip(LEFT,RIGHT)),
        full_rail_census=ring,independent_prime_pair_parity=control,independent_small_factorization_check=species_check,carrier_witnesses=carrier_cards(),growing_supports=stages,T5_common_anchor_primes=T['anchors'],
        all_odd_square_claim_unrestricted=False,unit_squares_locked_to_slot_1_mod24=True,square_field_scope='The unrestricted field is false; exactly the roots coprime to 6 among odd roots square to 1 modulo 24.',G2_control={'at_3_3_bonf':g2(3,3),'with_triangular_base':9},crosscheck=cross,
        short_T5=[dict(window=f['window'],R3={k:v['r3'] for k,v in f['summary'].items()},rotations=f['rotated_three_lane_r3'],
                     C_gram=f['summary']['C']['gram'],T_gram=f['summary']['T']['gram'],depth2_holdout={k:[a['strict_test_improvement'] for a in z['held_out_depth2_model']] for k,z in f['depth_band'].items()}) for f in T['frames']])
    emit(HERE/'receipt.json',obj);print('W3 verified 4,200,000 waves, 7 native primorial schedules, 6 aligned T5 frames, 24 cofactor anchors and independent bilateral prime scans.')
if __name__=='__main__':main()
