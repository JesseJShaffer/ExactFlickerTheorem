"""Exact anchored one-arm Goldbach transport. Each bit is an odd physical address."""
import argparse
from bisect import bisect_left, bisect_right
from math import isqrt
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
BINARY = bytes.maketrans(bytes([0,1]),b'01')

def bitmap(flags, reverse=False):
    digits=flags.translate(BINARY)
    return int(digits if reverse else digits[::-1], 2) if digits else 0

def odd_interval(lo,hi):
    left=max(0,lo//2)
    right=(hi+1)//2
    return 0 if right<=left else ((1<<(right-left))-1)<<left

def prime_flags(endpoint):
    count=(endpoint+1)//2
    flags=bytearray([1])*count
    flags[0]=0
    for p in range(3,isqrt(endpoint)+1,2):
        if flags[p//2]:
            j=p*p//2
            flags[j::p]=bytes((count-1-j)//p+1)
    return flags

def tag_array(size,primes):
    tags=bytearray(size)
    for p in primes:
        j=p*p//2
        tags[j::p]=bytes([1])*((size-1-j)//p+1)
    return tags

def indicator(values,predicate):
    table=bytes(int(predicate(v)) for v in range(256))
    return values.translate(table)

def reflected(reverse_bits, length, midpoint):
    # x=2i+1 -> p=2(M-1-i)+1. Handle both possible reference lengths.
    shift=length-midpoint
    return reverse_bits>>shift if shift>=0 else reverse_bits<<(-shift)

def semiprime_capacity(E,lo,hi,y,base,by3):
    """Upper bound for rejected primes after proper head: actual prime cofactors, admissible stationary phase."""
    if hi<lo: return 0
    total=0
    for p in base[bisect_right(base,y):bisect_right(base,isqrt(hi))]:
        low=max(p,(lo+p-1)//p);high=hi//p
        if low>high:continue
        for residue,ps in by3.items():
            if (E-p*residue)%3:
                total+=bisect_right(ps,high)-bisect_left(ps,low)
    return total

def turnover(d0,w0,d1,w1,div3):
    shared=d0&d1
    pers=(w0&w1).bit_count()
    gained=w1&shared&~w0
    lost=w0&shared&~w1
    rel=gained.bit_count();blk=lost.bit_count()
    ent=(w1&~shared).bit_count();ext=(w0&~shared).bit_count()
    cc=(shared&~(w0|w1)).bit_count()
    assert shared.bit_count()==pers+rel+blk+cc
    assert w1.bit_count()-w0.bit_count()==rel-blk+ent-ext
    return dict(retained_prime_carriers=shared.bit_count(),persist=pers,
                release=rel,block=blk,entrant_winners=ent,exit_winners=ext,
                both_composite_distinct_LPF=cc,released_from_owner3=(gained&div3).bit_count())

def run_ladder(H,kmax):
    # H is the pinned upper-bank scale. E_i=2M_i=2(H+i).
    end=2*(H+kmax-1)
    max_low=H+kmax-2
    flags=prime_flags(end)
    pp=bitmap(flags);pr=bitmap(flags,True);total=len(flags)
    # Odd address p=2i+1: each mod-12 prime rail fixes i mod 6.
    unit_pattern=((1 << (6*((total+5)//6)))-1)//63
    mod12_masks={u:unit_pattern<<((u-1)//2) for u in (1,5,7,11)}
    z=isqrt(isqrt(max_low))
    minz=isqrt(isqrt(H-1))
    ys={stop:3*isqrt(H+stop-2)//4 for stop in [min(30,kmax),kmax]}
    max_base=max(isqrt(max_low),max((H+stop-2)//(y+1) for stop,y in ys.items()))
    base=[p for p in range(3,max_base+1,2) if flags[p//2]]
    by3={r:[p for p in base if p%3==r] for r in (1,2)}
    del flags
    nlow=(max_low+1)//2
    proper3=tag_array(nlow,[3])
    own3=bitmap(proper3,True)
    owner13=bitmap(tag_array(nlow,[p for p in base if p<=13]),True)
    cut_masks={}
    for stop,y in ys.items():
        B=H+stop-2
        assert (y+1)**3>B and max_base>=B//(y+1)
        cut_masks[stop]=bitmap(indicator(tag_array(nlow,[p for p in base if p<=y]),lambda h:h==0),True)
    head_data={}
    for zz in range(minz,z+1):
        head=tag_array(nlow,[p for p in base if p<=zz])
        hits=bytearray(nlow)
        inc=bytes(min(255,i+1) for i in range(256))
        for p in base:
            if p<=zz or p*p>max_low: continue
            j=p*p//2
            hits[j::p]=hits[j::p].translate(inc)
        for p in range(len(head)): # mask every struck small-owner address, including nonunit lower x != 3
            if head[p]:hits[p]=4
        # Up to O(1) changes in z near a boundary: any valid current x obeys h<=3 after the head.
        head_data[zz]=[bitmap(indicator(hits,lambda h,k=k:h==k),True) for k in range(4)]
    # Restrict the old physical anchor to [H,2H); subsequent frames cannot bring in new upper primes.
    fixed=pp&odd_interval(H,2*H-1)
    frozen={}
    for stop in ys:
        last=H+stop-1
        low=max(last+1,2*last-3*last//4,H)
        high=min(2*H-3,2*H-H//4)
        band=fixed&odd_interval(low,high)
        frozen[stop]=(band,band&(reflected(pr,total,H)|reflected(owner13,nlow,H)),low,high)
    rows=[]; prev={}; running={}
    for i in range(kmax):
        M=H+i;E=2*M
        xr=reflected(pr,total,M)
        global_d=pp&odd_interval(M+1,E-3)
        full=global_d&xr
        core=fixed&global_d&odd_interval(E-3*M//4,E-M//4)
        core0=fixed&global_d&odd_interval(E-3*H//4,E-H//4)
        both=global_d&odd_interval(M+1,3*E//4)
        def full_coordinate_core(span):
            bottom,top=span//4,3*span//4
            # Both the fixed upper g and moving lower E-g lie in C(span).
            return odd_interval(max(bottom,E-top),min(top,E-bottom))
        native_span=2*H-2
        original_slots=fixed&global_d&odd_interval(H,2*H-3)
        native_fixed=original_slots&full_coordinate_core(native_span)
        native_reset=original_slots&full_coordinate_core(E-2)
        carriers={'global':global_d,'fixed_R':global_d&fixed,'pinned_H_core':core0,'moving_M_core':core,'both_in_CE':both,'native_fixed_span':native_fixed,'native_reset_span':native_reset}
        winner={key:d&xr for key,d in carriers.items()}
        counts={key:val.bit_count() for key,val in winner.items()}
        geo=[M//4,3*M//4]
        overlap=[M//4,3*(M-1)//4]
        layers=[reflected(b,nlow,M)&global_d for b in head_data[isqrt(isqrt(M-1))]]
        nk=[a.bit_count() for a in layers]
        assert nk[0]==counts['global']
        m0=sum(nk);m1=nk[1]+2*nk[2]+3*nk[3];m2=nk[2]+3*nk[3]
        assert 3*counts['global']==3*(m0-m1)+2*m2+nk[2]
        result=dict(M=M,E_mod_12=E%12,witness_counts=counts,full_fourth_root=[m0,m1,m2,nk[2]],
                    cold_floor=max(0,m0-m1),moving_core_inclusive=geo,anchor={})
        result['mod12_pairs']={name:{f'{u},{(E-u)%12}':(winner[name]&mask).bit_count()
                                    for u,mask in mod12_masks.items()}
                               for name in ('global','moving_M_core')}
        for name,parts in result['mod12_pairs'].items():
            assert sum(parts.values())==counts[name]
        for stop,(band,bank,lo,hi) in frozen.items():
            if i>=stop:continue
            xlo=E-hi;xhi=E-lo
            assert band & ~core == 0 and bank & ~band == 0
            clear=bank&reflected(cut_masks[stop],nlow,M)
            cap=semiprime_capacity(E,xlo,xhi,ys[stop],base,by3)
            wbank=(bank&xr).bit_count()
            a1=(layers[2]&bank).bit_count();a2=(layers[3]&bank).bit_count()
            corrected=m0-m1+a1+2*a2
            # Independent lower bounds. The second replaces a sub-bank's cheap first-order floor.
            subcold=(layers[0]&bank).bit_count()-(layers[2]&bank).bit_count()-2*(layers[3]&bank).bit_count()
            # Compute the same quantity without target primality: sub-bank K0 minus K1.
            sh=[(b&bank).bit_count() for b in layers]
            scold=sum(sh)-(sh[1]+2*sh[2]+3*sh[3])
            assert scold==subcold
            sfloor=max(0,clear.bit_count()-cap)
            mixed=m0-m1-scold+sfloor
            bound=max(0,m0-m1,corrected,mixed,sfloor)
            assert 0<=sfloor<=wbank and bound<=counts['global']
            result['anchor'][str(stop)]=dict(core_upper_interval=[lo,hi],
                common_fixed_prime_addresses=band.bit_count(),anchor_reservoir=bank.bit_count(),
                common_core_W=(band&xr).bit_count(),reservoir_W=wbank,
                semiprime_head=ys[stop],after_head=clear.bit_count(),
                tail_cap=cap,reservoir_floor=sfloor,partial_geode_credit=a1+2*a2,
                hybrid_full_floor=bound,anchor_only_credit_full_floor=corrected)
        if H<=4000:
            def elementary_prime(n):
                return n>=2 and all(n%t for t in range(2,isqrt(n)+1))
            direct=[p for p in range(M+1,E-2) if elementary_prime(p) and elementary_prime(E-p)]
            assert len(direct)==counts['global']
            checked=sum(H<=p<2*H and M//4<=E-p<=3*M//4 for p in direct)
            assert checked==counts['moving_M_core']
        if prev:
            result['core_geometry_prev_transition']=dict(common_all_naturals=max(0,overlap[1]-overlap[0]+1),
                                                         previous_all_naturals=3*(M-1)//4-(M-1)//4+1)
            result['turnover']={}
            div3=reflected(own3,nlow,M-1)
            for key in carriers:
                tr=turnover(prev['carriers'][key],prev['winner'][key],carriers[key],winner[key],div3)
                if key in ('pinned_H_core','moving_M_core','both_in_CE') and (E-2)%6==2:
                    assert tr['persist']==0 and tr['released_from_owner3']==tr['release']
                if key=='global' and (E-2)%6==2:
                    # Unique possible exception to a stationary twin in this phase is (3,5).
                    assert tr['persist']==((pp>>((E-5)//2))&1)
                    assert tr['released_from_owner3']==tr['release']
                result['turnover'][key]=tr
        for key,w in winner.items():
            running[key]=running.get(key,w)&w
        result['survive_since_anchor']={key:b.bit_count() for key,b in running.items()}
        rows.append(result)
        prev=dict(carriers=carriers,winner=winner)
    def summary(stop):
        seq=rows[:stop]; group={}
        for phase in (0,2,4,None):
            chosen=[r for r in seq if phase is None or r['E_mod_12']%6==phase]
            if not chosen:continue
            def mn(f): return min(f(r) for r in chosen)
            group[str(phase) if phase is not None else 'all']=dict(
                frames=len(chosen),min_full_W=mn(lambda r:r['witness_counts']['global']),
                min_fixed_R_W=mn(lambda r:r['witness_counts']['fixed_R']),
                min_moving_core_W=mn(lambda r:r['witness_counts']['moving_M_core']),
                min_native_fixed_span_core_W=mn(lambda r:r['witness_counts']['native_fixed_span']),
                min_native_reset_span_core_W=mn(lambda r:r['witness_counts']['native_reset_span']),
                min_static_lower_core_W=mn(lambda r:r['witness_counts']['pinned_H_core']),
                min_frozen_core_W=mn(lambda r:r['anchor'][str(stop)]['common_core_W']),
                stationary_witness_intersection_at_end=seq[-1]['survive_since_anchor']['moving_M_core'] if phase is None else None,
                min_cold_floor=mn(lambda r:r['cold_floor']),
                min_anchored_partial_credit_floor=mn(lambda r:r['anchor'][str(stop)]['anchor_only_credit_full_floor']),
                min_hybrid_floor=mn(lambda r:r['anchor'][str(stop)]['hybrid_full_floor']),
                min_a_priori_reservoir_floor=mn(lambda r:r['anchor'][str(stop)]['reservoir_floor']))
        return group
    return dict(H=H,k=kmax,fixed_R_half_open=[H,2*H],rows=rows,
                summaries={str(s):summary(s) for s in ys})

def main():
    pa=argparse.ArgumentParser(description=__doc__)
    pa.add_argument('--write',action='store_true');args=pa.parse_args()
    data={'ladders':[run_ladder(H,k) for H,k in [(342,120),(3319,4),(2097153,120),(37781386,120)]]}
    dest=HERE/'receipt.json'
    if args.write:dest.write_text(json.dumps(data,separators=(',',':'))+'\n')
    else:assert json.loads(dest.read_text())==data
    print('Global and anchored PA-PA turnover, cold floors, and hybrid certificates verified.')

if __name__=='__main__':main()
