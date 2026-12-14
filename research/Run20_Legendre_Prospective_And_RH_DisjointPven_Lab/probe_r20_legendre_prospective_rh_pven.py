"""Run 20. Seal every square-shell forecast before opening its physical audit."""
import hashlib
import importlib.util
import json
import math
import subprocess
import sys
from decimal import Decimal
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BLOCKS20 = ((4000, 4063), (4064, 4127), (10000, 10099))
DELTAS20 = ((3,20), (1,4), (7,20), (1,2))
PIN20 = '971b2f96fe67ce58cfeb149c79ec7396445279a7'


def _load19():
    if not sys.dont_write_bytecode:
        raise RuntimeError("Run the lab with python3 -B")
    path = ROOT / 'research/Run19_RH_GRH_ERH_FullBarrage_Lab/probe_r19_rh_grh_erh_full_barrage.py'
    spec = importlib.util.spec_from_file_location('physical_run19', path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


r19 = _load19()
r18 = r19.r18
b_pulse_z = r18.b_pulse_z


def serial20(v):
    if isinstance(v,np.integer):
        return int(v)
    if isinstance(v,np.ndarray):
        return v.tolist()
    if isinstance(v,np.bool_):
        return bool(v)
    if isinstance(v,Fraction):
        return str(v)
    raise TypeError(type(v).__name__)


def bytes20(v):
    return json.dumps(v,sort_keys=True,separators=(',',':'),allow_nan=False,default=serial20).encode()


def hash20(v):
    return hashlib.sha256(v).hexdigest()


@lru_cache(maxsize=None)
def log20(v):
    """Outward integer endpoints for log(v) in units of one trillionth."""
    # Decimal.ln is correctly rounded; step one ulp in both directions.
    u=Decimal(v).ln()
    lo=Fraction(u.next_minus())*1000000000000
    hi=Fraction(u.next_plus())*1000000000000
    return lo.numerator//lo.denominator, -(-hi.numerator//hi.denominator)


@lru_cache(maxsize=None)
def bt20(w):
    return w if w<2 else 2*w*1000000000000//log20(w)[0]


@lru_cache(maxsize=None)
def rs20(x):
    assert x>=17
    a,b=log20(x)
    # Integral lower and upper for pi(x) from the two explicit global bounds.
    return x*1000000000000//b+1, 125506*x*10000000//a


def mul_int20(v,n):
    t=1
    for _ in range(n):
        t*=v
    return t


def split20(n,a,b):
    limit=mul_int20(n,b-a)
    l,h=0,n+1
    while l+1<h:
        m=(l+h)//2
        if mul_int20(m,b)<=limit:
            l=m
        else:
            h=m
    return l


class PrefixCaps20:
    """Inclusive ranks of a fixed set of earlier-cofactor pulse exclusions."""
    def __init__(self,maximum):
        x=np.arange(maximum+1,dtype=np.int64)
        live=(x%2)==1
        self.rank={}
        for p in (3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61):
            live &= (b_pulse_z(x,p)==0)
            if p in (3,47,61):
                self.rank[p]=np.cumsum(live,dtype=np.int32)
        self.maximum=maximum


@lru_cache(maxsize=None)
def maxunit20(w):
    return max(sum((start+i)%12 in (1,5,7,11) for i in range(1,w+1)) for start in range(12))


def a2_predict20(n,sources,ranks):
    """Reads N and the source alphabet through N. No cofactor prime ranks."""
    from bisect import bisect_right
    z=math.isqrt(n)
    L=n*n
    U=L+2*n
    qs=np.array(sources[bisect_right(sources,z):bisect_right(sources,n)],dtype=np.int64)
    # Count four-rail offers independently from A1; allowing every potential
    # source pair gives the phase-free debit, since 2pq spans the entire shell.
    A12=possible_pairs=0
    for i,p0 in enumerate(qs):
        p=int(p0)
        if p*p*p>U:
            break
        qs2=qs[i:qs.searchsorted(math.isqrt(U//p),side="right")]
        den=p*qs2
        assert np.all(den>n)
        low=L//den
        r=low+1+low%2
        viable=(r>=qs2)&(den*r<=U)
        A12+=int(np.count_nonzero(viable & (b_pulse_z(r,3)==0)))
        possible_pairs+=len(qs2)
    x=L//qs
    y=U//qs
    w=(2*n+qs-1)//qs
    assert int(y.max())<=ranks.maximum and int(x.min())>=n>61*61
    bt=np.fromiter((bt20(int(i)) for i in w),np.int64)
    unit=np.fromiter((maxunit20(int(i)) for i in w),np.int64)
    rs=np.fromiter((rs20(int(b))[1]-rs20(int(a))[0] for a,b in zip(x,y)),np.int64)
    assert np.all(rs>=0)
    rail=ranks.rank[3][y]-ranks.rank[3][x]
    short47=ranks.rank[47][y]-ranks.rank[47][x]
    short61=ranks.rank[61][y]-ranks.rank[61][x]
    def cap(v):
        return int(v.sum())+A12
    baseline={'BT_raw_clipped_A12':cap(bt),'BT_raw_pure_joint':int(bt.sum())+possible_pairs,
              'unit_pure_joint':int(unit.sum())+possible_pairs,'unit_clipped_A12':cap(unit),
              'rail':cap(rail),'pulse47':cap(short47),'pulse61':cap(short61)}
    split=[]
    for a,b in DELTAS20:
        cut=split20(n,a,b)
        j=int(qs.searchsorted(cut,side="right"))
        band={}
        for name,v in [('BT',bt),('unit',unit),('RS',rs),('rail',rail),('prefix61',short61)]:
            band[name]=[int(v[:j].sum()),int(v[j:].sum())]
        # The Weierstrass lower bound concerns a complete-period survival
        # fraction. A valid upper for narrow owner hits uses a clipped union
        # bound on N odd slots, at most ceil(N/q) slots for each odd q.
        clipped_union=int(((n+qs[j:]-1)//qs[j:]).sum())
        split.append({'cut':cut,'wide_sources':j,'narrow_sources':len(qs)-j,'band':band,
                      'narrow_clipped_union':clipped_union,
                      'hybrid':{'wide_BT_narrow_union':A12+band['BT'][0]+clipped_union,
                                'wide_BT_narrow_unit':A12+band['BT'][0]+band['unit'][1],
                                'wide_BT_narrow_rail':A12+band['BT'][0]+band['rail'][1],
                                'wide_RS_narrow_rail':A12+band['RS'][0]+band['rail'][1],
                                'wide_min_BT_RS_narrow_rail':A12+int(np.minimum(bt[:j],rs[:j]).sum())+band['rail'][1]}})
    return {'N':n,'A12':A12,'phase_free_triple_offers':possible_pairs,'joint_caps':baseline,'splits':split}


# A1. Source-only additive prediction, followed separately by the independent physical audit.
def _a20_fanchor(n):
    a=j=1
    while a*(j+1)<=n:
        j+=1
        a*=j
    return j,a


def _a20_pulse(n,d):
    return n//d-(n-1)//d


def _a20_source_rails(qs,counts):
    ordered=[0,0,0,0,0]
    where={1:0,5:1,7:2,11:3,3:4}
    for q,x in zip(qs,counts):
        ordered[where[q%12]]+=x
    return {'R1_R5_R7_R11_NU3':ordered,'W_plus':ordered[0]+ordered[1],
            'W_minus_unit':ordered[2]+ordered[3],'W_minus_with_3':sum(ordered[2:])}


def predict20(block,sources):
    """Inclusive N range. sources is a verified pre-block prime prefix. Never query a destination."""
    import hashlib
    import json
    from bisect import bisect_right
    from math import isqrt
    import numpy as np
    begin,end=block
    L0=begin*begin
    max_u=end*end+end+end
    init=L0-1
    assert sources[0]==2 and int(sources[-1])<L0
    jF,F=_a20_fanchor(init)
    t0,r0=divmod(init,F)
    supply=[int(p) for p in sources[1:bisect_right(sources,end)]]
    # Admit source phase symbols even for as-yet-unborn rows. No value above
    # init is sampled: Euclidean division of init at the frozen factorial phase.
    powers=[]
    for i,p in enumerate(supply):
        d=p;e=1
        while d<=max_u:
            period=2*d
            a,b=divmod(F,period)
            carry,rem=divmod(t0*b+r0,period)
            assert init==period*(t0*a+carry)+rem
            phase=1+(d-rem-2)%period
            assert _a20_pulse(init+1+phase-d,period)==1
            powers.append([i,p,e,d,phase])
            e+=1;d*=p
    previous_z=isqrt(begin-1)
    rows=[]
    for n in range(begin,end+1):
        L=n*n
        U=L+2*n
        z=isqrt(n)
        assert (z+1)*(z+1)>=n+1 and (z+1)*(z+1)*(z+1)*(z+1)>U
        qs=supply[:bisect_right(supply,n)]
        head_i=bisect_right(qs,z)
        head=qs[:head_i]
        offset=np.arange(1+(L%2),2*n+1,2,dtype=np.int64)
        assert offset.size==n
        # The offset parity of the first odd slot is opposite to the square.
        head_counts=[0]*len(qs)
        lower=[0]*len(qs)
        offer=[0]*len(qs)
        triples=[0]*len(qs)
        e1phase={}
        depth_stats={}
        phase_rows=[]
        for power_row in powers:
            i,p,e,d,phase=power_row
            stride=2*d
            if p<=n and d<=U:
                assert 1<=phase<=stride and _a20_pulse(L+phase-d,stride)==1
                hits=(2*n-phase)//stride+1 if phase<=2*n else 0
                phase_rows.append((p,e,d,phase,hits))
                ss=depth_stats.setdefault(e,[0,0])
                ss[0]+=1;ss[1]+=hits
                if e==1:
                    e1phase[p]=phase
                    if i<head_i:
                        pulse=_a20_pulse(offset-phase,stride)
                        head_counts[i]=int(np.sum(pulse))
                        offset=offset[pulse==0]
            power_row[4]=1+(phase-(2*n+1)-1)%stride
        T=int(offset.size)
        assert T+sum(head_counts)==n
        a12_rails=[0]*4; triple_type=[0]*3
        railindex={1:0,5:1,7:2,11:3}
        max_read=0
        for i in range(head_i,len(qs)):
            p=qs[i]
            lo,hi=L//p,U//p
            max_read=max(max_read,hi)
            assert hi<L0 and lo>=n and hi<int(sources[-1])
            lower[i]=bisect_right(sources,hi)-bisect_right(sources,lo)
            # p is the two-factor owner. Exact coordinate reconstruction from
            # the already carried p-wave agrees with the odd cofactor boundary.
            first=lo+1+lo%2
            assert p*first-L==e1phase[p]
            if p*p*p>U:
                continue
            for q in qs[i:bisect_right(qs,isqrt(U//p))]:
                pq=p*q
                assert pq>n
                lo3=L//pq
                r=lo3+1+lo3%2
                if r<q or pq*r>U:
                    continue
                assert pq*(r+2)>U and r<L0
                if r%12 not in railindex:
                    continue
                offer[i]+=1
                a12_rails[railindex[r%12]]+=1
                # Earlier cofactor r only. Any split of r with every factor >z
                # would put pqr beyond the four-factor ceiling.
                if not any(_a20_pulse(r,h) for h in head):
                    triples[i]+=1
                    triple_type[2 if p==r else 1 if p==q or q==r else 0]+=1
        n2,a12,n3=sum(lower),sum(offer),sum(triples)
        assert sum(a12_rails)==a12 and sum(triple_type)==n3<=a12
        birth=n if qs[-1]==n else 0
        if birth:
            assert e1phase[birth]==2*n and birth*(birth+2)==U
        promotion=z if z>previous_z and head[-1]==z else 0
        previous_z=z
        rows.append({'N':n,'z':z,'L':L,'U':U,'T':T,'N2':n2,'A12':a12,'N3':n3,
                     'prime_floor':T-n2-a12,'source_q':qs,'head_lpf':head_counts,'n2_by_q':lower,
                     'a12_by_q':offer,'n3_by_q':triples,'T_rails':[int(np.sum((L+offset)%12==k)) for k in (1,5,7,11)],
                     'n2_chirality':_a20_source_rails(qs,lower),'A12_last_rails':a12_rails,
                     'triple_distinct_repeated_cube':triple_type,'source_birth':[birth,U] if birth else [],
                     'head_promotion':promotion,'max_earlier_pi_argument':max_read,
                     'frozen_seed':[init,jF,F,t0,r0],'phase_counts_by_depth':depth_stats,
                     'all_phase_rows_sha256':hashlib.sha256(json.dumps(phase_rows,separators=(',',':')).encode()).hexdigest()})
    return rows


def audit20(block,pred,sources):
    """Independent W3 audit on physical odd rows keyed by 6! wave and slot. Post-seal only."""
    from bisect import bisect_right
    from math import isqrt
    begin,end=block
    assert len(pred)==end-begin+1
    rows=[]
    for n,forecast in zip(range(begin,end+1),pred):
        L,U,z=n*n,(n+1)*(n+1)-1,isqrt(n)
        qs=[int(p) for p in sources[1:bisect_right(sources,n)]]
        # W3 physical-copy fold. Initialize complete and clipped waves directly
        # from physical endpoints, without trusting a prospective phase or mask.
        tiles={}
        for tw in range(L//720,U//720+1):
            base=tw*720
            lo=max(L+1-base,1)
            hi=min(U-base,719)
            tiles[tw]={slot:[] for slot in range(lo+1-lo%2,hi+1,2)}
        assert sum(map(len,tiles.values()))==n
        touches=0
        for i,p in enumerate(qs):
            lo=L//p
            for u in range(lo+1+lo%2,U//p+1,2):
                x=p*u
                tw,r=divmod(x,720)
                a,b=divmod(720,p)
                carry,rem=divmod(tw*b+r,p)
                assert _a20_pulse(x,p) and not rem and u==tw*a+carry
                tiles[tw][r].append(i)
                touches+=1
        owners=[0]*len(qs); lower=owners.copy(); tri=owners.copy(); raw=owners.copy()
        prime=T=0
        prime_rails=[0,0,0,0]; witness={}
        railindex={1:0,5:1,7:2,11:3}
        for tw,fibers in tiles.items():
            for slot,ids in fibers.items():
                x=720*tw+slot
                if not ids:
                    prime+=1;T+=1;prime_rails[railindex[x%12]]+=1
                    continue
                i=ids[0];p=qs[i];u=x//p
                owners[i]+=1
                assert p<=u and 1+x*x-p*p-u*u==(p*p-1)*(u*u-1)>0
                witness.setdefault(str(p%12),[x,p,u,tw,slot])
                if p<=z:
                    continue
                T+=1
                rem=x;omega=0
                for j in ids:
                    raw[j]+=1
                    q=qs[j]
                    while _a20_pulse(rem,q):
                        rem//=q
                        omega+=1
                omega+=int(rem>1)
                assert omega in (2,3)
                if omega==2:
                    lower[i]+=1
                else:
                    tri[i]+=1
        assert qs==forecast['source_q'] and T==forecast['T']
        assert lower==forecast['n2_by_q'] and tri==forecast['n3_by_q']
        assert all(v==forecast['head_lpf'][i] for i,v in enumerate(owners) if qs[i]<=z)
        assert prime+sum(owners)==n and prime+sum(tri)+sum(lower)==T
        assert forecast['prime_floor']<=prime
        rows.append({'N':n,'prime':prime,'T':T,'owner_by_q':owners,'raw_by_q':raw,
                     'n2_by_q':lower,'n3_by_q':tri,'source_q':qs,'prime_rails':prime_rails,
                     'all_owner_rails':_a20_source_rails(qs,owners),'odd_nonunit_owner_q3':owners[0],
                     'outer_lobe_lpf_count':sum(owners),'first_outer_lobe_per_source_rail':witness,
                     'physical_shear_pulses':touches,'equal_fold':True})
    return rows


# B. Exact costs for the sealed squarefree chiral channel, in address order.
def _b20_groups(ids, count, dist, gaps):
    if not len(ids): return {}
    order=np.argsort(ids,kind='stable')
    keys=ids[order]
    starts=np.r_[0,np.flatnonzero(keys[1:]!=keys[:-1])+1]
    sums=np.column_stack([np.add.reduceat(x[order],starts,dtype=np.int64) for x in (count,dist,gaps)])
    return {int(k):list(map(int,v)) for k,v in zip(keys[starts],sums)}


def _b20_intv(tick,floors,count,pair):
    return [max(Fraction(),tick*(floors-(count if pair else 0))),tick*(floors+count)]


def _b20_strings(x): return [str(z) for z in x]


def _b20_norm(bounds,k,L,is_pair):
    # First normalize by the original remainder target, then divide by the proposed law.
    factor=Fraction(k*k*k*k,L*L) if is_pair else Fraction(k*k*L*L,1)
    c4=[z*z*z*z*factor for z in bounds]
    return {'raw':_b20_strings(bounds),'budget_upper':float(bounds[1])*math.sqrt(k*math.sqrt(k)),
            'constant_fourth':_b20_strings(c4),'constant_upper':math.sqrt(math.sqrt(float(c4[1])))}


def _b20_tags(data,n,active,A,cut,U):
    q=data.owner0[n].astype(np.int32,copy=False); u=data.owner_cof[n]
    odd=n[active]
    assert np.all((odd%2)==1) and np.all(q[active]!=2)
    assert np.all(np.where(q==0,1,q)*u==n)
    assert np.all(q[active]<=math.isqrt(U)) and np.all((q[active]==0)==(data.lpf[odd]==odd))
    assert n[0]>math.isqrt(U) and np.all(data.mu[odd]!=0)
    p=q==0
    locked=(~p)&(A%np.maximum(q,1)==0)
    cls=np.where(p,0,np.where(locked,1,np.where(q<=cut,2,3))).astype(np.int8)
    chir=np.where(p,0,np.where(q%4==1,1,2)).astype(np.int8)
    g=q.astype(np.int64)
    dense=g*g*g>U
    p2=(data.big_omega[n]==2)
    assert np.all(p2[active&dense])
    singleton=3*cls+chir
    assert np.all((q[active]==0)|(q[active]>2))
    unique,counts=np.unique(q[active],return_counts=True)
    ownership=[[int(g),int(c),0 if g==0 else (1 if g%4==1 else -1),bool(g and A%g==0),
                'prime' if g==0 else ('nonunit3' if g==3 else 'R'+str(int(g)%12))] for g,c in zip(unique,counts)]
    return q,cls,chir,dense,p2,singleton,ownership


def _b20_lock(data,n,s,live,A,qa,V,U):
    out=[]
    for q in sorted(set(int(v) for v in qa[live] if v>0 and A%int(v)==0)):
        ids=live[qa[live]==q]
        fit=ids[n[ids]+A<=U]
        x=n[fit]; y=x+A
        # The same phase can gain a smaller owner, or a squared factor.
        assert np.all(r18.b_pulse_z(y,q)==1) and np.all(y//q==x//q+A//q)
        assert np.all((data.owner0[y]>0)&(data.owner0[y]<=q))
        kept=(data.owner0[y]==q); supported=data.mu[y]!=0
        sy=s[fit+A]
        out.append({'q':q,'U_minus_V':U-V,'step':A//q,'survivors_before_tier1':len(ids),
                    'same_slot_next_in_window':len(x),'same_owner':int(kept.sum()),
                    'same_owner_squarefree':int((kept&supported).sum()),
                    'same_owner_squarefree_opposite':int((kept&supported&(s[fit]==-sy)).sum()),
                    'same_owner_squarefree_same':int((kept&supported&(s[fit]==sy)).sum()),
                    'acquired_smaller_owner':int((~kept).sum())})
    return out


def _b20_merge(n,s,indices,q,A,owned):
    # A stable sort supplies increasing physical addresses within each owner.
    live=indices[np.argsort(q[indices],kind='stable')] if owned else indices.copy()
    pairs=[]
    for j in range(1,6):
        width=1<<j
        if not len(live):
            pairs.append((live.copy(),live.copy()))
            continue
        waves=n[live]//A
        block=waves//width
        key=block-int(block.min())
        if owned:
            _,rank=np.unique(q[live],return_inverse=True)
            key+=rank*(int(key.max())+1)
        aa,bb=r19.a19_match_indices(key,waves%width<width//2,s[live])
        left,right=live[aa],live[bb]
        assert np.all(n[left]<n[right]) and np.all(n[left]//A!=n[right]//A) and np.all(s[left]==-s[right])
        if owned: assert np.all(q[left]==q[right])
        mask=np.ones(len(live),dtype=bool); mask[aa]=False; mask[bb]=False
        pairs.append((left,right)); live=live[mask]
    return pairs,live


def _b20_pair_level(n,wi,q,cls,chir,dense,p2,aa,bb,tick):
    # Owner class covers all leftovers: small locked/rotating are identified even in Tier 3.
    x=q[aa]; y=q[bb]
    ty=np.where((x==y)&(x>0),0,np.where((x==0)&(y==0),1,np.where((x==0)|(y==0),2,3))).astype(np.int32)
    # Symmetric endpoint labels are (tier, scope chirality, near-sqrt P2 status).
    category=3*cls+chir
    ca,cb=np.minimum(category[aa],category[bb]),np.maximum(category[aa],category[bb])
    # Distinguish q^3>U certified P2 and additional P2 with a smaller source.
    shape=np.where(ty==2,np.where(dense[aa]|dense[bb],2,np.where(p2[aa]|p2[bb],1,0)),0)
    code=((ty*16+ca)*16+cb)*3+shape
    diff=wi[aa]-wi[bb]; gap=n[bb]-n[aa]
    assert np.all(diff>=0)
    bins=_b20_groups(code,np.ones(len(code),dtype=np.int8),diff,gap)
    table=[]; classes=[]
    for tag,(num,ws,ds) in sorted(bins.items()):
        temp,near=divmod(tag,3); temp,c2=divmod(temp,16); t,c1=divmod(temp,16)
        table.append([t,c1,c2,near,num,ws,ds])
    for t in range(4):
        select=ty==t; num=int(select.sum()); dsum=int(diff[select].sum())
        classes.append({'count':num,'floor_difference_ticks':dsum,'cost':_b20_strings(_b20_intv(tick,dsum,num,True))})
    return {'pair_count':len(aa),'difference_ticks':int(diff.sum()),'right_ticks':int(wi[bb].sum()),
            'gap_sum':int(gap.sum()),'max_gap':int(gap.max()) if len(gap) else 0,'types':classes,'detail':table}


def _b20_ledger_single(live,labels,wi,tick):
    ids=labels[live]
    stats=_b20_groups(ids,np.ones(len(live),dtype=np.int8),wi[live],np.zeros(len(live),dtype=np.int8))
    return {str(c):{'count':nm,'ticks':ws,'cost':_b20_strings(_b20_intv(tick,ws,nm,False))}
            for c,(nm,ws,_) in stats.items()}


def _b20_check19(n,w,s,live,right,k,V,U,A,historic):
    basecount=len(right); total=int(w[s!=0].sum()); nactive=int(np.count_nonzero(s))
    credit=int(w[right].sum()); count=basecount
    matches,unmatched=_b20_merge(n,s,live,None,A,False)
    for _,arr in matches:
        credit+=int(w[arr].sum()); count+=len(arr)
    check=r19.a19_enclosure(k,V,U,1,total,nactive,credit,count)
    assert check['exact']==historic['exact'] and check['clears']==historic['clears']
    icost=total-int(w[unmatched].sum())-2*credit
    tick=Fraction(k,(1<<55)*V*V*V)
    assert _b20_strings(_b20_intv(tick,icost,count,True))==historic['matched_distance']
    assert _b20_strings(_b20_intv(tick,int(w[unmatched].sum()),len(unmatched),False))==historic['unpaired_cost']
    return {'exact':check['exact'],'scaled':check['scaled_upper'],'clears':check['clears'],
            'matched_distance':historic['matched_distance'],'unpaired_cost':historic['unpaired_cost']}



def _b20_reciprocal_ruler(V,U,n):
    # Q(d) = T(d-1)+T(d-1)+d, with T materialized by successive additions.
    pre=np.cumsum(np.arange(U+1,dtype=np.int64))[V:U]
    Q=pre+pre+n
    assert np.all(Q[1:]-Q[:-1]==n[:-1]+n[1:])
    numerator=(1<<55)*V*V*V
    def directed_tick(square):
        a=int(square)
        return numerator//(a*a)
    w=np.fromiter(map(directed_tick,Q),dtype=np.int64,count=len(n))
    return Q,w


def _b20_real(k,V,U,n,s,Q):
    bits,lo,hi=r19.wave19(k,U)
    lo=lo[V+1:U+1]; hi=hi[V+1:U+1]; unit=1<<bits
    base=np.fromiter((unit//int(square) for square in Q),dtype=np.int64,count=U-V)
    # h=1 physical remainder is f_k - 1/n^2. The signed physical atom is independent.
    mag_lo=np.maximum(0,base-hi); mag_hi=np.maximum(0,base+1-lo)
    for v in (hi,mag_hi):
        assert sum(int(v[i:i+1024].sum()) for i in range(0,len(v),1024))<(1<<62)
    return bits,(np.where(s>0,lo,-hi),hi-lo,np.where(s>0,-mag_hi,mag_lo),mag_hi-mag_lo,mag_lo,mag_hi)


def _b20_actual(real,ix):
    a,w,b,v,_,_=real; low=int(a[ix].sum()); bottom=int(b[ix].sum())
    return [low,low+int(w[ix].sum()),bottom,bottom+int(v[ix].sum())]


def _b20_actual_pairs(real,a,b):
    x=_b20_actual(real,a); y=_b20_actual(real,b); lo,hi=real[-2:]
    return {'signed_ticks':[u+v for u,v in zip(x,y)],
            'sum_abs_true_remainder_pair_ticks':[int(np.maximum(0,lo[a]-hi[b]).sum()),
                                                  int(np.maximum(0,hi[a]-lo[b]).sum())]}


def _b20_chart(data,name,k,V,U,n,w,s,A,cut,live0,left0,right0,baseline,real,bits):
    active=s!=0
    na=int(active.sum()); all_ticks=int(w[active].sum())
    tick=Fraction(k,(1<<55)*V*V*V)
    q,cls,chir,dense,p2,labels,owner_counts=_b20_tags(data,n,active,A,cut,U)
    locks=_b20_lock(data,n,s,live0,A,q,V,U)
    events=[(0,0,left0,right0)]
    frozen=live0[cls[live0]>=3]
    remparts=[frozen,live0[cls[live0]==0]]
    for tier in (1,2):
        matched,unmatched=_b20_merge(n,s,live0[cls[live0]==tier],q,A,True)
        remparts.append(unmatched)
        for j,(a,b) in enumerate(matched,1): events.append((tier,j,a,b))
    left_for_tier3=np.sort(np.concatenate(remparts))
    matched,final=_b20_merge(n,s,left_for_tier3,q,A,False)
    for j,(a,b) in enumerate(matched,1): events.append((3,j,a,b))
    # Validate disjointness in execution order. Snapshot both the executing
    # tier hierarchy and the retrospective, scale-filtered final matching.
    occ=active.copy()
    visits=np.zeros(len(n),dtype=np.uint8)
    ordered=[]
    for tier,j,a,b in events:
        assert len(a)==len(b) and np.all(occ[a]) and np.all(occ[b]) and np.all(s[a]==-s[b])
        occ[a]=False; occ[b]=False
        np.add.at(visits,a,1); np.add.at(visits,b,1)
        event=_b20_pair_level(n,w,q,cls,chir,dense,p2,a,b,tick)
        event.update({'tier':tier,'j':j,'L':(1<<j)*A,'physical':_b20_actual_pairs(real,a,b)})
        if tier in (1,2):
            qa=q[a]
            delta=data.owner_cof[n[b]].astype(np.int64)-data.owner_cof[n[a]]
            assert np.all(q[b]==qa) and np.all(qa*delta==n[b]-n[a])
            src=_b20_groups(qa,np.ones(len(a),dtype=np.int8),w[a]-w[b],delta)
            event['per_source']=[[v,num,ds,du,_b20_strings(_b20_intv(tick,ds,num,True))]
                                 for v,(num,ds,du) in sorted(src.items())]
        types=np.where((q[a]==q[b])&(q[a]>0),0,np.where((q[a]==0)&(q[b]==0),1,np.where((q[a]==0)|(q[b]==0),2,3)))
        for t in range(4):
            keep=types==t
            event['types'][t]['physical']=_b20_actual_pairs(real,a[keep],b[keep])
        ordered.append(event)
    assert np.array_equal(final,np.flatnonzero(occ))
    np.add.at(visits,final,1)
    assert np.array_equal(visits,active.astype(np.uint8))
    by_single={}
    for lab in np.unique(labels[final]):
        ix=final[labels[final]==lab]
        by_single[str(lab)]=_b20_actual(real,ix)
    truth=_b20_actual(real,np.flatnonzero(active))
    singles_truth=_b20_actual(real,final)
    for i in range(4):
        assert sum(e['physical']['signed_ticks'][i] for e in ordered)+singles_truth[i]==truth[i]
    for tier in (1,2):
        assert all(x['pair_count']==x['types'][0]['count'] for x in ordered if x['tier']==tier)
    by_j=[]; occ=active.copy(); count=0; credit=0; costs=0
    all_type=np.zeros((4,2),dtype=np.int64)
    all_tier=np.zeros((4,2),dtype=np.int64)
    for j in range(6):
        Lj=(1<<j)*A; d=0; nj=0; costs_by_tier=[]; costs_by_type=[]
        per_type=np.zeros((4,2),dtype=np.int64)
        for st in range(4):
            subset=[(p,geometry) for p,geometry in zip(ordered,events) if p['tier']==st and p['j']==j]
            add_c=0; add_d=0
            for p,(_,_,a,b) in subset:
                assert np.all(occ[a]) and np.all(occ[b])
                occ[a]=False; occ[b]=False
                add_c+=p['pair_count']; add_d+=p['difference_ticks']; credit+=p['right_ticks']
                for i,t in enumerate(p['types']):
                    per_type[i]+=(t['count'],t['floor_difference_ticks'])
            costs_by_tier.append(_b20_norm(_b20_intv(tick,add_d,add_c,True),k,Lj,True))
            all_tier[st]+=(add_c,add_d)
            nj+=add_c; d+=add_d
        for num,ws in per_type:
            costs_by_type.append(_b20_norm(_b20_intv(tick,int(ws),int(num),True),k,Lj,True))
        all_type+=per_type
        costs+=d; count+=nj
        singles=np.flatnonzero(occ); unmatched_ticks=int(w[singles].sum())
        assert len(singles)+2*count==na
        assert costs+unmatched_ticks==all_ticks-2*credit
        bound=r19.a19_enclosure(k,V,U,1,all_ticks,na,credit,count)
        subt=_b20_ledger_single(singles,labels,w,tick)
        max_tier=max(range(4),key=lambda z:Fraction(costs_by_tier[z]['raw'][1]))
        max_s=max(subt,key=lambda z:Fraction(subt[z]['cost'][1]),default=None)
        by_j.append({'j':j,'L':Lj,'new_pairs':nj,'paired':_b20_norm(_b20_intv(tick,d,nj,True),k,Lj,True),
                     'paired_by_tier':costs_by_tier,'paired_by_type':costs_by_type,
                     'remaining':_b20_norm(_b20_intv(tick,unmatched_ticks,len(singles),False),k,Lj,False),
                     'remaining_by_endpoint_class':subt,'dominant_new_tier':max_tier if nj else None,
                     'dominant_singleton_class':max_s,'bound':bound})
    assert np.array_equal(final,np.flatnonzero(occ))
    bounds=by_j[-1]['bound']
    def total_table(arr):
        return [{'count':int(nc),'ticks':int(ws),'cost':_b20_strings(_b20_intv(tick,int(ws),int(nc),True))}
                for nc,ws in arr]
    return {'track':name,'k':k,'V':V,'U':U,'A':A,'Wcut':cut,'baseline19':baseline,'tick':str(tick),
            'supported_odd_squarefree':na,'prime_sentinel':int(np.count_nonzero(active&(q==0))),
            'owner_rows':owner_counts,'physical_unit_bits':bits,'physical_whole':truth,
            'actual_terminal_singleton_by_class':by_single,'actual_terminal_singleton_all':singles_truth,'locked_cofactor_transport':locks,'stages':ordered,
            'dyadic':by_j,'total_by_pair_type':total_table(all_type),'total_by_tier':total_table(all_tier),
            'singleton_cost':by_j[-1]['remaining'],'final_actual_singletons':len(final),'final':bounds,
            'beats_same_A_baseline':Fraction(bounds['exact'][1])<Fraction(baseline['exact'][1])}


def run20_b(data,old19):
    targets={'quartic-24','quartic-32','quartic-48','quartic-64','factorial-40320','primorial-30030'}
    previous=old19['A1']
    hist={(r['track'],r['A']):r['multi_wave'][-1]['certificates'][0] for r in previous['rows']
          if r['track'] in targets and r['A'] in (120,720,900) and r['channel']=='invL_chi_neg4'}
    old_best={r['track']:r['bound'] for r in previous['best'] if r['track'] in targets and r['channel']=='invL_chi_neg4' and r['h']==1}
    rows=[]; summaries=[]
    for name,k,V,Tmax in r19.tracks19():
        if name not in targets: continue
        U=max(V,Tmax); n=np.arange(V+1,U+1,dtype=np.int64)
        Q,w=_b20_reciprocal_ruler(V,U,n)
        s=r19.a19_chan(n,data.mu[n],'invL_chi_neg4')
        bits,real=_b20_real(k,V,U,n,s,Q)
        for A in (120,720,900):
            live,right,counts=r19.a19_reflection(data,n,V,A,'invL_chi_neg4',s)
            left=n[right]+A-2*(n[right]%A)-V-1
            assert np.all(n[left]<n[right])
            baseline=_b20_check19(n,w,s,live,right,k,V,U,A,hist[name,A])
            for cut in (32,64):
                row=_b20_chart(data,name,k,V,U,n,w,s,A,cut,live,left,right,baseline,real,bits)
                assert row['stages'][0]['pair_count']==counts['opposite_pairs']
                rows.append(row)
        group=[r for r in rows if r['track']==name]
        base=min(group,key=lambda r:Fraction(r['baseline19']['exact'][1]))
        assert old_best[name]['exact']==base['baseline19']['exact']
        win=min(group,key=lambda r:Fraction(r['final']['exact'][1]))
        cache={}
        for cut in (32,64):
            g=[r for r in group if r['Wcut']==cut]
            wbest=min(g,key=lambda r:Fraction(r['final']['exact'][1]))
            cache[str(cut)]={'best_A':wbest['A'],'bound':wbest['final'],
                             'by_A':{str(r['A']):[r['baseline19']['scaled'],r['final']['scaled_upper']] for r in g}}
        summaries.append({'track':name,'best_A':win['A'],'best_Wcut':win['Wcut'],'best':win['final'],
                          'original_best_A':base['A'],'original_best':old_best[name],'cut_comparison':cache,
                          'improved_original_best':Fraction(win['final']['exact'][1])<Fraction(old_best[name]['exact'][1])})
    return {'rows':rows,'by_track':summaries,'checks':{'physical_partition_and_bounds':len(rows)==36,
            'all_same_chart_baselines_replayed':len(hist)==18,'all_best_baselines_exactly_replayed':len(old_best)==6},
            'gates':{'B_all_six_h1':len(summaries)==6 and all(r['best']['clears'] for r in summaries),
                'B_all_36_chart_cut_cells_h1':len(rows)==36 and all(r['final']['clears'] for r in rows),
                'B_improves_baseline_on_all_six':all(r['improved_original_best'] for r in summaries)},
            'schema':{'carrier':'Support consists of every odd squarefree physical n in (V,U]. owner=0 is a prime because V>=floor(sqrt(U)) on these carriers, and owner q>=3 is the physical LPF; no 2 layer. owner_rows columns [q,count,chirality (0, +1, -1),q divides A,source rail]. q=3 is an active W- nonunit. q^3>U is a post-classification species check; square cutoff is the sole owner screen.',
                      'matching':'Stage 0 reflects tA+r with tA+A-r. Tier 1 completes five sibling-wave merges, separately within each q|A. Tier 2 likewise completes five merges within q not dividing A up to Wcut. Tier 3 completes the same five merges on all leftover physical rows in address order. Within each sibling pair, opposite signs are taken nearest the boundary. All pairs and residuals have disjoint physical endpoints. Dyadic row j retains the final matching edges first assigned at levels through j across all tiers; intermediate scale values are retrospective cutoffs of the selected hierarchy.',
                      'stages':'Types in order [same composite LPF, prime-prime, one prime and one composite, distinct composite LPFs]. Detail row [type,endpoint_label_lo,endpoint_label_hi,P2_tag,count,floor_difference_ticks,total_distance]. Endpoint label = 3*tierclass+chirality, with tierclass 0 prime, 1 locked, 2 rotating through Wcut, 3 larger; chirality 0 prime, 1 W+, 2 W-. P2_tag for composite-prime: 2 iff q^3>U, 1 if another exact Omega=2 composite, else 0. Details distinguish residual small composite layers. Directed cost enclosures recover from ticks for every detail row.',
                      'per_source':'For a same-owner tier, each nonempty q row lists [q,count,floor_difference_ticks,sum_cofactor_increments,exact_cost_interval]. Each individual paired address satisfies q times the cofactor increase equals the physical distance. Empty source rows have zero contribution.',
                      'physical':'With unit 2^physical_unit_bits, signed ticks list [lo,hi] of the actual reciprocal-square waveform followed by [lo,hi] of its actual signed order-one Taylor remainder. Partition conserves all four endpoints. Pair abs-remainder bounds use monotonicity of n^-2 times (1−(1−n^-2)^k), incorporating outward native KFlexp evaluations.',
                      'cost':'Tick is k/(2^55 V^3); individual power weights n^-4 use exact integer floors in those units after multiplication by k. A pair with D floor-difference ticks has interval [max(0,D−1),D+1] ticks and a singleton with S floor ticks has [S,S+1] ticks. Every displayed endpoint is a Fraction; each final bound adds the same k/(3U^3) unresolved tail and uses the tighter global signed rounding accounting from Run19. Integer fourth-power tests classify thresholds. Budget means raw remainder cost times k^(3/4).',
                      'scaling':'paired: budget divided by sqrt(L)/k^(1/4), power four raw_cost^4 k^4 / L². remaining: budget divided by k^(1/4)/sqrt(L), power four raw_cost^4 k² L². The fourth powers define exact rational constant enclosures; the displayed square roots summarize finite samples. Ratios of individual row costs are to the same k^(-3/4) target.'}}


# A3 uses only prime cofactors in the frozen source prefix until the caller seals the prediction.
from bisect import bisect_right, bisect_left
from fractions import Fraction
from functools import lru_cache
from math import isqrt, prod
from decimal import Decimal, localcontext
import numpy as np


@lru_cache(None)
def a3_btcap(w):
    if w<=1:
        return w
    with localcontext() as ctx:
        ctx.prec=45
        lower=ctx.next_minus(Decimal(w).ln())
    return int(Fraction(2*w,1)/Fraction(lower))


def a3_pre20(pred_rows,sources,bt_cap=a3_btcap):
    by_n={r['N']:r for r in pred_rows}
    blocks=[]
    for start,H in ((4000,64),(4064,64),(10000,100)):
        stop=start+H
        z0=isqrt(start)
        old_q=0; birth_q=0; promoted=0; square_holes=0
        rows=[]
        for qq in sources[bisect_right(sources,z0):bisect_right(sources,stop)]:
            q=int(qq)
            begin=max(start,q)
            end=min(stop,q*q)
            raw_left=(start*start)//q
            raw_right=(stop*stop)//q
            raw=bisect_right(sources,raw_right)-bisect_right(sources,raw_left)
            assert raw_right<=int(sources[-1])
            if begin>=end:
                # Renders an inactive endpoint birth (q=stop) if stop itself is prime.
                rows.append([q,begin,end,raw,raw,0,0,0,0,0,0,0,0,0,0])
                birth_q+=raw
                continue
            first=begin*begin//q
            last=end*end//q
            inclusive=bisect_right(sources,last)-bisect_right(sources,first)
            missed_birth=bisect_right(sources,first)-bisect_right(sources,raw_left)
            dropped_promotion=bisect_right(sources,raw_right)-bisect_right(sources,last)
            assert inclusive+missed_birth+dropped_promotion==raw
            holes=0; narrow_bt=0; n2_sum=0; total_width=0; unit_singles=0
            for n in range(begin,end):
                rec=by_n[n]
                qqs=rec['source_q']; ix=bisect_left(qqs,q)
                assert qqs[ix]==q and rec['z']<q<=n
                left=n*n//q; right=((n+1)*(n+1)-1)//q
                seam=(n+1)*(n+1)
                b,r=divmod(seam,q)
                if not r:
                    j=bisect_left(sources,b)
                    holes+=int(j<len(sources) and sources[j]==b)
                actual=bisect_right(sources,right)-bisect_right(sources,left)
                assert actual==rec['n2_by_q'][ix]
                n2_sum+=actual
                width=right-left
                total_width+=width
                upper_bt=bt_cap(width)
                narrow_bt+=upper_bt
                unit_singles+=min(width,upper_bt)
            # One joined bound can include internal composite-square boundaries.
            wide=(end*end-1)//q-first
            joined_bt=bt_cap(wide)
            assert inclusive-holes==n2_sum and n2_sum<=min(joined_bt,narrow_bt)
            old_q+=raw if q<=start else 0
            birth_q+=raw if q>start else 0
            promoted+=dropped_promotion
            square_holes+=holes
            rows.append([q,begin,end,raw,missed_birth,dropped_promotion,holes,n2_sum,
                         total_width,wide,narrow_bt,joined_bt,int(begin==start and end==stop),unit_singles,min(joined_bt,wide)])
        totals=[sum(x[j] for x in rows) for j in range(8)]
        count=sum(by_n[n]['N2'] for n in range(start,stop))
        assert count==totals[7]==old_q+birth_q-totals[4]-promoted-square_holes
        local=sum(row[10] for row in rows); joined=sum(row[11] for row in rows)
        blocks.append({'start':start,'H':H,'N2':count,'existing_unrestricted':old_q,
            'births_unrestricted':birth_q,'births_retained':sum(row[7] for row in rows if row[0]>start),
            'prebirth_excluded':totals[4],'head_promotion_excluded':promoted,
            'q_squared_at_birth_in_raw_but_excluded':sum(start<row[0]<=stop for row in rows),
            'raw_cofactor_prime_square_seams_excluded':square_holes,
            'head_z_changes':[[n,by_n[n]['z']] for n in range(start+1,stop) if by_n[n]['z']!=by_n[n-1]['z']],
            'width_min_all_nonempty':min(row[9] for row in rows if row[1]<row[2]),
            'width_min_full_block_owner':min(row[9] for row in rows if row[12]),
            'per_shell_BT_sum':local,'telescoped_BT_sum':joined,
            'joined_over_shell':str(Fraction(joined,local)),
            'unit_capped_per_shell_BT':sum(row[13] for row in rows),
            'unit_capped_joined_BT':sum(row[14] for row in rows),'prediction_by_source':rows})
    # An actual prime head promotion just outside the requested blocks tests
    # the moving cutoff against cofactor counts before any audit of target primes.
    trial_q=67
    split=trial_q*trial_q
    test_start,test_end=split-2,split+3
    bound=lambda b:bisect_right(sources,b*b//trial_q)
    remain=bound(split)-bound(test_start); retire=bound(test_end)-bound(split)
    assert remain>0 and retire>0 and remain+retire==bound(test_end)-bound(test_start)
    return {'blocks':blocks,'head_promotion_control':{'q':trial_q,'start':test_start,'end_exclusive':test_end,
                                'promoted_at_N':split,'admitted':remain,'removed':retire},
            'column_names':'q begin_n end_exclusive raw_prefix_cofactor_count prebirth_removed head_promotion_removed admitted_prime_square_seams N2 sum_single_widths joined_width sum_single_BT joined_BT full_height sum_single_BT_with_unit_cap joined_BT_with_unit_cap',
            'prospective_models':{'ordered':'First-owner probability at q is (1/q) times product(1−1/d) for z<d<q times physical head count.',
                'hybrid':'For q>isqrt((N+1)(N+1)//(z+1)) predict the sealed N2[q]. For remaining sources keep exactly the ordered probability.',
                'N2_only':'For every q use the sealed N2[q]. All remaining actual first-owner counts are nonnegative higher-multiplicity hits.'},
            'boundary':'Consecutive open shells exclude every square. q admissible exactly for max(start,q)<=n<min(stop,q*q). After enforcing those cuts, a missing square equal to q times a prime must be q*q and has already fallen at/below the strict lower boundary.'}


def a3_covariance20(preds,audits,mode):
    start=preds[0]['N']; H=len(preds); end=start+H
    z=isqrt(start)
    qs=[int(q) for q in preds[-1]['source_q'] if q>z]
    # A head-index change can split a block in general. Here the only crossing is
    # the composite 64, so every active source has a common prefix probability.
    assert all(not any(z<q<=r['z'] for q in qs) for r in preds)
    nvec=np.arange(start,end,dtype=np.int64)
    qs_array=np.asarray(qs,dtype=np.int64)
    active=qs_array[None,:]<=nvec[:,None]
    cuts=np.array([isqrt((n+1)*(n+1)//(r['z']+1)) for n,r in zip(range(start,end),preds)])
    low=(qs_array[None,:]<=cuts[:,None])&active
    pure=active&~low
    T=np.array([p['T'] for p in preds],dtype=np.int64)
    shape=active.shape
    owned=np.zeros(shape,dtype=np.int64); exact=np.zeros(shape,dtype=np.int64)
    for j,(p,a) in enumerate(zip(preds,audits)):
        off=bisect_right(p['source_q'],z); length=len(p['source_q'])-off
        assert list(a['source_q'])==list(p['source_q'])
        owned[j,:length]=a['owner_by_q'][off:]
        exact[j,:length]=p['n2_by_q'][off:]
    assert np.all(owned[pure]==exact[pure]) and np.all(owned>=exact)
    rails=(1,5,7,11)
    if mode=='N2_only':
        P=1
    else:
        # Common positive integer scaling. Output stores the exact numerator and denominator.
        P=prod(qs)
    weights=[]
    balance=P
    for q in qs:
        if mode=='N2_only':
            weights.append(0)
        else:
            assert balance%q==0
            weight=balance//q
            balance-=weight
            weights.append(weight)
    use=active.copy() if mode=='ordered' else low.copy() if mode=='hybrid' else np.zeros_like(active)
    obs=np.where(use,owned,owned-exact)
    rail_sums=[[0]*4 for _ in range(H)]
    low_sums=[0]*H; high_sums=[0]*H
    p2=P*P
    diag_by_rail=[0]*4
    diag_by_band=[0,0]
    hist_sq_by_rail=[0]*4
    for j,q in enumerate(qs):
        rail=rails.index(q%12)
        b=weights[j]; b2=b*b
        c=obs[:,j]; on=use[:,j]
        first=int(np.searchsorted(nvec,q))
        for i in range(first,H):
            v=P*int(c[i])-(int(T[i])*b if on[i] else 0)
            rail_sums[i][rail]+=v
            if low[i,j]: low_sums[i]+=v
            else: high_sums[i]+=v
        def square_sums(mask):
            val=c[mask]
            tw=T[mask]*on[mask]
            return p2*int(val@val)-2*(P*b)*int(val@tw)+b2*int(tw@tw)
        qlo=square_sums(low[:,j]); qhi=square_sums(pure[:,j])
        diag_by_band[0]+=qlo;diag_by_band[1]+=qhi
        diag_by_rail[rail]+=qlo+qhi
        qsum=P*int(c.sum())-b*int(T@on)
        hist_sq_by_rail[rail]+=qsum*qsum
    diag=sum(diag_by_rail)
    bands=[sum(v*v for v in low_sums)-diag_by_band[0],
           2*sum(v*w for v,w in zip(low_sums,high_sums)),
           sum(v*v for v in high_sums)-diag_by_band[1]]
    cross=[[sum(r[i]*r[j] for r in rail_sums)-(diag_by_rail[i] if i==j else 0)
             for j in range(4)] for i in range(4)]
    hsum=[sum(row[i] for row in rail_sums) for i in range(4)]
    centered=[[H*cross[i][j]-hsum[i]*hsum[j]+(hist_sq_by_rail[i] if i==j else 0)
               for j in range(4)] for i in range(4)]
    centered_diag=H*diag-sum(hist_sq_by_rail)
    off=sum(map(sum,cross)); cent=sum(map(sum,centered)); den=H*p2
    assert sum(bands)==off and off+diag==sum(sum(r)*sum(r) for r in rail_sums)
    assert cent+centered_diag==H*(off+diag)-sum(hsum)*sum(hsum)
    if mode!='ordered':assert bands[-1]==0
    if mode=='N2_only':assert min(map(min,cross))>=0
    return {'bands':[v/den for v in bands],'off':off/den,'centered_off':cent/(H*den),
            'rail_matrix':[[v/den for v in row] for row in cross],
            'centered_rail_matrix':[[v/(H*den) for v in row] for row in centered],
            'exact_hex':{'denominator':hex(den),'centered_denominator':hex(H*den),'bands':[hex(v) for v in bands],
                         'off':hex(off),'diag':hex(diag),'centered_diag':hex(centered_diag),
                         'rail_matrix':[[hex(v) for v in row] for row in cross],
                         'centered_rail_matrix':[[hex(v) for v in row] for row in centered]}}


def a3_post20(pred_rows,audit_rows,archive_results):
    pre={r['N']:r for r in pred_rows}; audit={r['N']:r for r in audit_rows}
    blocks=[]
    for start,H in ((4000,64),(4064,64),(10000,100)):
        pred=[pre[n] for n in range(start,start+H)]
        obs=[audit[n] for n in range(start,start+H)]
        models={mode:a3_covariance20(pred,obs,mode) for mode in ('ordered','hybrid','N2_only')}
        replay=None
        if start==4000:
            old_a=archive_results['A']
            historical=next(row['owner']['ordered'] for row in old_a['blocks']
                            if row['X']==start and row['H']==H and row['width']=='sqrt')
            oldnums=historical['exact_numerators']
            oldscale=int(old_a['common_P_hex'][str(start)],16)
            oldden=H*oldscale*oldscale
            fresh=models['ordered']['exact_hex']
            denom=int(fresh['denominator'],16)
            def same(x,y):
                return int(x,16)*oldden==int(y,16)*denom
            assert same(fresh['off'],oldnums['off']) and same(fresh['diag'],oldnums['diag'])
            assert all(same(x,y) for x,y in zip(fresh['bands'],oldnums['bands']))
            for newkey,oldkey in [('rail_matrix','rail_matrix'),('centered_rail_matrix','centered_matrix')]:
                assert all(same(a,b) for row1,row2 in zip(fresh[newkey],oldnums[oldkey])
                           for a,b in zip(row1,row2))
            replay={'all_16_raw_and_16_centered_entries_exact':True,'all_3_bands_exact':True,
                    'ordered_hi_hi':historical['bands'][2]}
        blocks.append({'start':start,'H':H,'models':models,'Run17A_replay':replay})
    return {'blocks':blocks,'matrix_convention':'Each off-diagonal sum is over distinct LPF owners, both orders. Diagonal rail cells retain only distinct same-rail owners. Mean raw cross-products use denominator H*P*P. Centered values subtract the separate shell means by owner including zeros when absent; denominator H*H*P*P.',
            'gates':{'A3_hi_hi_removed':all(r['models']['hybrid']['bands'][2]==0 for r in blocks),
                     'A3_hybrid_off_negative_every_block':all(r['models']['hybrid']['off']<0 for r in blocks),
                     'A3_N2_only_off_negative_every_block':all(r['models']['N2_only']['off']<0 for r in blocks)}}


def weier20(sources,begin,end):
    """Exact rational lower/product comparison on the actual narrow source set."""
    def fold(a,b):
        if b-a==1:
            q=sources[a]
            return q,1,q-1
        if b==a:
            return 1,0,1
        m=(a+b)//2
        x,v,f=fold(a,m)
        y,w,g=fold(m,b)
        return x*y,v*y+w*x,f*g
    D,sum_num,product=fold(begin,end)
    lower=D-sum_num
    assert lower<=product and (end-begin<2 or lower<product)
    unit=1<<48
    return [end-begin,(lower*unit)//D,-(-product*unit//D)]


def fixed_inputs20():
    files=('Topologies/Domains/PvenDomains.lean','LimitsAndBounds/LPFownershipRules.lean',
           'LegendreClosure/LegendreSingleSquareShellCapstone.lean','LegendreClosure/LegendreWaveSumAndPvenFreeWindow.lean',
           'Goldbach/Research/PairedContinuation/GCircuitDiodeAndRationalWeierstrassBridge.lean',
           'RiemannHypothesis/Research/LemniscateSpineUnificationAndPrimeOuterVoidBridge.lean')
    out={p:hash20(r19.git_blob(PIN20,p)) for p in files}
    keep={}
    prior=(('Legendre_Prime_Newton_Shift','059a9b0b786c42defede94687fa3f5236619831ae3d2d6e58ab63c2a8268d003'),
           ('Run17A_LegendreShortBlockVariance_SubHermiteC2_Lab','43584128f2358a25372f51ae9426e927aa5d81c983e67f9534b7d6697b0af560'),
           ('Run18_ChiralCatalan_FactorialReflection_Lab','3a4789dec950b160ebcbee21105097bf3e859b0b343ef057f3bc9e0000fe7b6d'),
           ('Run19_RH_GRH_ERH_FullBarrage_Lab','af0ba370ee10e025ac607424231f78065c489b79659159923c801273ab8e413b'))
    for directory,pin in prior:
        path,=(ROOT/'research'/directory).glob('receipt*.json')
        raw=path.read_bytes()
        assert hash20(raw)==pin
        doc=json.loads(raw)
        out[str(path.relative_to(ROOT))]={'file':pin,'results':doc['results_sha256']}
        if directory.startswith('Run17A'):
            keep['17']=doc['results']
        if directory.startswith('Run19'):
            keep['19']={'A1':doc['results']['A1']}
        del doc,raw
    return out,keep


def check_a2_20(preds,formula,audits):
    summaries=[]
    for start,stop in BLOCKS20:
        block=[]
        comparison={}
        peaks={}
        observed=[]
        for p,f,v in zip(preds,formula,audits):
            if not start<=p['N']<=stop: continue
            assert p['N']==f['N']==v['N'] and p['A12']==f['A12']
            known=p['N2']+p['A12']
            totals=dict(f['joint_caps'])
            assert p['T']-known<=v['prime']
            idx=bisect_right(p['source_q'],p['z'])
            splits_observed=[]
            for j,(a,b) in enumerate(DELTAS20):
                ss=f['splits'][j]
                m=idx+ss['wide_sources']
                hits=[sum(p['n2_by_q'][idx:m]),sum(p['n2_by_q'][m:])]
                assert sum(hits)==p['N2']
                for caps in ss['band'].values():
                    assert all(x>=y for x,y in zip(caps,hits))
                for key,value in ss['hybrid'].items():
                    totals[str(a)+'/'+str(b)+' '+key]=value
                assert ss['narrow_clipped_union']>=hits[1]
                splits_observed.append(hits)
            observed.append({'N':p['N'],'semiprimes_per_split_wide_narrow':splits_observed})
            for key,value in totals.items():
                assert value>=known
                floor=p['T']-value
                assert floor<=v['prime']
                comp=comparison.setdefault(key,[0,floor,p['N'],floor,p['N']])
                comp[0]+=int(floor>0)
                if floor<comp[1]:comp[1:3]=[floor,p['N']]
                if floor>comp[3]:comp[3:5]=[floor,p['N']]
            for key in ('BT_raw_clipped_A12','BT_raw_pure_joint','unit_pure_joint'):
                rat=Fraction(totals[key],p['T'])
                vmin,vmax=peaks.get(key,((rat,p['N']),(rat,p['N'])))
                peaks[key]=(min(vmin,(rat,p['N'])),max(vmax,(rat,p['N'])))
            block.append(p)
        summaries.append({'block':[start,stop],'variants':comparison,'bt_over_head_minmax':peaks,'postseal_band_counts':observed,
                          'N2':sum(r['N2'] for r in block),'minimum_exact_floor':min((r['prime_floor'],r['N']) for r in block)})
    return summaries


def run20():
    data,spine=r19.make_data()
    # The entire source producer stops below the first target square. Only the
    # finite source alphabet through 1,020,000 is exposed to the forecasters.
    limit=1020000
    addr=np.arange(2,limit+1)
    sources=addr[data.owner0[2:limit+1]==0].tolist()
    assert data.high<BLOCKS20[0][0]*BLOCKS20[0][0] and sources[0]==2
    ranks=PrefixCaps20(limit)
    predictions=[]; formulas=[]
    for start,stop in BLOCKS20:
        predictions.extend(predict20((start,stop),sources))
        for n in range(start,stop+1):
            source_end=bisect_right(sources,n)
            f=a2_predict20(n,sources[:source_end],ranks)
            for s in f['splits']:
                s['weierstrass_48bit']=weier20(sources,bisect_right(sources,s['cut']),source_end)
            formulas.append(f)
    telescopes=a3_pre20(predictions,sources,bt20)
    for p in predictions:
        p['phase_counts_by_depth']={str(k):v for k,v in p['phase_counts_by_depth'].items()}
    sealed={k:hash20(bytes20(v)) for k,v in [('A1',predictions),('A2',formulas),('A3',telescopes)]}
    print('All three prospective blocks sealed',sealed,flush=True)
    audits=[]
    for start,stop in BLOCKS20:
        rows=[p for p in predictions if start<=p['N']<=stop]
        audits.extend(audit20((start,stop),rows,sources))
    historical,old=fixed_inputs20()
    assert hash20(bytes20(predictions))==sealed['A1'] and hash20(bytes20(formulas))==sealed['A2']
    summaries=check_a2_20(predictions,formulas,audits)
    post=a3_post20(predictions,audits,old['17'])
    b=run20_b(data,old['19'])
    assert all(b['checks'].values())
    for key,value in [('A1',predictions),('A2',formulas),('A3',telescopes)]:
        assert hash20(bytes20(value))==sealed[key]
    scientific={'R20-POS-A1-228':all(p['prime_floor']>0 for p in predictions),
                'R20-POS-A2-FIXED61':all(s['variants']['pulse61'][0]==s['block'][1]-s['block'][0]+1 for s in summaries),
                'R20-GUARD-A2-PHASEFREE-BT':all(s['variants']['BT_raw_pure_joint'][0]==s['block'][1]-s['block'][0]+1 for s in summaries),
                'R20-POS-A3-HIGH':post['gates']['A3_hi_hi_removed'],
                'R20-GUARD-A3-RAW-ALL-NEGATIVE':post['gates']['A3_hybrid_off_negative_every_block'],
                'R20-POS-B-H1':b['gates']['B_all_36_chart_cut_cells_h1'],
                'R20-GUARD-B-ALL-IMPROVE':b['gates']['B_improves_baseline_on_all_six']}
    ops={'sealed_shell_predictions':len(predictions),'postseal_W3_physical_shear_pulses':sum(x['physical_shear_pulses'] for x in audits),
         'outer_lobe_shell_composites':sum(x['outer_lobe_lpf_count'] for x in audits),'source_phase_rows':sum(sum(v[0] for v in r['phase_counts_by_depth'].values()) for r in predictions),
         'independent_spine_fraction_charts':spine['fraction_chart_checks'],'native_anchored_B_chart_cut_cells':len(b['rows'])}
    result={'inputs':historical,'version':PIN20,'gates':scientific,'seal':sealed,'spine':spine,
            'A1':predictions,'A1_W3':audits,'A2':formulas,'A2_validation':summaries,'A3_before':telescopes,'A3_after':post,'B':b}
    # Canonicalize mapping keys before hashing so reading the file back reproduces the digest.
    results_bytes=bytes20(result)
    canon=json.loads(results_bytes)
    digest=hash20(bytes20(canon))
    payload={'tier':'C','all_checks_ok':True,'native_operator_receipts':ops,'results_sha256':digest,'results':canon}
    output=bytes20(payload)+b'\n'
    (HERE/'receipt_r20_legendre_prospective_rh_pven.json').write_bytes(output)
    print(digest,hash20(output),len(output),flush=True)


if __name__=='__main__':
    run20()
