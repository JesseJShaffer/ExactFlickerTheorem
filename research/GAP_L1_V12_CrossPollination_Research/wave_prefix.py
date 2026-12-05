"""Certified finite GAP-L1 quotient-wave comparison. Only Python standard library."""
from array import array
from itertools import accumulate
from math import gcd,isqrt
from pathlib import Path
import argparse,json

Q=256
def lower_log(q):
    return (q**Q).bit_length()-1

def jump(j):
    g=gcd(j,30)
    return 1 if g==1 else -1 if g in (6,10,15,30) else 0

def ranks(B,cut):
    v=bytearray(b'\1')*(B+1);v[0:2]=b'\0\0'
    for p in range(2, min(cut,isqrt(B))+1):
        if v[p]:
            a=p*p;v[a:B+1:p]=b'\0'*((B-a)//p+1)
    return array('I',accumulate(v)),v

def count(prefix,lo,hi):
    return prefix[hi]-prefix[lo-1] if lo<=hi else 0

def group_bound(cells,K):
    ranked=sorted(cells,key=lambda c:-c['w'])
    todo=K;primal=0;t=ranked[-1]['w']
    for c in ranked:
        take=min(todo,c['C']);primal+=take*c['w'];todo-=take
        if todo==0:
            t=c['w'];break
    if todo:raise ValueError("aggregate count exceeds wheel capacity")
    upper=sum(max(c['w']-t,0)*c['C'] for c in cells)+t*K
    assert upper==primal
    return upper,t

def interval_bound(cells,low,high):
    assert 0 <= low <= high <= sum(c['C'] for c in cells)
    pos=sum(c['C'] for c in cells if c['w']>0)
    free=sum(c['C'] for c in cells if c['w']==0)
    if pos>high: upper,t=group_bound(cells,high)
    elif pos+free<low: upper,t=group_bound(cells,low)
    else: upper,t=sum(max(0,c['w'])*c['C'] for c in cells),0
    assert upper==sum(max(0,c['w']-t)*c['C'] for c in cells)+max(t*low,t*high)
    return upper,t

def sieve_interval(intervals,cut,base_rank,base_mask,small):
    # Only primes through sqrt(high) enter the proper-strike ledger.
    # Multiples are counted arithmetically and tested against the base wheel.
    # This never looks up the primality of an integer in a target window.
    hi=intervals[-1][1]
    U=sum(count(base_rank,a,b) for a,b in intervals)
    R=0
    for p in small:
        if p<=cut:continue
        if p*p>hi:break
        for a,b in intervals:
            start=max(p*p,((a+p-1)//p)*p)
            R+=sum(base_mask[start:b+1:p])
    return max(0,U-R),U

def run_wave(N,t,cut,Kpr,mask,Kwh,coarse_rank,coarse_mask,small):
    X=N*N;Y=X+2*N;T=isqrt(isqrt(isqrt(N**9)))
    assert T**8<=N**9<(T+1)**8 and T>2*N
    records=[];f_lo=f_hi=0
    for j in range((t+1)*30,t*30,-1):
        lo=max(T,X//j)+1;hi=Y//j;s=jump(j)
        assert lo<=hi
        cap=count(Kwh,lo,hi)
        w=lower_log(hi)+1 if s==1 else -lower_log(lo) if s==-1 else 0
        records.append({'j':j,'lo':lo,'hi':hi,'w':w,'C':cap})
        if s:
            for q in range(lo,hi+1):
                if mask[q]:
                    ql=lower_log(q)
                    if s==1:f_lo+=ql;f_hi+=ql+1
                    else:f_lo-=ql+1;f_hi-=ql
    assert all(a['hi']<b['lo'] for a,b in zip(records,records[1:]))
    nocouple=sum(max(c['w'],0)*c['C'] for c in records)
    out={'N':N,'wave_t':t,'wheel_cut':cut,'j_range':[30*t+1,30*t+30],
         'cap_only':nocouple,'actual_interval':[f_lo,f_hi],
         'physical_gap_length':sum(b['lo']-a['hi']-1 for a,b in zip(records,records[1:])),
         'coverage_length':sum(c['hi']-c['lo']+1 for c in records),'groups':[]}
    total_phys=total_union=total_sphys=total_sunion=0
    for start in range(0,len(records),5):
        grp=records[start:start+5]
        # A contiguous physical q span. All uncovered integers within the span
        # are valid zero-cost locations in its prefix capacity problem.
        left,right=grp[0]['lo'],grp[-1]['hi']
        Kphys=count(Kpr,left,right)
        Cgap=count(Kwh,left,right)-sum(c['C'] for c in grp)
        # The stronger oracle instead queries one count on five disconnected
        # active windows, for this fixed group, without reading individual counts.
        # Count by an ascending-q membership iterator, independent of signs.
        Kunion=sum(sum(mask[c['lo']:c['hi']+1]) for c in grp)
        u,p=group_bound(grp+[{'w':0,'C':Cgap}],Kphys)
        v,r=group_bound(grp,Kunion)
        ls,us=sieve_interval([(left,right)],2*cut,coarse_rank,coarse_mask,small)
        lx,ux=sieve_interval([(c['lo'],c['hi']) for c in grp],2*cut,coarse_rank,coarse_mask,small)
        assert ls<=Kphys<=us and lx<=Kunion<=ux
        usg,ps=interval_bound(grp+[{'w':0,'C':Cgap}],ls,us)
        uxg,px=interval_bound(grp,lx,ux)
        assert u<=usg and v<=uxg
        total_phys+=u;total_union+=v;total_sphys+=usg;total_sunion+=uxg
        out['groups'].append({'windows':grp,'physical_bounds':[left,right],
            'physical_count':Kphys,'gap_capacity':Cgap,'physical_price':p,
            'physical_dual':u,'sieve_physical':[ls,us,ps,usg],'sieve_union':[lx,ux,px,uxg],'union_count':Kunion,'union_price':r,'union_dual':v})
    assert f_hi<=total_union<=total_phys<=nocouple
    out['physical_prefix_dual']=total_phys;out['window_union_dual']=total_union
    out['sieve_physical_dual']=total_sphys;out['sieve_union_dual']=total_sunion
    assert max(total_sphys,total_sunion)<=nocouple
    return out

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,default=Path(__file__).with_name('wave_prefix.json'))
    args=parser.parse_args()
    cases=[]
    for N in (1024,4096,10000):
        T=isqrt(isqrt(isqrt(N**9)));full=N*N//(T+1)//30
        cases.extend((N,t) for t in sorted({1,(full-1)//2,full-1}))
    B=max((N*N+2*N)//(30*t+1) for N,t in cases)
    Kpr,mask=ranks(B,isqrt(B))
    small=[p for p in range(2,isqrt(B)+1) if mask[p]]
    rows=[]
    for cut in (13,47):
        Kwh,_=ranks(B,cut)
        coarse_rank,coarse_mask=ranks(B,2*cut)
        for N,t in cases:
            rows.append(run_wave(N,t,cut,Kpr,mask,Kwh,coarse_rank,coarse_mask,small))
    out={'description':'Paired 5-index prefixes on 30 consecutive true quotient windows at beta=9/8.',
         'weight_units':'All masses/bounds are given in units (log 2)/256. Rigorous integer enclosures via bit length; no float used in a certificate.',
         'input_scope':'Row selection is fixed before prime lookup. Wheel capacities use only divisibility by primes <= cut with proper onset. Actual score uses primes only for validation. Both added prefix experiments use exact aggregate prime counts as finite inputs; neither supplies an all-scale supplier. Bound-only monotone prefixes from wheel capacities permit cap-only saturation.',
         'sieve_supplier':'For each aggregate recompute a coarse count from the wheel up to 2*cut, then subtract all remaining base-cleared proper-strike counts through sqrt(high) for its lower bound. This yields rigorous non-oracle finite intervals. Sieve_physical and sieve_union record [L,U,price,dual].',
         'rows':rows}
    args.output.write_text(json.dumps(out,indent=1)+'\n')
    for r in rows:
        print(r['N'],r['wave_t'],r['wheel_cut'],r['cap_only'],r['physical_prefix_dual'],r['window_union_dual'],r['sieve_physical_dual'],r['sieve_union_dual'],r['actual_interval'])
if __name__=='__main__': main()
