"""Exact reciprocal-mass and joint-character branch audit. No weighted labels choose a seam."""
from fractions import Fraction as F
from pathlib import Path
from math import isqrt,lcm
import json,subprocess,tempfile
HERE=Path(__file__).resolve().parent
S=1<<96
HARD=[163,427,643,1007,1307,1451,1619,1723,10007,100003,100151]
SHARED=[12,60,720,840,9240]
WHEELS=[6,30,210,2310]
def prime(n):return n>=2 and all(n%p for p in range(2,isqrt(n)+1))
def full_decimal(l,u,places=15):
    scale=10**places
    def dec(x):
        a,b=divmod(x,scale)
        return f'{a}.{b:0{places}d}'
    return [dec((l*scale).__floor__()),dec((u*scale).__ceil__())]
def log3():
    # log(3)=2 atanh(1/2); the omitted series is bounded by a geometric tail.
    n=88;y=F(1,2)
    lower=2*sum(y**(2*j+1)/(2*j+1) for j in range(n))
    return lower,lower+2*y**(2*n+1)/((2*n+1)*(1-y*y))
def trial_prefix(low,high,disc):
    D=abs(disc)
    def kr(p):
        if disc==-4:return 1 if p%4==1 else -1
        if disc==12:return (1 if p%4==1 else -1)*(1 if p%3==1 else -1)
        # Independent Jacobi counterpart via (disc / p) directly, for high conductors too.
        val=pow(disc%p,(p-1)//2,p)
        return 1 if val==1 else (0 if not val else -1)
    counts=[0]*4; ticks=[0]*4;np=0
    # Independent primality, exhaustive small cut for each conductor.
    if high < 10**8:
        ps=[p for p in range(low+1,high+1) if prime(p)]
    else:
        # Direct trial division is viable on a short prefix by a prebounded prime bank.
        limit=isqrt(high);sm=bytearray(b'\1')*(limit+1)
        for p in range(2,isqrt(limit)+1):
            if sm[p]:sm[p*p::p]=bytes((limit-p*p)//p+1)
        src=[p for p in range(2,limit+1) if sm[p]]
        ps=[q for q in range(low+1,high+1) if all(q%p for p in src if p*p<=q)]
    for p in ps:
        np+=1
        if kr(p)==1: counts[p%12//3]+=1;ticks[p%12//3]+=S//p
    return np,counts,ticks
def calc(binpath,disc):
    D=abs(disc);low=D*D
    kind=('full_D6' if D<=31 else 'through_D4' if D==163 else 'through_D3' if D<=1723 else 'initial_slice_above_D2')
    upper=D**6 if D<=31 else D**4 if D==163 else D**3 if D<=1723 else low+(1<<25)
    raws=[lcm(D,w) for w in WHEELS]
    anchors=sorted({lcm(abs(disc),a) for a in SHARED}|{lcm(a,12) for a in raws})
    # Every seam, band endpoint and independent trial-control range is frozen before starting the binary.
    check=min(upper,low+64); selected={upper,check,*[k for k in [D**3,D**4,D**6]if low<k<=upper]}
    cuts=sorted(selected|{a-1 for a in anchors if low<a-1<upper})
    lines=subprocess.check_output([str(binpath),str(disc),str(low),*map(str,cuts)],text=True).splitlines()
    table={};zero={'prime_count':0,'ramified':0,'inert':0,'split_count_by_rail':[0]*4,'floor_ticks_by_rail':[0]*4}
    for line,cut in zip(lines,cuts,strict=True):
        end,np,n0,nm,*v=map(int,line.split())
        assert cut==end
        counts=v[::2];ticks=v[1::2];assert np==sum(counts)+nm+n0
        table[cut]={'prime_count':np,'ramified':n0,'inert':nm,'split_count_by_rail':counts,'floor_ticks_by_rail':ticks}
    cha=trial_prefix(low,check,disc)
    assert cha==(table[check]['prime_count'],table[check]['split_count_by_rail'],table[check]['floor_ticks_by_rail'])
    if D==1451:assert table[D**3]['prime_count']==146809611
    def mass(r):return [F(sum(r['floor_ticks_by_rail']),S),F(sum(r['floor_ticks_by_rail'])+sum(r['split_count_by_rail']),S)]
    partial=mass(table[upper]);ll,lh=log3()
    partitions={}
    for a in anchors:
        pref=zero if a-1<=low else table[min(a-1,upper)]
        whole=table[upper]
        parts={}
        for key in ['split_count_by_rail','floor_ticks_by_rail']:
            parts[key]={'head':pref[key], 'tail':[w-h for w,h in zip(whole[key],pref[key])]}
        partitions[a]=parts
    return {'disc':disc,'D':D,'scope':kind,'lower_exclusive':low,'upper_inclusive':upper,
            'target_upper_exclusive':D**6,'reference_all_targets_composite_endpoints':True,
            'joint_raw_anchors':raws,'joint_Klein4_anchors':anchors,'wave0_tail_splits':partitions,
            'bands':{k:{**v,'dyadic_mass_outward_15dp':full_decimal(*mass(v))}for k,v in table.items() if k in selected},
            'mass_outward_15dp':full_decimal(*partial),'ratio_to_log3_outward_15dp':full_decimal(partial[0]/lh,partial[1]/ll)}
def run():
    extra=[next(p for p in range(k,k+1000) if p%4==3 and prime(p)) for k in (250000,500000,750000)]
    extra+=[next(p for p in range(1000000,998999,-1) if p%4==3 and prime(p))]
    ds=[-3,-4,-7,-11,12,-19,-23,-31,*[-d for d in HARD+extra]]
    with tempfile.TemporaryDirectory() as t:
        exe=Path(t)/'harmonic'
        subprocess.run(['c++','-std=c++17','-O3',str(HERE/'harmonic.cpp'),'-o',str(exe)],check=True)
        rows=[calc(exe,d) for d in ds]
    def lower(r):
        v=r['bands'][r['upper_inclusive']];return sum(v['floor_ticks_by_rail'])
    def upper(r):
        v=r['bands'][r['upper_inclusive']];return lower(r)+sum(v['split_count_by_rail'])
    full=[r for r in rows if r['scope']=='full_D6']
    minimum=min(full,key=upper)
    assert all(upper(minimum)<lower(r) for r in full if r is not minimum)
    least=min(rows,key=lower)
    return {'scale':S,'rail_order':[1,5,7,11],'log3_enclosure':full_decimal(*log3(),places=25),
            'full_measured_minimum_conductor':minimum['D'],'full_measured_minimum':minimum['mass_outward_15dp'],
            'full_measured_minimum_over_log3':minimum['ratio_to_log3_outward_15dp'],
            'all_conductors_proven_lower_bound_only':full_decimal(F(lower(least),S),F(lower(least),S))[0],
            'all_conductors_smallest_measured_prefix_D':least['D'],'rows':rows}
if __name__=='__main__':
    (HERE/'HARMONIC.json').write_text(json.dumps(run(),indent=2)+'\n')
