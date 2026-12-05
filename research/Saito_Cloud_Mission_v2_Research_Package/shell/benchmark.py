"""Exact endpoint, proper-onset, pair-intersection and GPF-first check of the six shells."""
import json
import math
from pathlib import Path
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent
S=10**9
DEN=20
NS=(1000,4000,14400,48925,100000,250000)
P55=[i for i in range(2,258) if all(i%j for j in range(2,math.isqrt(i)+1))]
assert len(P55)==55

def groups(ps,k):
    g=[1]*k
    for p in ps:
        i=min(range(k),key=g.__getitem__)
        g[i]*=p
    return g

def phi(g):
    return math.prod(p-1 for p in P55 if g%p==0)

def reset(ps,k):
    w=math.prod(ps)
    d={1:DEN,**{g:-phi(g)*DEN//k for g in groups(ps,k)}}
    return lambda j:d.get(math.gcd(j,w),0)

CAN={1:20,2:0,3:0,5:0,6:-20,10:-20,15:-20,30:-20}
RMS={1:20,2:-1,3:-1,5:0,6:-17,10:-16,15:-16,30:-32}
BANKS={'canonical_30':lambda j:CAN[math.gcd(j,30)],'minimum_jump_30':lambda j:RMS[math.gcd(j,30)],
       'sharp_30_k1':reset([2,3,5],1),'distributed_210_k2':reset([2,3,5,7],2),
       'distributed_257primorial_k2':reset(P55,2)}
PERIOD=dict(zip(BANKS,(30,30,30,210,math.prod(P55))))
def ceil(a,b):
    return -(-a//b)
def eighth(a):
    return math.isqrt(math.isqrt(math.isqrt(a)))
def run(n,exe):
    L=n*n; P=L+n; U=P+n
    t=eighth(n**9*S**8)
    assert t**8<=n**9*S**8<(t+1)**8
    results={}
    waves={name:{} for name in BANKS}
    owner_mass={name:{} for name in BANKS}
    maxj=U*S//t
    first=list(range(maxj+1))
    for d in range(2,math.isqrt(maxj)+1):
        if first[d]==d:
            for j in range(d*d,maxj+1,d):
                if first[j]==j: first[j]=d
    for bank in BANKS:
        results[bank]=[[0]*8 for _ in range(2)]
    p=subprocess.run([str(exe),str(n),str(t//S)],capture_output=True,check=True,text=True)
    for line in p.stdout.splitlines():
        j,i,c47,c97,ones,pairs,triples,quads,count,actual_lo,actual_hi,log_low,log_high=map(int,line.split())
        count_lower=max(0,c97-ones)
        count_upper=min(c97,c97-ones+pairs)
        lower3=max(count_lower,c97-ones+pairs-triples)
        upper4=min(count_upper,c97-ones+pairs-triples+quads)
        assert count_lower<=lower3<=count<=upper4<=count_upper<=c47
        for name,weight in BANKS.items():
            a=weight(j); r=results[name][i]
            w=waves[name].setdefault((j-1)//PERIOD[name],[0]*8)
            lpf=first[j]
            if PERIOD[name]%lpf: assert a==weight(j//lpf)
            clear=lpf>math.isqrt(n)
            if clear: assert lpf==j
            g=math.gcd(j,PERIOD[name])
            if a:
                key=('head_clear' if clear else 'head_hit')+'_gcd_'+str(g)
                om=owner_mass[name].setdefault(key,[0,0,0])
                om[0]+=count
                om[1]+=a*(actual_lo if a>0 else actual_hi)
                om[2]+=a*(actual_hi if a>0 else actual_lo)
            previous=r.copy()
            r[0]+=a*(actual_lo if a>=0 else actual_hi)
            r[1]+=a*(actual_hi if a>=0 else actual_lo)
            r[4]+=max(0,a)*c47*log_high
            r[5]+=a*(c97*log_high if a>=0 else count_lower*log_low)
            r[6]+=a*(count_upper*log_high if a>=0 else count_lower*log_low)
            r[7]+=a*(upper4*log_high if a>=0 else lower3*log_low)
            for z in (0,1,4,5,6,7): w[z]+=r[z]-previous[z]
    for j in range(2,U*S//t+1):
        for i,(lo,hi) in enumerate(((L,P),(P,U))):
            low=max(0,hi*S//j-max(ceil(lo*S,j),t+1))
            high=max(0,ceil(hi*S,j)-max(lo*S//j,t))
            for name,weight in BANKS.items():
                a=weight(j);r=results[name][i]
                w=waves[name].setdefault((j-1)//PERIOD[name],[0]*8)
                w[2]+=a*(low if a>=0 else high); w[3]+=a*(high if a>=0 else low)
                r[2]+=a*(low if a>=0 else high)
                r[3]+=a*(high if a>=0 else low)
    def fmt(z):
        rlo,rhi,glo,ghi,gap47,stage97,stage2,stage4=z
        # Report six-decimal limits as integer millionths of full N for both halves.
        lo=lambda x: x*10**6//(DEN*S*n)
        hi=lambda x:ceil(x*10**6,DEN*S*n)
        assert rlo<=rhi<=stage4<=stage2<=stage97<=gap47
        return {'S':[lo(rlo),hi(rhi)],'geometry':[lo(glo),hi(ghi)],
                'D':[lo(rlo-ghi),hi(rhi-glo)],'cap47_D_upper':hi(gap47-glo),
                'first_owner97_D_upper':hi(stage97-glo),'pair_Pven_D_upper':hi(stage2-glo),'four_clock_D_upper':hi(stage4-glo)}
    output={}
    for name,rr in results.items():
        overall=list(map(sum,zip(*rr)))
        entries=waves[name]; period=PERIOD[name]
        assert list(map(sum,zip(*entries.values())))==overall
        complete={i:r for i,r in entries.items() if i>=1 and (i+1)*period*(t+1)<=L*S}
        partial={i:r for i,r in entries.items() if i not in complete}
        def combine(data):
            return fmt(list(map(sum,zip(*data.values()))) if data else [0]*8)
        worst=max(complete,key=lambda k:complete[k][7]-complete[k][2],default=None)
        output[name]={'full':fmt(overall),'lower':fmt(rr[0]),'upper':fmt(rr[1]),
             'signed_native_owner_contributions':{key:{'prime_marks':v[0],
               'S_over_N':[v[1]*10**6//(DEN*S*n),ceil(v[2]*10**6,DEN*S*n)]} for key,v in owner_mass[name].items()},
             'complete_waves':len(complete),'complete_wave_total':combine(complete),
             'all_partial_wave_total':combine(partial),'largest_complete_four_clock_upper':None if worst is None else
             {'j_start':worst*period+1,'j_end':(worst+1)*period,'data':fmt(complete[worst])}}
    return output

def main():
    with tempfile.TemporaryDirectory() as d:
        exe=Path(d)/'scan'
        subprocess.run(['c++','-O3','-std=c++17',str(HERE/'quotient_scan.cpp'),'-o',str(exe)],check=True)
        vals={n:run(n,exe) for n in NS}
    out={'unit':'integer millionths of N. Each half uses the SAME full N denominator.',
        'beta':'9/8','genuine_conductor_admissible_at_these_scales':False,
        'benchmark_banks':'fixed banks; 210 K=2 is an early illustrative grouping; 257# is the first stage with K=2 in the asymptotic rule, frozen far below its admissible N',
        '257primorial_groups':list(map(str,groups(P55,2))),
        'physical_set_check':'full j-first prime-mark sets compared exactly with independently segmented m-first GPF composite sets',
        'construction':'Bonferroni one/two-strike bounds intersected with proper fixed head capacity, summed over true cells within waves. Log enclosure at physical cell endpoints.',
        'N':vals}
    (HERE/'shells.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':
    main()
