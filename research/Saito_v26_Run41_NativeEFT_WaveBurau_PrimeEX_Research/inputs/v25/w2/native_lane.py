"""Partition physical Dedekind moments on joint D / wheel / Klein-four seams before pricing."""
from pathlib import Path
from fractions import Fraction as F
from math import lcm
import json, subprocess, sys, tempfile
HERE=Path(__file__).resolve().parent
sys.path[:0]=[str(HERE/'native/operators'),str(HERE/'native/banks')]
import evaluate as ev
import prices
from moment_inputs import inputs
from harmonic import HARD, WHEELS

PACKETS={
  'K2K3_subthreshold':[('K2',F(19,20),F(142547,1000000)),('K3',F(19,20),F(857453,1000000))],
  'SECH1':[('SECH1',F(1),F(1))], 'USINH':[('USINH',F(11,10),F(1))],
  'K3':[('K3',F(1),F(1))], 'K4_Pell':[('K4',F(33,25),F(1))]}
def scaled(l,u,S=10**12):return [(l*S).__floor__(),(u*S).__ceil__()]
def joint(d):return sorted({lcm(12,d,w) for w in WHEELS})

def rebuild(cases,legacy):
    # All horizons and cuts are frozen before the sieve.
    jobs=[]
    for d in HARD:
        endpoints={X for dd,X in cases if dd==d}
        cuts={min(a-1,X) for a in joint(d) for X in endpoints}
        jobs.append((d,0,sorted(endpoints|cuts)))
    script,edges=inputs(jobs)
    assert edges==prices.raw()['edges']
    with tempfile.TemporaryDirectory() as td:
        binary=Path(td)/'moments'
        subprocess.run(['c++','-std=c++17','-O3',str(HERE/'native/banks/bank.cpp'),'-o',str(binary)],check=True)
        lines=subprocess.check_output([str(binary)],input=script,text=True).splitlines()
    tables={};totals={}
    for line in lines:
        a=line.split()
        if a[0]=='P':
            d,_,cut,np,nh,*hist=map(int,a[1:]);key=(d,cut)
            tables[key]={};target=tables[key];totals[key]={'pi':np,'higher':nh,'higher_weight_histogram':hist}
        elif a[0]=='B':target[int(a[1])]=list(map(int,a[2:]))
    for key,old in legacy.items():
        assert tables[key]=={r[0]:r[1:] for r in old['moments']}
        assert all(totals[key][k]==old[k] for k in totals[key])
    return tables,totals

def split_moments(whole,H):
    assert H.keys()<=whole.keys()
    tail={}
    for j,v in whole.items():
        h=H.get(j,[0]*len(v));t=[x-y for x,y in zip(v,h,strict=True)]
        assert len(t)==14 and min(t)>=0
        if t[0]:tail[j]=t
        else:assert sum(t)==0
    return tail

def joint_price(d,X,head_index,tail_index,label,need_margin):
    center=ev.N(0);pair=ev.N(0);located=ev.N(0);uncertainty=F(0)
    head=[F(0),F(0)];tail=[F(0),F(0)];direct=[F(0),F(0)]
    offset=ev.N(F(1,2))-ev.N(F(1,2))/ev.iv.log(ev.N(d))
    for f,a,mix in PACKETS[label]:
        h=prices.prime_bounds(d,0,head_index,f,a);t=prices.prime_bounds(d,0,tail_index,f,a)
        w=prices.prime_bounds(d,0,X,f,a)
        assert max(h[0]+t[0],w[0])<=min(w[1],h[1]+t[1])
        assert max(h[2]+t[2],w[2])<=min(w[3],h[3]+t[3])
        for i in (0,1):
            head[i]+=mix*h[i];tail[i]+=mix*t[i];direct[i]+=mix*w[i]
        radius=(h[3]-h[2])+(t[3]-t[2])
        low=h[0]+t[0]-radius;high=h[1]+t[1]+radius
        uncertainty+=mix*(high-low)
        if need_margin:
            c,g=ev.constant(d)
            base=2*ev.H(f,a,F(1,2))+c+g*ev.arch(f,a)-ev.interval(low,high)
            center+=ev.N(mix)*(ev.H(f,a)-base);pair+=ev.N(mix)*(2*ev.H(f,a)-base)
            located+=ev.N(mix)*(2*ev.H(f,a,offset)-base)
    prices_out={'head':scaled(*head),'tail':scaled(*tail),'whole':scaled(*direct),'scale':10**12}
    if not need_margin:return prices_out
    return {'central_ticks':ev.box(center),'real_pair_ticks':ev.box(pair),
            'real_symmetric_pair_at_beta_1_minus_half_over_logD_ticks':ev.box(located),
            'enclosure_width_for_prime_component':str(uncertainty),'component_prices':prices_out}

def run():
    prices.raw.cache_clear();prices.source.cache_clear();prices.prime_bounds.cache_clear()
    bank=prices.raw()['records'];legacy={}
    for k,v in bank.items():
        d,_,X=map(int,k.split(','));legacy[(d,X)]=v
    cases=list(legacy)
    for d in HARD:
        if not any(dd==d for dd,_ in cases):
            cases.append((d,max(max(joint(d))+(1<<20),min(d*d,250000000))))
    tables,totals=rebuild(cases,legacy);rows=[]
    def register(d,idx,part):
        bank[f'{d},0,{idx}']={'moments':[[j,*v] for j,v in part.items()]}
    for d,X in cases:
        whole=tables[(d,X)];register(d,X,whole)
        comparisons=[];margins={};primary=joint(d)[0]
        for A in joint(d):
            cut=min(A-1,X);H=tables[(d,cut)];T=split_moments(whole,H)
            # Negative indices identify disjoint physical slices within this process.
            head_index=-cut;tail_index=-((1<<50)+X*10**10+A)
            register(d,head_index,H);register(d,tail_index,T)
            prices_by_packet={}
            if A==primary:
                for label in PACKETS:
                    m=joint_price(d,X,head_index,tail_index,label,True)
                    margins[label]=m;prices_by_packet[label]=m['component_prices']
            else:
                # Independently reprice the bins for the kernel mixture that prices the inert guard.
                prices_by_packet['K2K3_subthreshold']=joint_price(d,X,head_index,tail_index,'K2K3_subthreshold',False)
            comparisons.append({'chiral_joint_anchor':A,'wave0_covered_through':cut,'tail_nonempty_domain':X>cut,
                'weighted_prime_power_count_in_each_slice':[sum(v[0] for v in part.values())for part in (H,T)],
                'physical_prime_power_prices':prices_by_packet})
        rows.append({'D':d,'X':X,'source_horizon':'historical physical moments independently regenerated' if (d,X) in legacy else 'new full physical prefix',
                     'source_counts':totals[(d,X)],'wave0_endpoint_exclusive':primary,'kernel_scale':10**9,
                     'split_before_evaluation':True,'raw_joint_anchors':[lcm(d,w)for w in WHEELS],
                     'native_anchor_comparisons':comparisons,'packets':margins})
    return rows
if __name__=='__main__':
    (HERE/'NATIVE_MARGINS.json').write_text(json.dumps(run(),indent=2)+'\n')
