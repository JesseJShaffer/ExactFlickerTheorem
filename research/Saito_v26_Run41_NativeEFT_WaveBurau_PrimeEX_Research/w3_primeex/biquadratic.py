"""Klein-four harmonic rails and same-prime-power biquadratic prices."""
from pathlib import Path
from fractions import Fraction as F
import subprocess, sys
from math import lcm,isqrt
from tower import DEC

HERE=Path(__file__).resolve().parent
OLD=HERE.parent/'inputs/v25/w2'
sys.path[:0]=[str(OLD/'native/operators'),str(OLD/'native/banks')]
import evaluate as E
import prices
from moment_inputs import inputs
Q=1<<96

def bands(rows,tmp):
    exe=tmp/'harmonic'
    subprocess.run(['c++','-O3','-std=c++17',str(OLD/'harmonic.cpp'),'-o',str(exe)],check=True)
    out=[]
    for P,d in rows:
        floor=d*d;span=1<<26;last=floor+span
        raw=lcm(12,d);wall=raw*((floor+span//2+raw-1)//raw)
        cuts=[floor+128,wall-1,last]
        assert floor<cuts[0]<cuts[1]<cuts[2] and wall%12==0
        lines=subprocess.check_output([str(exe),str(-d),str(floor),*map(str,cuts)],text=True).splitlines()
        blocks=[]
        for s in lines:
            end,np,z,neg,*v=map(int,s.split())
            cnt=v[::2];ticks=v[1::2]
            assert np==sum(cnt)+neg+z
            blocks.append((end,cnt,ticks))
        (_,_,_),(end,H,ph),(end2,all_,pa)=blocks
        tail=[a-h for a,h in zip(all_,H)];pt=[a-h for a,h in zip(pa,ph)]
        def interval(ix):
            a=sum(pa[i] for i in ix);c=sum(all_[i] for i in ix)
            return [a,a+c]
        sample=[]
        for p in range(floor+1,cuts[0]+1):
            if all(p%q for q in range(2,isqrt(p)+1)) and pow(p%d,(d-1)//2,d)==1:
                wave,r=divmod(p,wall);u,rem=divmod(p,P)
                sample.append([p,wave,r,P,u,rem,p,1,1,p,1])
        assert len(sample)==sum(blocks[0][1])
        out.append({'D':d,'complete_upper_exclusive':d**6,'measured_open_closed':[floor,last],
            'positive_lower_bound_for_full_band':True,'joint_A':wall,
            'split_before_scoring':True,'rail_order':[1,5,7,11],'rail_count_head':H,'rail_count_tail':tail,
            'head_lower_ticks':ph,'tail_lower_ticks':pt,'mass_full_slice':interval(range(4)),
            'totally_split_biquadratic_minus3':interval([0,2]),
            'totally_split_biquadratic_minus4':interval([0,1]),
            'totally_split_biquadratic_plus12':interval([0,3]),
            'all_three_characters_plus':interval([0]),
            'unconditional_project_all_D_lower_strict':'1/'+str(18720*d**3),
            'sample_shear_and_species':sample})
    return out

def repulsion(rows,tmp):
    exe=tmp/'moments'
    subprocess.run(['c++','-O3','-std=c++17',str(OLD/'native/banks/bank.cpp'),'-o',str(exe)],check=True)
    pairs=[(3,d) for _,d in rows]
    X=25000000
    jobs=[(a,b,[lcm(12,a,b)-1,X]) for a,b in pairs]
    script,edges=inputs(jobs)
    bank=prices.raw()
    assert edges==bank['edges']
    results=subprocess.check_output([str(exe)],input=script,text=True).splitlines()
    by={}
    for line in results:
        data=line.split()
        if data[0]=='P':
            a,b,cut,*counts=map(int,data[1:]);key=(a,b,cut);by[key]={}
        elif data[0]=='B':
            j,*v=map(int,data[1:]);by[key][j]=v
    out=[]
    for a,b in pairs:
        A=lcm(12,a,b);h=by[a,b,A-1];all_=by[a,b,X]
        tail={k:[x-y for x,y in zip(v,h.get(k,[0]*len(v)),strict=True)] for k,v in all_.items()}
        assert all(min(v)>=0 for v in tail.values())
        tail={k:v for k,v in tail.items() if v[0]}
        for cut,which in ((A-1,h),(-A,tail),(X,all_)):
            bank['records'][f'{a},{b},{cut}']={'moments':[[i]+v for i,v in sorted(which.items())]}
        c,g=E.constant((a,b));f='K3';scale=F(1)
        p,q,r=([F(x) for x in prices.prime_bounds(a,b,cut,f,scale)] for cut in (A-1,-A,X))
        assert max(p[0]+q[0],r[0])<=min(p[1]+q[1],r[1])
        width=p[3]-p[2]+q[3]-q[2]
        budget=2*E.H(f,scale,F(1,2))+c+g*E.arch(f,scale)-E.interval(p[0]+q[0]-width,p[1]+q[1]+width)
        box=lambda v:E.box(v,DEC)
        def margin(s,t):return 2*E.H(f,scale,s-F(1,2))+2*E.H(f,scale,t-F(1,2))-budget
        lo,hi=1<<19,1<<20
        if box(margin(F(1,2),F(1,2)))[0]>0:hi=lo
        elif box(margin(F(1),F(1)))[0]<=0:hi=None
        else:
            while hi-lo>1:
                m=(hi+lo)//2
                if box(margin(F(m,1<<20),F(m,1<<20)))[0]>0:hi=m
                else:lo=m
        out.append({'field_discriminant_pair':[-a,-b],'prefix_X':X,'joint_A':A,
            'head_terms':sum(v[0] for v in h.values()),'tail_terms':sum(v[0] for v in tail.values()),
            'K3_budget':box(budget),'open_real_pairs_central_limit_margin':box(margin(F(1,2),F(1,2))),
            'first_diagonal_sufficient_dyadic_tick20':hi})
    return out
