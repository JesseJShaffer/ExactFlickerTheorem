"""Full cofactor-incidence, pronic, many-anchor and physical-census replay."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
S=10**7
O=10**6
W=(-2,-1,1,2,1,-1)
FIRST,LAST=998100,1001900
BASE=1000000
HIGH=10000000
HI_OFF=[*range(-1900,1901),-19000,-4000,4000,19000]
def ceil(a,b): return -(-a//b)

def table():
    # Rational atanh series for the dyadic mantissa 1+i/1024.
    b=[]
    for i in range(1025):
        u=F(i,2048+i)
        total=sum((2*u**k/k for k in range(1,36,2)),F(0))
        err=2*u**37/(37*(1-u*u))
        low=int(total*S)
        assert int((total+err)*S)==low
        b.append((low-1,low+2))
    return b

def spec(n):
    u=n*(n+2)
    cut=isqrt(isqrt(isqrt(n**9)))
    assert cut**8<=n**9<(cut+1)**8 and u//(cut+1)<=isqrt(u//2)
    assert 1024*u<2**63
    return f'{n} {cut} 0\n'

def run_engines():
    compiler=shutil.which('g++') or shutil.which('clang++')
    if not compiler:raise RuntimeError('C++17 compiler required')
    tt=''.join(f'{a} {b}\n' for a,b in table())
    ns=[51,*range(FIRST,LAST+1)]
    with TemporaryDirectory() as d:
        ex={}
        for prog in ('owner','high_head','physical'):
            ex[prog]=Path(d)/prog
            subprocess.run([compiler,'-O3','-std=c++17',str(HERE/(prog+'.cpp')),'-o',ex[prog]],check=True)
        def batch(group):
            return subprocess.check_output([ex['owner']],text=True,input=tt+''.join(spec(n) for n in group)).splitlines()
        with ThreadPoolExecutor(3) as pool:
            groups=list(pool.map(batch,[ns[k::3] for k in range(3)]))
        hiargs=[BASE,*(HIGH+i for i in sorted(HI_OFF))]
        with ThreadPoolExecutor(3) as pool:
            halves=[hiargs[:len(hiargs)//2],hiargs[len(hiargs)//2:]]
            hi=[pool.submit(subprocess.check_output,[ex['high_head']],text=True,input=tt+''.join(f'{n}\n' for n in group)) for group in halves]
            phy=pool.submit(subprocess.check_output,[ex['physical']],text=True,input=f'{FIRST} {LAST}\n')
            return [line for g in groups for line in g],[s for f in hi for s in f.result().splitlines()],phy.result().splitlines()

def add(*v): return sum(x for x,y in v),sum(y for x,y in v)
def mul(k,v): return (k*v[0],k*v[1]) if k>=0 else (k*v[1],k*v[0])
def sub(a,b): return add(a,mul(-1,b))
def dot(w,v): return add(*(mul(i,b) for i,b in zip(w,v)))
def scale(v,n):return [v[0]*O//(S*n),ceil(v[1]*O,S*n)]
def project(cells):
    h,t=cells
    x,y=dot(W,t),dot(W[1:]+W[:1],t)
    # A signed product is represented by two common translates. Using a
    # fixed box corner changes its radius by at most twice the largest width.
    return dot(W,h), x, y, 2*max(x[1]-x[0],y[1]-y[0])
def root_radius(x,y):
    r=isqrt((4*(x*x-x*y+y*y)+2)//3)
    return r+(3*r*r<4*(x*x-x*y+y*y))

def decode(lines):
    out={}
    for line in lines:
        fields=list(map(int,line.split()));n=fields[0]
        assert len(fields)==73 and n not in out
        it=iter(fields[1:])
        obj=[[[tuple([next(it),next(it)]) for r in range(6)] for side in range(2)] for half in range(3)]
        assert all(v==(0,0) for side in obj[1] for v in side)
        halves=[obj[0],obj[2]]
        joint=[[add(*z) for z in zip(halves[0][s],halves[1][s])] for s in range(2)]
        out[n]=[joint,*halves]
    return out

def smallcheck(data,tt):
    n=51;u=n*(n+2);cut=isqrt(isqrt(isqrt(n**9)))
    acc=[[[[0,0] for _ in range(6)] for _ in range(2)] for _ in range(2)]
    for j in range(2,u//(cut+1)+1):
        for q in range(max(cut,n*n//j)+1,u//j+1):
            if any(q%p==0 for p in range(2,isqrt(q)+1)):continue
            e=q.bit_length()-1;a=1<<e;k,r=divmod(1024*q,a);den=k*a
            lo=e*tt[-1][0]+tt[k-1024][0]+(r*S//den)*2047//2048
            hi=e*tt[-1][1]+tt[k-1024][1]+ceil(r*S,den)
            assert j*q!=n*(n+1)
            v=acc[int(j*q>n*(n+1))][int(j>6)][j%6];v[0]+=lo;v[1]+=hi
    assert all(tuple(acc[i][s][r])==data[n][i+1][s][r] for i in range(2) for s in range(2) for r in range(6))

def mult(a,b):
    terms=[x*y for x in a for y in b];return min(terms),max(terms)
def moments(keys,cells):
    # Remove known linear drift per window. All window widths are complete.
    g=[]
    j6=[]
    for n in keys:
        h=cells[n]
        vals=[sub(mul(30*W[j%6],h[j%6]),(W[j%6]*(60//j)*n*S,)*2) for j in range(2,7)]
        assert all(60%j==0 for j in range(2,7))
        g.append(add(*vals[:4]));j6.append(vals[4])
    def cov(a,b):
        return sub(mul(len(a),add(*(mult(x,y) for x,y in zip(a,b)))),mult(add(*a),add(*b)))
    v1,v2,c=cov(g,g),cov(j6,j6),mul(2,cov(g,j6))
    total=cov([add(a,b) for a,b in zip(g,j6)],[add(a,b) for a,b in zip(g,j6)])
    assert total[0]>0
    def rat(b):
        allvals=[F(x,y) for x in b for y in total]
        return [int(min(allvals)*O//1),ceil(max(allvals).numerator*O,max(allvals).denominator)]
    return dict(variance_shares_outward_millionths=dict(head_j2_to_j5=rat(v1),head_j6=rat(v2),twice_covariance=rat(c)),
                exact_variance_numerators_ticks2=dict(first_group=v1,j6=v2,twice_covariance=c,full=total),
                variance_denominator=(len(keys)*30*S)**2)

def head_summary(ns,central,heads):
    signed={n:dot(W,h) for n,h in heads.items() if n in ns}
    drops={n:scale(sub(v,signed[central]),n) for n,v in signed.items()}
    min_drop=[min(x[i] for x in drops.values()) for i in range(2)]
    def rx(v):
        return [min(scale(v[n],n)[0] for n in ns),max(scale(v[n],n)[1] for n in ns)]
    return dict(count=len(ns),span=[min(ns),max(ns)],central_shell=central,worst_direct_signed_change=min_drop,
            worst_drop_target=min(drops,key=lambda n:drops[n][0]),signed_head_over_n_range=rx(signed),
            variance=moments(ns,heads))

def radius_costs(n,nd,anchors_data):
    x,y,err=nd
    return [0 if a==n else root_radius(x-i,y-j)+err+e for a,i,j,e in anchors_data]

def test_group(ns,profiles,lb,rows=None):
    good=[];unknown=[]
    for a in ns:
        h,x,_,_=profiles[a][0]
        b=add(h,x)
        if b[0]>=a*lb[1]:good.append(a)
        elif b[1]>=a*lb[0]:unknown.append(a)
    assert not unknown and good
    K=len(good);a0=min(good,key=lambda a:abs(a-BASE))
    k=max(1,ceil(147581*len(ns),10**6)) # finite sensitivity, not a finite theorem
    coords=[[(a,profiles[a][s][1][0],profiles[a][s][2][0],profiles[a][s][3]) for a in good] for s in range(3)]
    sumxy=[(sum(v[1] for v in c),sum(v[2] for v in c),sum(v[3] for v in c)) for c in coords]
    # All intercepts are doubled ticks, to support source splitting by imbalance.
    weak=[]; strong=[]
    for s in range(3):
        wl=[];al=[]
        for a in good:
            h,x,_,_=profiles[a][s];hp,xp,_,_=profiles[a][3-s if s else 0]
            hemi=add(h,x);comp=add(hp,xp);d=sub(hemi,comp)[0]
            w0=2*a*lb[0] if s==0 else a*lb[0]+d
            wl.append(w0-2*h[1]);al.append(2*x[0])
        weak.append(wl);strong.append(al)
    membership={a:i for i,a in enumerate(good)}
    wi=list(map(sum,weak));ai=list(map(sum,strong));cidx=good.index(a0)
    vals=[]
    for n in ns:
        summaries=[]
        for s in range(3):
            hn,xx,yy,e=profiles[n][s];x,y=xx[0],yy[0]
            d=radius_costs(n,(x,y,e),coords[s]);cost=sum(d)
            sx,sy,se=sumxy[s]
            bary=root_radius(K*x-sx,K*y-sy)+K*e+se
            # Both are positive upper estimates. Taking their min also avoids
            # a one-tick rounding inversion at the all-equal edge.
            bary=min(cost,bary)
            def floor(i):
                return i*O//(2*K*S*n)
            direct=2*hn[0]+weak[s][cidx]-2*d[cidx]
            row=dict(single=floor(K*direct),mean=floor(2*K*hn[0]+wi[s]-2*cost),
                     bary=floor(2*K*hn[0]+wi[s]-2*bary),
                     measured_bary=floor(2*K*hn[0]+ai[s]-2*bary),
                     mean_radius_hi=ceil(cost*O,K*S*n),bary_radius_hi=ceil(bary*O,K*S*n))
            if n in membership and K>1:
                t=membership[n]
                i=wi[s]-weak[s][t]
                rc=min(cost,root_radius(K*x-sx,K*y-sy)+(K-1)*e+se-e)
                row['leave_target_out_mean']=((2*(K-1)*hn[0]+i-2*cost)*O)//(2*(K-1)*S*n)
                row['leave_target_out_bary']=((2*(K-1)*hn[0]+i-2*rc)*O)//(2*(K-1)*S*n)
            if s==0:
                # Any unknown qualifying subset of >=k anchors after these
                # particular heads and moment vectors have been observed.
                edges=sorted(2*hn[0]+w-2*r for w,r in zip(weak[0],d))
                row['arbitrary_k_mean']=sum(edges[:k])*O//(2*k*S*n)
            summaries.append(row)
        vals.append(summaries)
        if rows is not None:
            f,l,r=summaries
            rows.append((n,int(n in membership),*(f[k] for k in ('single','mean','bary','measured_bary','leave_target_out_mean','leave_target_out_bary','arbitrary_k_mean','mean_radius_hi','bary_radius_hi')),l['bary'],r['bary'],min(l['bary'],r['bary'])))
    def summarize(s):
        keys=list(vals[0][s]);out={}
        for name in keys:
            v=[(r[s][name],n) for r,n in zip(vals,ns)]
            score,at=(max(v) if name.endswith('_hi') else min(v))
            out[name]=dict(extreme=score,at=at)
        return out
    comb={}
    for key in ('single','mean','bary','measured_bary'):
        joint=min((row[1][key]+row[2][key],n) for row,n in zip(vals,ns))
        both=min((min(row[1][key],row[2][key]),n) for row,n in zip(vals,ns))
        comb[key]=dict(joint_sum_millionths=list(joint),simultaneous_min_millionths=list(both))
    minimum_actual=[min((scale(add(p[s][0],p[s][1]),n)[0],n) for n,p in profiles.items() if n in ns) for s in range(3)]
    return dict(full_carrier=True,prefix_cap_used=False,span=[ns[0],ns[-1]],targets=len(ns),
              identified_anchors=K,possible_undecided=len(unknown),direct_source=a0,k_sensitivity=k,
              verified_source_minima=minimum_actual,whole=summarize(0),lower=summarize(1),upper=summarize(2),
              combined=comb,minimum_source_imbalance_per_n=min(scale(sub(add(profiles[n][1][0],profiles[n][1][1]),add(profiles[n][2][0],profiles[n][2][1])),n)[0] for n in good),
              maximum_source_imbalance_per_n=max(scale(sub(add(profiles[n][1][0],profiles[n][1][1]),add(profiles[n][2][0],profiles[n][2][1])),n)[1] for n in good))

def block_suppliers():
    e=F(6573568213,31250000000000)
    rows=[]
    for c in [F(10004,10000),F(10019,10000),F(10054,10000)]:
        width=2*e*(c*c+1)/(c*c-1)
        loss=F(59,20)*width
        floor=F(7,30)-loss
        rows.append(dict(c=str(c),full_tail_block_lower=str(floor),lower_millionths=floor.numerator*O//floor.denominator,tail_mean_center='7/30',loss=str(loss)))
    return rows

def build(raw,high,phys):
    tt=table();d=decode(raw)
    smallcheck(d,tt);d.pop(51)
    ns=sorted(d);assert ns==list(range(FIRST,LAST+1))
    heads={n:d[n][0][0] for n in ns}
    big={}
    for line in high:
        it=iter(map(int,line.split()));n=next(it)
        h=[(0,0)]*6
        for j in range(2,7):h[j%6]=(next(it),next(it))
        assert next(it,None) is None
        big[n]=h
    assert big.pop(BASE)==heads[BASE]
    assert sorted(big)==[HIGH+i for i in sorted(HI_OFF)]
    physrows=[tuple(map(int,s.split())) for s in phys]
    assert [r[0] for r in physrows]==ns
    counts={label:min((f(a,b),n) for n,a,b in physrows) for label,f in
             [('lower',lambda a,b:a),('upper',lambda a,b:b),('simultaneous',min),('joint',lambda a,b:a+b)]}
    assert counts['simultaneous'][0]>0
    pp={n:[project(v) for v in d[n]] for n in ns}
    proper=list(range(BASE,BASE*10019//10000))
    # The full symmetric diagnostic spans ~two fixed-ratio blocks.
    rows=[]
    groups=[test_group(ns,pp,tt[-1],rows),test_group(proper,pp,tt[-1])]
    text="n,observed_anchor,single,average,centroid,measured_source_centroid,leave_out_avg,leave_out_centroid,worst_k_avg,avg_radius_upper,centroid_radius_upper,lower_centroid,upper_centroid,simultaneous_centroid,physical_prime_lower_count,physical_prime_upper_count\n"
    text+=''.join(','.join(map(str,(*r,a,b)))+'\n' for r,(_,a,b) in zip(rows,physrows))
    digest=lambda seq:hashlib.sha256(('\n'.join(seq)+'\n').encode()).hexdigest()
    return dict(units='outward millionths of target n for scores and radii',full_carrier=True,prefix_cap_used=False,
        block_suppliers=block_suppliers(),identified_anchors_use_target_data=True,main_band=groups[0],one_proper_ratio_block=groups[1],
        head_1m=head_summary(ns,BASE,heads),head_10m=head_summary(sorted(big),HIGH,big),
        offsets_10m=dict(dense=[-1900,1900],extra=[-19000,-4000,4000,19000]),high_head_dense_core=head_summary(list(range(HIGH-1900,HIGH+1901)),HIGH,big),
        original_physical_primes=dict(complete_integer_census=True,minima_count_and_index=counts,midpoint_count=0),
        owner_profile_sha256=digest(sorted(raw,key=lambda l:int(l.split()[0]))),
        larger_head_sha256=digest(sorted(high,key=lambda l:int(l.split()[0]))),physical_count_sha256=digest(phys)),text

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--write',action='store_true')
    args=p.parse_args()
    r, rows=build(*run_engines())
    whole=r['main_band']['whole']
    assert 5*whole['single']['extreme']>4*693148
    assert 7*whole['mean']['extreme']>6*693148
    assert 7*whole['bary']['extreme']>6*693148
    assert 8*r['main_band']['combined']['bary']['simultaneous_min_millionths'][0]>3*693148
    assert table()[-1][1]*10**6 < 693148*S
    for name,content in [('receipt.json',json.dumps(r,indent=2,sort_keys=True)+'\n'),('targets.csv',rows)]:
        path=HERE/name
        if args.write:path.write_text(content)
        elif path.read_text()!=content:raise ValueError(f'Transport receipt differs: {name}')
    print('Verified native two-half owner transport, anchor means, head covariance and physical half counts.')
if __name__=='__main__':main()
