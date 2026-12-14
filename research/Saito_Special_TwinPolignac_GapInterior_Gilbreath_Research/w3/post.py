from forecast import *
from collections import Counter
from hashlib import sha256
from math import comb,gcd
import tempfile,subprocess
from functools import lru_cache

def check_seal():
    rows=(ROOT/'FORECAST_COMMITMENTS.txt').read_text().splitlines();assert len(rows)==8
    for row in rows:
        h,k=row.split();assert sha256((ROOT/k).read_bytes()).hexdigest()==h
def tri(deg,r):
    n=deg*(deg+1)//2
    direct=n*sum((-1)**k*comb(r,k)for k in range(deg-1))+(-1)**(deg-1)*(n-1)*comb(r,deg-1)+(-1)**deg*(n-deg)*comb(r,deg)
    if r:
        assert direct*2==(-1)**deg*comb(r-1,deg-2)*(r-deg)*(r-deg-1)
    return direct
def ceil(v):return -(-v.numerator//v.denominator)
def frontier(deg,hist):
    cap=max(14,len(hist)-1)
    moments=[sum(n*comb(r,k) for r,n in enumerate(hist))for k in range(deg+1)]
    by_l1={}
    for roots,coef in bank(deg,cap):
        l1=F(sum(map(abs,coef)),coef[0]);raw=F(sum(a*b for a,b in zip(moments,coef)),coef[0])
        if l1 not in by_l1 or raw>by_l1[l1][0]:by_l1[l1]=(raw,roots)
    front=[];last=None
    for cost,(v,roots) in sorted(by_l1.items()):
        if last is None or v>last:
            last=v
            p0=geode(roots,0)
            assert all(geode(roots,r)<=0 for r in range(1,max(32,len(hist))+1))
            assert v==F(sum(n*geode(roots,r)for r,n in enumerate(hist)),p0)
            front.append([str(cost),str(v),list(roots)])
    return dict(degree=deg,max_root_start=cap,candidates=len(bank(deg,cap)),pareto=front,lb=ceil(last),winner=front[-1][2])
def main():
    check_seal()
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'interior'
        subprocess.run(['g++','-std=c++17','-O3','-march=native',str(ROOT/'w3/interior.cpp'),'-o',str(exe)],check=True)
        txt=subprocess.check_output([exe,td],text=True)
        from crossovers import locate
        cross=locate(Path(td),txt)
        from event_audit import audit
        cross["direct_triangular_event_checks"] = audit(Path(td), txt, cross)
        dump(ROOT/'receipts/w3_crossovers.json',cross)
    cells={}
    for line in txt.splitlines():
        mode,*cells0=line.split();v=list(map(int,cells0))
        if mode=='X':
            x,n=v;state=cells[x]=dict(pi=n,pairs={},gaps={},hist={},start=5)
        elif mode=='P':
            d,t,s=v;state['pairs'][d]=t;state['gaps'][d]=s
        elif mode=='G':d,s=v;state['gaps'][d]=s
        elif mode=='H':d,*h=v;state['hist'][d]=h
        elif mode=='T':state['triple_026_046']=v
        elif mode=='M':state['gap12_interior_masks']=v
    assert cells[10**9]['pi']==50847534
    positives=[];geodes=[];singular=[]
    for x,o in cells.items():
        h,t,s=o['hist'],o['pairs'],o['gaps']
        assert sum(s.values())==o['pi']-3 and len(t)==105
        for d,hist in h.items():
            assert hist[0]==s[d] and sum(hist)==t[d]
        for d in (2,4):assert t[d]==s[d]
        assert t[6]-sum(o['triple_026_046'])==s[6]
        masks=o['gap12_interior_masks']
        moments=[sum(comb(k.bit_count(),j)*count for k,count in enumerate(masks)) for j in range(4)]
        assert moments==[sum(comb(r,j)*ct for r,ct in enumerate(h[12]))for j in range(4)]
        assert sum((-1)**j*ct for j,ct in enumerate(moments))==s[12]
        o['gap12_moments']=moments
        best=max(s.values());o['champions']=[d for d,v in s.items() if v==best]
        sr={str(d):str(F(s[d],s[b])) for d,b in ((30,6),(6,2),(210,30))}
        singular.append(dict(X=x,D30_D6=sr['30'],D6_D2=sr['6'],D210_D30=sr['210'],model_comparisons=[
              dict(d=d,pair_normalized=str(series(d)[0]),sum_triple_normalized=str(series(d)[1]),empirical_mean=str(F(sum(r*n for r,n in enumerate(h[d])),t[d])),
              predicted_mean_display=[rational_decimal(a) for a in mean(d,x)])for d in h]))
        if x<10**6:continue
        for d in (12,30,42,60,90,210):
            hist=h[d];total=sum(hist)
            bounds={}
            for deg in (3,4,5,6,7):
                den=deg*(deg+1)//2;val=F(sum(tri(deg,r)*n for r,n in enumerate(hist)),den)
                bounds[deg]=ceil(val) if deg%2 else val.numerator//val.denominator
                assert bounds[deg]<=hist[0] if deg%2 else bounds[deg]>=hist[0]
            adaptive=[frontier(deg,hist)for deg in DEGREES]
            assert all(row['lb']<=hist[0] for row in adaptive)
            benchmark=ceil(F(sum(n*geode((2,5,8,12),r)for r,n in enumerate(hist)),geode((2,5,8,12),0)))
            geodes.append(dict(X=x,d=d,mean=str(F(sum(r*n for r,n in enumerate(hist)),total)),pairs=total,D=hist[0],
                     L1=sum((1-r)*n for r,n in enumerate(hist)),triangular=bounds,adaptive=adaptive,
                     preflight_fixed_adaptive_25812=benchmark))
    v=cells[2000000];assert [v['gaps'][d] for d in (2,4,6,12,30)]==[14870,14741,24531,15141,4019]
    z=next(r for r in geodes if r['X']==2000000 and r['d']==30)
    assert (z['L1'],z['triangular'][3],z['triangular'][5],z['triangular'][6],z['triangular'][7])==(-33861,1368,3846,4039,4018)
    assert next(r for r in geodes if r['X']==2000000 and r['d']==60)['preflight_fixed_adaptive_25812']==103
    wheels=[]
    for w in (2,6,30,210,2310,30030):
        allowed=[int(gcd(k,w)==1) for k in range(2*w+1)];phi=sum(allowed[:w])
        prefix=[0]
        for yes in allowed:prefix.append(prefix[-1]+yes)
        counts=[prefix[a+w]-prefix[a+1]for a in range(w)if allowed[a]]
        assert set(counts)=={phi-1}
        wheels.append(dict(W=w,phi=phi,tested=len(counts),interior=phi-1))
    dump(ROOT/'receipts/w3_census.json',dict(evidence_class='RETROSPECTIVE_CONTROL',rows=cells,wheels=wheels))
    dump(ROOT/'receipts/w3_geodes.json',dict(evidence_class='CERTIFIED_FINITE',classification='bounds on opened finite histograms',rows=geodes))
    dump(ROOT/'receipts/w3_series.json',dict(evidence_class='RETROSPECTIVE_CONTROL',comparison_models='Conditional ratios and finite rational coefficients; F5 contains common infinite-product tail bounds',rows=singular))
if __name__=='__main__':main()
