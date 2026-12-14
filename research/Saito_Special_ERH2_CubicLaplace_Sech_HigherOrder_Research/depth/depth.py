"""Minimum sufficient tested depth for Siegel targets on every actual prefix."""
from fractions import Fraction as F
from functools import cache
from pathlib import Path
from math import isqrt
import csv,json,sys
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
sys.path.insert(0,str(ROOT/'operators'))
from evaluate import N,H,box,end,budget
from mpmath import iv
DS=(163,427,643,1007,1307,1451,1723,10007,20011,30011,50023,100003,100151)
CS=(F(1,8),F(1,4),F(1,2),F(1),F(2))
FAMS=('K1','SECH1','K3')
SCALE=10**8
def fmt(q):return str(q)
def nodes(d,f):
    if f=='K3':return list(map(F,('1','1.025','1.05','1.1','1.2','1.3','1.5','1.75','2','2.5','3','4')))
    # The effective eta is (a-1/2) log D. All parameters are certified rationals.
    common=list(map(F,('.51','.52','.54','.56','.58','.6','.625','.65','.675','.7','.725','.75','.8','.85','.9','1','1.1','1.25','1.5','2')))
    for eta in map(F,('1/8','1/4','1/2','3/4','1','3/2','2','3')):
        v=N(F(1,2))+N(eta)/iv.log(d)
        common.append(F(box(v,10**6)[1],10**6))
    return sorted(set(common))
def maxdepth(d,f,rays):
    logd=iv.log(d);limit=box(logd/2,SCALE)[0]
    best=(-1,0)
    for a,bl,bh in rays:
        def valid(tick):
            x=N(F(1,2))-N(F(tick,SCALE))/logd
            return bool((2*H(f,a,x)-N(F(bh,10**11))).a>0)
        if not valid(0):continue
        l,h=0,limit
        if valid(h):l=h
        else:
            while h-l>1:
                mid=(l+h)//2
                if valid(mid):l=mid
                else:h=mid
        if l>best[0]:best=(l,a)
    return best
def main():
    rows=[];table=[];comparisons=[]
    for d in DS:
        logd=iv.log(d)
        for f in FAMS:
            best={v:None for v in CS}
            for theta2 in range(1,5):
                X=isqrt(d**theta2)
                rays=[]
                for a in nodes(d,f):
                    lo,hi=box(budget(d,X,f,a),10**11)
                    rays.append((a,lo,hi+10000))
                for c in CS:
                    x=N(F(1,2))-N(c)/logd
                    assert x.a>0
                    ls=[]
                    for a,rl,ru in rays:
                        target=2*H(f,a,x)
                        ml=box(target-N(F(ru,10**11)),10**9)[0]
                        mh=box(target-N(F(rl,10**11)),10**9)[1]
                        ls.append((ml,mh,a))
                    ml,mh,a=max(ls)
                    rows.append(dict(D=d,X=X,theta2=theta2,family=f,c0=str(c),parameter=str(a),eta_1e9=box((N(a)-N(F(1,2)))*logd),margin_1e9=[ml,mh],best_grid_upper_1e9=max(h for l,h,p in ls)))
                    if ml>0 and best[c] is None:best[c]=theta2
                    if best[c] is not None:assert ml>0
                if theta2==4:
                    tick,a=maxdepth(d,f,rays)
                    center=any(2*H(f,b,0)>N(F(bh,10**11)) for b,_,bh in rays)
                    comparisons.append(dict(D=d,family=f,parameter=str(a),cmax_certified_lower_tick=tick,scale=SCALE,at_open_interval_limit=bool(center)))
            table.append(dict(D=d,family=f,minimum_sufficient_theta2={str(c):best[c]for c in CS}))
    (HERE/'depth.json').write_text(json.dumps(dict(evidence_class='CERTIFIED_FINITE',rows=rows,minima=table,cmax=comparisons),sort_keys=True,separators=(',',':'))+'\n')
    with (HERE/'minimum_prefix.csv').open('w') as fout:
        w=csv.writer(fout,lineterminator='\n');w.writerow(['D','family',*map(str,CS),'cmax_lower_times_1e8','X_at_cmax'])
        for t,c in zip(table,comparisons):
            w.writerow([t['D'],t['family'],*[str(F(t['minimum_sufficient_theta2'][str(q)],2))if t['minimum_sufficient_theta2'][str(q)] else '' for q in CS],c['cmax_certified_lower_tick'],t['D']**2])
if __name__=='__main__':main()
