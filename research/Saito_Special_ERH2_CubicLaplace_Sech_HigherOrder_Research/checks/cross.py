"""End-to-end second receiver for positive finite witnesses across all three geometries."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from pathlib import Path
import json,subprocess,sys,tempfile
from mpmath import iv
ROOT=Path(__file__).resolve().parents[1];HERE=ROOT/'checks'
sys.path[:0]=[str(ROOT/'operators'),str(ROOT/'banks')]
from evaluate import N,box,H,end,arch
from prices import prime_bounds
U=10**22
def read(rel):return json.loads((ROOT/rel).read_text())
def field(key):
    d,x=key.split('@');v=tuple(map(int,d.split('_')))
    return (v if len(v)==2 else v[0]),int(x)
def main():
    tests=[];queries=set()
    def request(f,a,x,t):
        key=(f,F(a),F(x),F(t));queries.add(key);return key
    def add(tag,D,X,f,a,mu,contrib):
        # Each target is (multiplicity, horizontal offset, positive ordinate).
        parts=(('K2',1-mu),('K3',mu)) if f in ('K23','MIX23') else ((f,F(1)),)
        for g,b in parts:
            assert b>=0
            request(g,a,F(1,2),0)
            for m,x,t in contrib:request(g,a,x,t)
        d=D if isinstance(D,int)else D[0]*D[1]
        request('LOG',d,0,0);request('LOG2PI',1,0,0)
        tests.append((tag,D,X,a,parts,contrib))
    for row in read('operators/ladder.json')['rows']:
        for m,label in ((1,'central'),(2,'pair')):
            for f,v in row[label].items():
                if f!='cone' and v['margin'][0]>0:add('ladder',row['D'],row['X'],f,F(v['a']),F(v.get('mu',0)),[(m,0,0)])
            for f in ('K3','USINH'):
                if row[f+'_at_1'][m-1][0]>0:add('fixed',row['D'],row['X'],f,F(1),0,[(m,0,0)])
    geo=read('geometry/maps.json');grid=geo['beta_ordinate_scale']
    for r in geo['vertical']:
        D,X=field(r['key']);x=F(r['beta'])-F(1,2);m=4 if x else 2
        for ray,segments in zip(geo['rays'][r['key']],r['per_ray_inner']):
            f,a,mu,*_=ray
            for lo,hi in segments:
                for k in set((lo,hi)):add('height_endpoint',D,X,f,F(a),F(mu),[(m,x,F(k,grid))])
    for r in geo['repulsion']:
        D,X=field(r['key'])
        for k,i in r['families'].values():
            if i is None:continue
            f,a,mu,*_=geo['rays'][r['key']][i];x=F(k,grid)-F(1,2)
            x1=x if r['beta1']=='diagonal'else F(r['beta1'])-F(1,2)
            add('repulsion',D,X,f,F(a),F(mu),[(2,x,0),(2,x1,0)])
    def dtarget(tag,d,X,f,a,c):
        # At t=0 each transform is increasing in positive x; round x down.
        x=N(F(1,2))-N(c)/iv.log(d)
        low=max(0,F(box(x,10**20)[0],10**20))
        add(tag,d,X,f,F(a),0,[(2,low,0)])
    depth=read('depth/depth.json')
    for r in depth['rows']:
        if r['margin_1e9'][0]>0:dtarget('depth',r['D'],r['X'],r['family'],r['parameter'],F(r['c0']))
    for r in depth['cmax']:
        if r['cmax_certified_lower_tick']>=0:dtarget('cmax',r['D'],r['D']**2,r['family'],r['parameter'],F(r['cmax_certified_lower_tick'],r['scale']))
    queries=sorted(queries);data=''.join(' '.join(map(str,row))+'\n' for row in queries)
    with tempfile.TemporaryDirectory()as t:
        exe=Path(t)/'finite128'
        subprocess.run(['c++','-O2','-std=c++17',str(HERE/'finite128.cpp'),'-l:libmpfr.so.6','-lgmpxx','-lgmp','-o',str(exe)],check=True)
        lines=subprocess.check_output([str(exe)],input=data,text=True).splitlines()
    assert len(lines)==len(queries)
    vals={q:tuple(F(int(v),U) for v in s.split()) for q,s in zip(queries,lines)}
    for (f,a,x,t),(l,r,al,ar) in vals.items():
        assert l<=r and al<=ar
        if f.startswith('LOG'):continue
        assert max(l,end(H(f,a,x,t),0))<=min(r,end(H(f,a,x,t),1)),(f,a,x,t)
        assert max(al,end(arch(f,a),0))<=min(ar,end(arch(f,a),1)),(f,a,'arch',float(al),float(ar),arch(f,a))
    @cache
    def repriced(D,X,f,a):
        k=(f,a,F(1,2),F(0));ll,hh,al,ah=vals[k]
        d,v=(D,0) if isinstance(D,int) else D
        degree=2 if v else 1
        c=vals['LOG',d*v if v else d,0,0];j=vals['LOG2PI',1,0,0]
        conhi=c[1]/(1 if v else 2)-degree*j[0]
        conlo=c[0]/(1 if v else 2)-degree*j[1]
        _,_,pl,pu=prime_bounds(d,v,X,f,a)
        lo=2*ll+conlo+degree*al-pu;hi=2*hh+conhi+degree*ah-pl
        return lo,hi
    limits={};counts=Counter()
    for tag,D,X,a,parts,terms in tests:
        margin=F(0)
        for f,b in parts:
            lb,ub=repriced(D,X,f,a)
            price_lo=sum(m*vals[f,a,x,t][0] for m,x,t in terms)
            price_hi=sum(m*vals[f,a,x,t][1] for m,x,t in terms)
            # Charge the entire independently enclosed margin width once again.
            margin+=b*(price_lo-ub-(price_hi-price_lo+ub-lb))
        assert margin>0,(tag,D,X,a,parts,terms,float(margin))
        limits[tag]=min(margin,limits.get(tag,margin));counts[tag]+=1
    result=dict(evidence_class='CERTIFIED_FINITE',MPFR_precision_bits=128,enclosed_transform_and_log_queries=len(queries),
                positive_tests=dict(counts),smallest_margin_after_second_full_width_debit_1e15={k:int(v*10**15)for k,v in limits.items()})
    (HERE/'cross.json').write_text(json.dumps(result,sort_keys=True,indent=2)+'\n')
if __name__=='__main__':main()
