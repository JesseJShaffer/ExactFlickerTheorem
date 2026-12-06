"""Reprice all emitted witness parameters with a native 128-bit downward sum."""
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import json,sys,subprocess
from tempfile import TemporaryDirectory
from mpmath.ctx_iv import MPIntervalContext
from bank import raw,Prefix,up,exact_mpf,F as HQ
HERE=Path(__file__).resolve().parent
Q=1<<52
iv=MPIntervalContext();iv.dps=56
def exact(x):return iv.mpf(x.numerator)/x.denominator
def out(x):
    a,b=[exact_mpf(v)*Q for v in x._mpi_]
    return a.numerator//a.denominator,-(-b.numerator//b.denominator)
def run(output):
    b=raw()
    op=json.loads((HERE/'operators.json').read_bytes())
    comp=json.loads((HERE.parent/'compare_v15/comparison.json').read_bytes())
    strip=json.loads((HERE.parent/'strip_2d/rays.json').read_bytes())
    sigma={key:{F(2),F(17,16),F(5,4)} for key in b['records']}
    def gather(v,s):
        if isinstance(v,dict):
            for k,a in v.items():
                if k=='sigma':s.add(F(a))
                else:gather(a,s)
        elif isinstance(v,list):
            for j in v:gather(j,s)
    for z in op['rows']+comp['rows']:
        from math import isqrt
        x=z.get('X',isqrt(z['D']**z.get('theta2',4)))
        key=f"{z['D']},0,{x}"
        assert key in sigma
        gather(z,sigma[key])
    for key,rows in strip['sets'].items():
        *ds,t=map(int,key.split('_'));d=ds[0];f=ds[1] if len(ds)>1 else 0
        x=isqrt(max(d,f)**t);key=f'{d},{f},{x}'
        for _,a,_,_ in rows:sigma[key].add(F(1,2)+F(a))
    lines=[str(len(sigma))];queries=[]
    for key in sorted(sigma):
        r=b['records'][key];ss=sorted(sigma[key]);p=Prefix(r)
        lines.append(f"{len(r['moments'])} {len(ss)}")
        for j,n,*m in r['moments']:lines.append(' '.join(map(str,[j,n,b['edges'][j],*m])))
        for s in ss:
            q=exact((s-1)/16);v=iv.mpf(1);c=[]
            for k in range(8):
                c.append(out(v));v=v*q/(k+1)
            l,h=out(iv.exp(-q));rem=out(v*iv.exp(q))[1]
            lines.append(' '.join(map(str,[l,h,rem,*[a for a,_ in c],*[a for _,a in c]])))
            queries.append((key,s,p))
    with TemporaryDirectory() as t:
        exe=Path(t)/'native'
        subprocess.run(['c++','-std=c++17','-O3',str(HERE/'bank_receiver.cpp'),'-o',str(exe)],check=True)
        txt=subprocess.check_output([str(exe)],input='\n'.join(lines)+'\n',text=True)
    recv=txt.splitlines();assert len(recv)==len(queries)
    results=[]
    for (key,s,p),row in zip(queries,recv):
        a,b,c,d=map(int,row.split());(lo,hi),(lo2,hi2)=p.sum_ticks(s)
        # Independent 52-bit directed native intervals dominate the tighter 104-bit computation.
        assert a*HQ<=lo*Q<=hi*Q<=b*HQ and c*HQ<=lo2*Q<=hi2*Q<=d*HQ,(key,s)
        results.append([key,str(s),a,b,c,d])
    checks=margin_checks(results,op,comp,strip)
    obj={'independent_strict_checks':checks,'evidence_class':'CERTIFIED_FINITE','scale':Q,'columns':['bank','sigma','S1_lower','S1_upper','S2_lower','S2_upper'],'witnesses':results}
    output.write_text(json.dumps(obj,sort_keys=True,separators=(',',':'))+'\n')
def margin_checks(results,op,comparison,strip):
    """Use the full wider C++ radius as an explicit loss on each inequality."""
    sys.path.insert(0,str(HERE.parent/'strip_2d'))
    from geometry import TGRID,QSCALE,bands,section,union,beta_frontier
    reg=json.loads((HERE.parent/'strip_2d/regions.json').read_bytes())
    radii={(k,F(s)):(F(b-a,Q),F(d-c,Q))for k,s,a,b,c,d in results}
    def allowance(key,s,mix,normalized):
        dx,dy=radii[(key,s)];a=s-F(1,2)
        if mix=='K1':return dx
        if mix=='K2':return dx+a*dy
        lam=F(mix)
        v=dx+lam*(dx+a*dy)
        return v/(1+lam) if normalized else v
    def nodes(v):
        if isinstance(v,dict):
            if 'sigma' in v:yield v
            else:
                for a in v.values():yield from nodes(a)
    tests={}
    for label,table,field in [('E1',op,'margin_1e12'),('E4',comparison,'gap_times_1e12')]:
        passed=0
        least=None
        for z in table['rows']:
            key=f"{z['D']},0,{z['X']}"
            for node in nodes(z):
                if field not in node or node[field][0]<=0:continue
                gap=F(node[field][0],10**12)
                remaining=gap-allowance(key,F(node['sigma']),node['mix'],True)
                assert remaining>0,(label,key,node)
                least=remaining if least is None else min(remaining,least)
                passed+=1
        tests[label+'_positive_margin_checks']=passed
        tests[label+'_least_remaining_margin_lower_ticks_1e12']=(least*10**12).__floor__()
    updated={}
    for tag,rr in strip['sets'].items():
        from math import isqrt
        *ds,th=map(int,tag.split('_'));d=ds[0];f=ds[1] if len(ds)>1 else 0
        k=f'{d},{f},{isqrt(max(d,f)**th)}'
        rays=[]
        for fam,ra,rl,rq in rr:
            a=F(ra);lam=None if rl is None else F(rl)
            delta=allowance(k,a+F(1,2),fam if fam in ('K1','K2')else rl,False)
            q=F(rq,QSCALE)+F((delta*QSCALE).__ceil__(),QSCALE)
            rays.append((fam,a,lam,q))
        updated[tag]=rays
    strict=quart=total1=total2=0
    max_slip=0
    for row in reg['quadratic']:
        rays=updated[row['ray_key']]
        for sec in row['sections']:
            x=F(sec['beta'])-F(1,2);m=sec['positive_height_multiplicity']
            resolved=[bands(section(a,lam,r,x,m))[0]for fam,a,lam,r in rays]
            for fam,vals in sec['regions'].items():
                ids=[j for j,r in enumerate(rays) if fam=='K3' or r[0]==fam]
                ins=union(v for j in ids for v in resolved[j])
                for l,u in vals['all_components_inner_ticks']:
                    total1+=1
                    if any(ll<=l and u<=uu for ll,uu in ins):strict+=1
                    elif ins:max_slip=max(max_slip,min(max(ll-l,u-uu,0) for ll,uu in ins))
                    else:raise ArithmeticError("a certified ordinate component disappeared")
    for row in reg['biquadratic']:
        rays=updated[row['ray_key']]
        for sec in row['sections']:
            b=None if sec['beta1']=='diagonal' else F(sec['beta1'])
            for fam in ('K1','K2'):
                if sec[fam] is None:continue
                f=beta_frontier([(a,lam,r)for name,a,lam,r in rays if name==fam],b)
                assert f is not None
                old=sec[fam]['beta2_upper_ticks'];total2+=1
                if f[0]<=old:quart+=1
                else:max_slip=max(max_slip,f[0]-old)
    assert max_slip<=1
    tests.update(E3_identical_ordinate_components=[strict,total1],E3_identical_quartic_endpoints=[quart,total2],E3_maximum_inward_shift_ticks_2pow22=max_slip)
    return tests
if __name__=='__main__':run(Path(sys.argv[1])if len(sys.argv)>1 else HERE/'bank_native.json')
