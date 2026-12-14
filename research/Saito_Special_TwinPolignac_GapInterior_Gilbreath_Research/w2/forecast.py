"""Rebuild sealed W2 forecasts from four source ports and the public coordinates."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict
from decimal import Decimal,localcontext,ROUND_FLOOR,ROUND_CEILING
import subprocess,tempfile,json
from moments import all_moments
HERE=Path(__file__).resolve().parent;ROOT=HERE.parent
def put(path,obj):
    path.parent.mkdir(exist_ok=True,parents=True)
    path.write_text(json.dumps(obj,sort_keys=True,separators=(',',':'))+'\n')
def log_interval(q,z):
    with localcontext() as c:
        c.prec=80
        # Decimal.ln is correctly rounded at context precision.
        n=Decimal(q).ln();v=Decimal(z).ln()
        c.rounding=ROUND_FLOOR
        lo=int((n.next_minus()/v.next_plus()*(1<<66)).to_integral_value(rounding=ROUND_FLOOR))
        c.rounding=ROUND_CEILING
        hi=int((n.next_plus()/v.next_minus()*(1<<66)).to_integral_value(rounding=ROUND_CEILING))
        return [lo,hi]
def prime_after(z):
    n=z+1
    for p in range(2,n):
        if p*p>n:return n
        if n%p==0:break
    raise ValueError('cutoff must end just before a prime')
def max_order(n,p):
    k=0;t=1
    while t*p<=n:t*=p;k+=1
    return k
def run():
    with tempfile.TemporaryDirectory() as tmp:
        td=Path(tmp)
        for name in ('wick','independent','moment_port'):
            cmd=['g++','-std=c++17','-O3',str(HERE/(name+'.cpp')),'-o',str(td/name)]
            if name=='wick':cmd+=['-lgmpxx','-lgmp']
            subprocess.run(cmd,check=True)
        raw=subprocess.check_output([td/'wick']).splitlines()
        verified=subprocess.check_output([td/'independent']).splitlines()
        wick=defaultdict(list)
        for r,v in zip(raw,verified,strict=True):
            a=r.split();L,Q,d,p,z=map(int,a[:5]);v=list(map(int,v.split()))
            assert v[:4]==[L,Q,d,p]
            assert int(a[5])==v[4] and int(a[7])==v[7]
            u=F(a[6].decode());t=F(a[8].decode())
            assert v[5]<=u*2**40<=v[6] and v[8]<=t*2**40<=v[9]
            assert int(a[11])==0 and int(a[10])<=Q
            wick[L,Q,d].append([p,z,int(a[5]),str(u),int(a[7]),str(t),int(a[9]),int(a[10])])
        rows=[];profiles=[];by={}
        for (L,Q,d),s in wick.items():
            prices={};endpoint={}
            for k,key in enumerate(('signed_W0','centered_W0','signed_W1','centered_W1'),2):
                pos=next((j for j,w in enumerate(s)if F(w[k])<=0),len(s))
                assert 0<pos<len(s)
                prev,nextrow=s[pos-1:pos+1];p=prime_after(prev[1]); assert p==nextrow[0]
                prices[key]={'z':prev[1],'score':prev[k],'first_failing_prime':p,'first_failing_score':nextrow[k],'s_ticks66':log_interval(Q,prev[1]),'arm_max_Omega':[max_order(L+Q,p),max_order(L+Q+d,p)]}
                endpoint[key]=prev[1]
            rows.append(dict(L=L,Q=Q,d=d,prices=prices,divisor_queries=s[-1][-2],max_raw_period=s[-1][-1],target_label_queries=0))
            profiles.append({'L':L,'Q':Q,'d':d,'prefixes':[[w[0],w[1],w[2],w[3],w[4],w[5]]for w in s]})
            by[L,Q,d]=endpoint
        signed=[[40,46,52],[66,70,78],[88,96,108]];center=[[30,40,42],[46,52,60],[66,78,88]]
        for i,q in enumerate((4096,16384,65536)):
            for j,d in enumerate((2,6,30)):
                assert by[1000000,q,d]['signed_W0']==signed[i][j] and by[1000000,q,d]['centered_W0']==center[i][j]
        ratios=[{'L':L,'Q':Q,'signed_W0_210_to_2':str(F(by[L,Q,210]['signed_W0'],by[L,Q,2]['signed_W0'])),
                 'signed_W1_210_to_2':str(F(by[L,Q,210]['signed_W1'],by[L,Q,2]['signed_W1']))}
                 for L,Q in sorted({(L,Q)for L,Q,d in by})]
        put(ROOT/'forecasts/F3.json',dict(id='F3',evidence_class='PROSPECTIVE_SEALED',target_label_queries=0,
            domain='L<x<=L+Q; endpoints y=x+d; F37 raw both-arm residue union; includes p=2 as parity filter',
            tent='W1=min(x-L,L+Q-x); W0=1',rows=rows,orbits=ratios,
            prefix_columns=['p','end','signed_W0','centered_W0','signed_W1','centered_W1'],
            verified_prefix_count=len(raw),prefixes=profiles))
        f4=all_moments(td/'moment_port',wick);f4['id']='F4';put(ROOT/'forecasts/F4.json',f4)
if __name__=='__main__':run()
