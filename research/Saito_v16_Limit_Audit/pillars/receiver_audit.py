"""Check all 26 positive-target endpoint laws and the earlier restricted high-scale primal."""
import argparse,json,math,subprocess,tempfile
from pathlib import Path
from fractions import Fraction as F
from concurrent.futures import ProcessPoolExecutor
from pillar_gears_audit import S,T,shell,sieve,factor,divisors,logint,groups,ceil,fmt
from primary_finite_audit import vector,transpose,price

def spectrum(n,w):
    q=2*n
    return [d for d in range(1,q+1)if math.gcd(d,w)==1 and (d<=n or sieve(q)[d]!=d)]
def check(n,w,kind,doc,exe):
    ds=spectrum(n,w);s=len(ds);mom,Blo,Bhi=shell(n,w);L=n*n
    rm={v:i for i,v in enumerate(ds)}
    if kind=='Heron3':
        bins=sorted(groups(n,w,kind),key=min)
    else:bins=[(d,)for d in range(2,n+1)if math.gcd(d,w)==1]
    H=[sum((F(2*n,d)for d in g),F())for g in bins]
    scaled=list(H);alle={d:j for j,g in enumerate(bins)for d in g}
    labels=[(t,int(d))for t,d in doc['basis']]
    rhs=[mom[d]for d in ds];eps=F(1,1<<94);logL=F(logint(L)[0],S)
    endpoint='hi' if kind.endswith('hi') else 'lo'
    R=(1 if w==2 else F(2,3))+F(1,n)
    if kind=='Heron3':rhs.append(Bhi+4*eps)
    else:
        rhs[0]-=1
        rhs.append((Bhi+R+eps if endpoint=='hi' else Blo-eps)-logL)
        for j,g in enumerate(bins):scaled[j]*=2 if 'wide'in kind or sieve(n)[g[0]]==g[0] else F(21,20)
    rhs.extend([0]*len(H));cols=[]
    for t,d in labels:
        if t=='r':col={d:1}
        elif t=='C':assert d==0;col={s+1+j:-h for j,h in enumerate(scaled)}
        elif t=='t':assert kind!='Heron3' and d==0;col={0:1,s:logL}
        else:
            assert t in ('s','x')and 2<=d<=L+2*n and math.gcd(d,w)==1
            ff=factor(d,n);assert all(p<=n and p**e<=2*n for p,e in ff)
            col={rm[v]:1 for v in divisors(ff,2*n)}
            if t=='x':
                assert d<=n
                ct=F(price(d,n)[0],S);col[s]=col[s+1+alle[d]]=ct
        cols.append(col)
    assert len(cols)==len(rhs)
    x=vector(transpose(cols),rhs,exe)
    assert all(a>=0 and not(a and t=='r'and d<=s)for a,(t,d)in zip(x,labels))
    masses={d:a for (t,d),a in zip(labels,x)if t=='x'}
    funded_lo=sum(a*F(price(d,n)[0],S)for d,a in masses.items())
    funded_hi=sum(a*F(price(d,n)[1],S)for d,a in masses.items())
    if kind=='Heron3':
        assert funded_lo>Bhi
        maxcap=max(sum((masses.get(d,F())*F(price(d,n)[1],S)for d in g),F())/h for g,h in zip(bins,H))
        return dict(N=n,W=w,kind=kind,cap_tick_upper=ceil(T*maxcap))
    P=1+sum(a for a,(t,_)in zip(x,labels)if t=='t')
    assert P>=1
    if endpoint=='hi':assert P*logL+funded_lo>Bhi+R
    else:assert P*F(logint(L)[1],S)+funded_hi<Blo
    actual={d:a*F(price(d,n)[1],S)for d,a in masses.items()}
    maxpw=max((a*d/(2*n)for d,a in actual.items()),default=F(0))
    pools=groups(n,w,'Global')
    loads=[sum(actual.get(d,F())for d in g)/sum(F(2*n,d)for d in g)for g in pools];assert len(loads)==3
    return dict(N=n,W=w,kind=kind,target_mass_gt=math.floor(P),pointwise_bound=fmt(maxpw),
                pointwise_below_two=maxpw<2,nonprime_global_below_21_over_20=max(loads[1:])<F(21,20),
                pven_global_below_two=loads[0]<2)
def part(arg):
    n,w,path,exe=arg;out=[]
    for p in sorted(path.glob(f'{n}_{w}_Full*.json')):
        kind=p.stem.split('_')[2];out.append(check(n,w,kind,json.loads(p.read_bytes()),exe))
    return out
def main():
    ap=argparse.ArgumentParser();ap.add_argument('package',type=Path);ap.add_argument('output',type=Path);args=ap.parse_args()
    r=args.package.resolve();base=r/'pillar_lp/witnesses';rs=[]
    with tempfile.TemporaryDirectory()as tmp:
        exe=Path(tmp)/'suggest';subprocess.run(['c++','-O3','-std=c++17',str(r/'pillar_lp/eliminate.cpp'),'-lgmpxx','-lgmp','-o',str(exe)],check=True)
        p=base/'4096_6_Heron3_unit.json';special=check(4096,6,'Heron3',json.loads(p.read_bytes()),exe)
        assert special['cap_tick_upper']==145607626447669571052
        jobs=[(n,w,base,exe)for n in [128,144,216,256,512,1024]for w in [2,6]]
        with ProcessPoolExecutor(max_workers=2)as pool:
            for out in pool.map(part,jobs):
                rs.extend(out);assert out
                for side in ('lo','hi'):
                    this=[q for q in out if q['kind'].endswith(side)]
                    assert any(q['pointwise_below_two']for q in this)
                    assert any(q['nonprime_global_below_21_over_20'] and q['pven_global_below_two']for q in this)
    assert len(rs)==26
    args.output.write_text(json.dumps(dict(positive_endpoint_laws=rs,extra_4096_W6_primal=special),indent=2,sort_keys=True)+'\n')
if __name__=='__main__':main()
