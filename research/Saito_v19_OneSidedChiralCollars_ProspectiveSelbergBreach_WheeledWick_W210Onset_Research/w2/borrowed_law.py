"""A certified donor law supplies a nonnegative residual separately for every rail pattern."""
from residual_atoms import *
from law_mix import head_proof_verified
def pattern_groups(j,data,source):
    den,x,_=head_proof_verified(data,source);ids,rails=data[3:5];D={};supply=defaultdict(int);represent={};keyof={}
    def bits(h):
        if h not in D:D[h]=sum(1<<i for i,e in enumerate(j.es)if h%e==0)
        return D[h]
    for i,z in x:
        h=ids[i]
        if gcd(h,j.b)!=1:continue
        key=(rails[i]%j.top,bits(h));supply[key]+=z;represent[key]=h
    for i,(d,r)in enumerate(j.dr):keyof[i]=(r,bits(d))
    # A donor mod 8 law supplies the same rail projections only when all
    # requested moduli divide 8. This path is deliberately confined to b=1,2.
    if 8%j.top:raise ValueError('incompatible phase lift')
    return den,supply,represent,keyof
def build(n,b,data,j,source):
    den,supply,rep,keys=pattern_groups(j,data,source);R=HERE/'seeds'
    # At each multiplier, fractional mass is clipped against every remaining cap,
    # conditional row and shared square. Gram constraints follow by construction.
    scale=1<<42;rem={k:(v*scale)//den for k,v in supply.items()}
    cap=[r*scale for r,_,co in j.raw];inc=[[]for i in j.dr]
    for i,(r,_,co)in enumerate(j.raw):
        if j.tags[i][0]=='gram':continue
        for u,w in co.items():inc[u].append((i,w))
    lo,hi=j.costs(j.stdv);order=sorted(range(len(j.dr)),key=lambda i:-lo[i]);xs={}
    for i in order:
        k=keys[i];val=min(j.cap[i]*scale,rem.get(k,0))
        if not val:continue
        for row,c in inc[i]:val=min(val,cap[row]//c)
        if val:
            xs[i]=val;rem[k]-=val
            for row,c in inc[i]:cap[row]-=val*c
    def store(x,xd,out):
        sums=defaultdict(int)
        for i,z in x.items():sums[keys[i]]+=z
        dd=lcm(xd,den);mix=[[i,format(z*(dd//xd),'x')]for i,z in x.items()]
        residual=[]
        for k,z in supply.items():
            p=z*(dd//den)-sums[k]*(dd//xd)
            if p<0:raise ArithmeticError('overspent pattern')
            if p:residual.append([rep[k],k[0],format(p,'x')])
        tmp=out.with_suffix('.trial');pack(tmp,[format(dd,'x'),mix,residual]);l,xs,num=verify(j,j.stdv,tmp);tmp.replace(out);return l
    loc=R/f'Q{n}_{b}.bin';a=store(xs,scale,loc);print('greedy',n,b,ticks(a),len(rep),flush=True)
    # Reoptimize the subset under exactly the same scalar resource bank.
    bygroup=defaultdict(dict)
    for i,k in keys.items():bygroup[k][i]=den
    for k,co in bygroup.items():j.raw.append((supply.get(k,0),den,co));j.tags.append(('population',k))
    rr,cc,uu,num=j.propose(j.stdv);pro={i:max(0,min(j.cap[i]*scale,int(z*scale)))for i,z in enumerate(num)if z>0}
    fac=F(1)
    for rhs,_,co in j.raw:
        used=sum(w*pro.get(i,0)for i,w in co.items())
        if used:fac=min(fac,F(rhs*scale,used))
    pro={i:(z*fac.numerator)//fac.denominator for i,z in pro.items()}
    # Individual fractional floors can remove tiny excess on a zero supply.
    pro={i:z for i,z in pro.items()if z>0 and keys[i]in supply}
    if sum(lo[i]*z for i,z in pro.items())>sum(lo[i]*z for i,z in xs.items()):
        a=store(pro,scale,loc)
    return ticks(a)
if __name__=='__main__':
    import sys,time
    for s in sys.argv[1:]:
        n,b=map(int,s.split('/'));t=time.monotonic();j=Mixed(n,b);D=design(n,'p2',(4,8));p=HERE/'seeds'/f'{n}_{b}_p2_4-8.bin'
        print('final',n,b,build(n,b,D,j,p),time.monotonic()-t,flush=True)
