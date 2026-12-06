"""Certify projective global optima in one and two divisor coordinates."""
from global_safe import *
sys.path.insert(0,str(ROOT/"selberg_w2/primal_extra"))
from tight import proposal,process,linear,assemble,coeff
from scipy.sparse import csc_matrix
from math import gcd as gcd2
END=WIT/'endpoint'
def prices_as_exact_lower(n,b,r):
    s=Support(n);p=ROOT/'selberg_w2/primal_extra';stem=f'{n}_{b}_buf1.dat'
    proof=zlib.decompress((p/'verified_vectors'/stem).read_bytes()).decode().splitlines()
    rows=json.loads((p/'basis_seeds'/stem).read_bytes())['d']
    y=[int(x,16) for x in proof[2].split()]
    ext=sum(s.row(d)*t for d,t in zip(rows,y))-s.Q*int(r['repaired_units_2_136'])
    den,_,_,M,H=standard(s,b)
    return F(M*(ln(s.l)[0]-ln(n*n+4*n)[1]),S*den**2)+F(ext,1<<136)
def recover(j,w):
    rr,cs,uu=w['R'],w['F'],w['U'];u=set(uu);A=[[j.raw[r][2].get(k,0)for k in cs]for r in rr]
    rhs=[j.raw[r][1]-sum(v*j.cap[z]for z,v in j.raw[r][2].items()if z in u)for r in rr]
    xx=lin(A,rhs);assert xx is not None
    x=[F(0)]*len(j.ds)
    for k in uu:x[k]=F(j.cap[k])
    for k,v in zip(cs,xx):x[k]=min(F(j.cap[k]),max(F(0),v))
    den=1
    for v in x:den=lcm(den,v.denominator)
    xi=[int(v*den)for v in x];eta=F(1)
    for _,r,co in j.raw:
        use=sum(c*xi[k]for k,c in co.items())
        if use:eta=min(eta,F(r*den,use))
    return [int(v*eta.numerator)for v in xi],den*eta.denominator
def point(n,b,disc):
    j=Joint(n,b);k=len(j.es)
    assert k<=2
    if k==2:p=j.es[1];v=[1,-1];ef=b*p
    else:p=0;v=[1];ef=b
    sd=ROOT/'selberg_w2/primal_extra';j.add_square(v)
    if k==2:j.add_square([0,1])
    raw=END/f'{n}_{b}.dat'
    if disc:
        j.train(v,4);(ll,hh),target=j.solve(v)
        _,gy=j.solve([10**4,-9999] if k==2 else v);write_wit(raw,dict(primary=target,tie=gy))
    packet=read_wit(raw);tar=packet['primary'];tie=packet['tie']
    for c in tar['cuts']:j.add_square(c)
    assert j.cuts==[tuple(x)for x in tar['cuts']]
    ll,hh=j.price(v,tar);xi,xd=recover(j,tie)
    g0=F(sum(x*lo for d,x,(lo,hi) in zip(j.ds,xi,j.lens) if not p or d%p),xd*S)
    g1=F(sum(x*lo for d,x,(lo,hi) in zip(j.ds,xi,j.lens) if p and d%p==0),xd*S)
    if p:assert g1>0
    m=j.M
    if k==2:
        assert sum(x for d,x in zip(j.ds,xi)if d%p==0)<=xd*m[1][1]
        assert sum(x for d,x in zip(j.ds,xi)if d%p)!=0 and sum(x for d,x in zip(j.ds,xi)if d%p)<=xd*(m[0][0]-m[1][1])
    else:assert sum(xi)<=xd*m[0][0]
    # Stored actual raw parent laws may use rational masses outside the shell;
    # both raw laws are repriced under the same directed mathematical budget.
    h,_=heads(n)
    def split(den,x):
        B0=F(sum(c*(ln(n*n)[1]-ln(z)[0])for z,c in x.items()if gcd(z,b)==1 and (not p or z%p)),den*S)
        B1=F(sum(c*(ln(n*n)[1]-ln(z)[0])for z,c in x.items()if gcd(z,b)==1 and p and z%p==0),den*S)
        return B0,B1
    phys0,phys1=split(1,h)
    pl=F(bil(v,matrix(n,b,j.es)[0]),S)
    pcap=max(phys0/g0, phys1/g1 if g1 else F(0))
    if not p:pcap=phys0/ll
    def robust210():
        # For b=210 lambda_std=1. Solve the same raw BUF1 equalities with
        # this alternative objective and store the exact primal and directed prices.
        d=assemble(n,'buf1');low,hi,ids,lg,a=d;s=j.s;den,law,M,H,am,cost=coeff(s,ef,ids,lg,a,hi)
        assert den==1 and fit(isqrt(2*n//ef),ef)[1]=={1:1}
        q=2*n;rhs=np.array([s.row(r+1)if r+1 not in s.forbidden else 0 for r in range(q)]);slots=np.flatnonzero(np.diff(a.tocsr().indptr)>0)
        wp=END/f'budget_{n}_{ef}.dat'
        if disc:
            ylo=[c*(1<<136)//S for c,_ in cost];a0,c0=proposal(a,rhs,np.array([i/(1<<136)for i in ylo]),slots)
            ab=a[a0,:][:,c0];x=linear(ab,rhs[a0]);y=linear(ab.T,[ylo[c]for c in c0]);assert min(x)>=0
            write_wit(wp,dict(d=[r+1 for r in a0],h=[ids[c] for c in c0],x=[str(z)for z in x],y=[v.numerator//v.denominator for v in y]))
        wt=read_wit(wp);denx=1;xs=list(map(F,wt['x']))
        for f in xs:denx=lcm(denx,f.denominator)
        count={z:int(t*denx)for z,t in zip(wt['h'],xs) if t}
        marks=[0]*q;yy=[0]*q
        for r,y in zip(wt['d'],wt['y']):yy[r-1]=y
        residual=0
        for idx,z in enumerate(ids):
            ds=a.indices[a.indptr[idx]:a.indptr[idx+1]]
            mass=count.get(z,0)
            for r in ds:marks[r]+=mass
            residual=max(residual,sum(yy[r] for r in ds)-cost[idx][0]*(1<<136)//S)
        assert all(marks[r]==int(rhs[r])*denx for r in slots)
        yy[0]-=residual
        lo=F(M*(ln(n*n)[0]-ln(hi)[1]),S)+F(sum(int(z)*v for z,v in zip(rhs,yy)),1<<136)
        return denx,count,lo
    if ef in (1,2,6,30):
        xd0,x=standard_law(n,ef);rec=json.loads((sd/'bounds'/f'{n}_{ef}_buf1.json').read_bytes());sl=prices_as_exact_lower(n,ef,rec)
    else:xd0,x,sl=robust210()
    s0,s1=split(xd0,x)
    scap=max(s0/g0,s1/g1 if g1 else F(0))
    if not p:scap=s0/ll
    assert pl/hh<=pcap and sl/hh<=scap
    return dict(N=n,base=b,dimension=k,pattern_prime=p or None,physical_global_interval_tick66=[ticks(pl/hh),-ticks(-pcap)],safe_global_interval_tick66=[ticks(sl/hh),-ticks(-scap)],
                physical_group1_clear=(not p or phys1/g1<=phys0/g0),safe_group1_clear=(not p or s1/g1<=s0/g0))
def run(disc=False):
    seal();rows=[]
    for n,b in [(128,6),(128,30),(256,30),(512,30),(1024,30)]:rows.append(point(n,b,disc))
    dump(ROOT/'receipts/selberg_endpoint.json',dict(evidence_class='CERTIFIED_FINITE',physical_track='RETROSPECTIVE_CONTROL',rows=rows,global_bound='Two patterns make the quadratic ratio an intercept-slope ratio in u=(1+lambda_p)^2. A single feasible mixed law and a single feasible head law bound every u>=0.'))
if __name__=='__main__':run('--discover' in sys.argv)
