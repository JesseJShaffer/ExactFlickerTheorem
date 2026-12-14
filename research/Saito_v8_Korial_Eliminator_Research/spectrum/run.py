"""Complete finite spectral shaping experiment. Only integer/directed choices."""
from pathlib import Path
from fractions import Fraction as F
from math import factorial,comb,isqrt
from functools import lru_cache
import argparse,json
from intervals import S,DS,Z,iv,ln,exp,add,sub,scale,times,inv,dot,constants,quadrature,pd_int
HERE=Path(__file__).resolve().parent
H=F(1,3); LIMBS=36; DEG=11
SHAPES=tuple(range(6))+('bell',)
def bank(top):
    flags=bytearray([1])*(top+1)
    flags[0:2]=bytes(2)
    prime_bank_max=len(flags)-1
    assert isqrt(top)<=prime_bank_max
    for p in range(2,isqrt(top)+1):
        if flags[p]:
            j=p*p
            while j<=top: flags[j]=0;j+=p
    return [p for p,v in enumerate(flags) if v]
def char_table(D,ps):
    table=[1]*D
    factors=[p for p in ps if p<=D and D%p==0]
    d=1
    for p in factors:
        d*=p
        local=[-1]*p;local[0]=0;s=1;step=3
        for _ in range(p//2):
            local[s]=1;s=(s+step)%p;step+=2
        table=[v*local[j%p] for j,v in enumerate(table)]
    assert d==D
    return table
def root_interval(n):
    t=isqrt(S*S*n)
    return t,t+(t*t!=S*S*n)
def arch_moments():
    nodes,err=quadrature()
    result=[]
    for j in range(LIMBS):
        moments=[Z]*(DEG+1)
        for v,w in nodes:
            if j==v==0:f=iv(1)
            else:
                e=exp(iv(-H*(j+v)/2));e2=times(e,e)
                f=times(scale(times(e,e2),2*H),inv(sub(iv(1),times(e2,e2))))
                if j==0:f=scale(f,v)
            f=scale(f,w)
            for i in range(DEG+1):moments[i]=add(moments[i],f);f=scale(f,v)
        result.append([(l-err,u+err) for l,u in moments])
    e=exp(iv(-LIMBS*H/2));r=times(e,e);term=times(r,e);r=times(r,r);tail=Z
    for i in range(32):tail=add(tail,scale(term,F(4,4*i+3)));term=times(term,r)
    return result,(tail[0],tail[1]+times(scale(term,F(4,131)),inv(sub(iv(1),r)))[1])
def prime_moments():
    ceiling=exp(iv(LIMBS*H));top=ceiling[0]//S;assert top==ceiling[1]//S
    ps=bank(top); tables=[char_table(d,ps) for d in DS]
    atoms=[(p,[tab[p%d] for tab,d in zip(tables,DS)]) for p in ps]
    # Validate the discrete support and unit prices independently of analytic weights.
    moments=[[[Z]*(DEG+1) for _ in range(LIMBS)] for _ in range(len(DS)+2)]
    unit=[[0]*LIMBS for _ in moments];binary=[[0]*LIMBS for _ in moments]
    logtwo=ln(iv(2));log_by_p={}
    for p,signs in atoms:
        price=ln(iv(p));log_by_p[p]=price
        binary_floor=(p**1024).bit_length()-1
        assert scale(price,1024)[1]>=scale(logtwo,binary_floor)[0]
        assert scale(price,1024)[0]<=scale(logtwo,binary_floor+1)[1]
        n=p;e=1
        while n<=top:
            x=scale(price,F(e,1)/H);j=x[0]//S;assert j==x[1]//S and j<LIMBS
            local=sub(x,iv(j));v=times(price,inv(root_interval(n)))
            powers=[]
            for _ in range(DEG+1):powers.append(v);v=times(v,local)
            for t,c in enumerate([s**e for s in signs]+[(-1)**e,1]):
                if c:
                    m=moments[t][j]
                    for i,w in enumerate(powers):m[i]=add(m[i],w) if c>0 else sub(m[i],w)
                    unit[t][j]+=c;binary[t][j]+=c*binary_floor
            e+=1;n*=p
    return moments,dict(max_target=top,prime_bank_max=top,source_prime_count=len(ps),
                signed_units_by_limb=unit,signed_binary_price_lower_atom_by_limb=binary,
                binary_atom_scale=1024,full_carrier=True,prefix_cap_used=False),atoms,log_by_p
def polynomial_bell():
    # phi(x)=16 t²(1-t)² with t=x+1/2 in [0,1]. At separation s>=0,
    # substitute t=(1-s)v in integral phi(t)phi(t+s)dt.
    # Integrate at ten rational nodes exactly; interpolate the degree-nine polynomial.
    def eval_at(s):
        w=1-s
        # phi(t)phi(t+s) as polynomial in t integrated over [0,w]
        def mul(a,b):
            c=[F(0)]*(len(a)+len(b)-1)
            for i,x in enumerate(a):
                for j,y in enumerate(b):c[i+j]+=x*y
            return c
        factors=[[0,0,1],[1,-2,1],[s*s,2*s,1],[w*w,-2*w,1]]
        poly=[F(256)]
        for f in factors:poly=mul(poly,f)
        return sum(v*w**(j+1)/(j+1) for j,v in enumerate(poly))
    # All coefficients remain rational since every interpolation node is a Fraction.
    xs=[F(i,9) for i in range(10)];poly=[F(0)]*10
    for i,x in enumerate(xs):
        a=[F(eval_at(x))];den=1
        for j,y in enumerate(xs):
            if i==j:continue
            a=[-y*a[0]]+[a[k-1]-y*a[k] for k in range(1,len(a))]+[a[-1]]
            den*=x-y
        for j,v in enumerate(a):poly[j]+=v/den
    assert sum(poly)==0 and poly[0]==F(128,315)
    return poly
BELL=polynomial_bell()
@lru_cache(None)
def limb(key,s):
    if key=='bell':
        if s not in (-1,0):return (F(0),)*(DEG+1)
        v=BELL if s==0 else [(-1)**i*sum(comb(j,i)*BELL[j] for j in range(i,len(BELL))) for i in range(len(BELL))]
        return tuple(H*x for x in v)+(F(0),)*2
    power=2*key+1;half=key+1
    if s< -half or s>=half:return (F(0),)*(DEG+1)
    coeff=[H*F(comb(power,i)*sum((-1)**j*comb(power+1,j)*(s+half-j)**(power-i)
                                 for j in range(s+half+1)),factorial(power)) for i in range(power+1)]
    return tuple(coeff)+(F(0),)*(DEG-power)
def column(key,k,arch,tail,mom):
    g=[[(u+v)/2 for u,v in zip(limb(key,j-k),limb(key,j+k))] for j in range(LIMBS)]
    base=g[0][0];a=scale(tail,base);rates=[Z]*len(mom)
    for j,co in enumerate(g):
        d=[-v for v in co];d[0]+=base
        if j==0:
            assert d[0]==0;d=d[1:]+[0]
        for v,m in zip(d,arch[j]):
            if v:a=add(a,scale(m,v))
        for i,b in enumerate(co):
            if b:
                for t,mm in enumerate(mom):rates[t]=add(rates[t],scale(mm[j][i],-2*b))
    return a,iv(base),rates
def sector(lags,M,sgn):
    start=int(sgn<0)
    return [[lags[0] if i==j==0 else scale(lags[i+j],2) if min(i,j)==0 else
             scale(add(lags[abs(i-j)],scale(lags[i+j],sgn)),2)
             for j in range(start,M+1)] for i in range(start,M+1)]
def sandwich(mat):
    mid=[[(a+b)//2 for a,b in row] for row in mat]
    err=[sum(max(v-a,b-v) for v,(a,b) in zip(row,rr)) for row,rr in zip(mid,mat)]
    return [[[v+(f*err[i] if i==j else 0) for j,v in enumerate(row)] for i,row in enumerate(mid)] for f in (-1,1)]
def pd(mat):
    a,b=sandwich(mat)
    if pd_int(a):return True
    if not pd_int(b):return False
    return None
def laplace(key):
    x=H/2
    if key=='bell':
        # E[e^(x y)] dy integral against phi; even coefficients and positive tail.
        m=F(0)
        for i in range(14):
            moment=sum(F(v,2**(2*i+j)*(2*i+j+1)) for j,v in [(0,1),(2,-8),(4,16)])
            m+=moment*x**(2*i)/factorial(2*i)
        a=iv(H*m);return a[0],a[1]+1
    unit=scale(sub(exp(iv(x/2)),exp(iv(-x/2))),1/x)
    val=iv(H)
    for _ in range(key+1):val=times(val,unit)
    return val
def edge(lags,M,key):
    a=sector(lags,M,1);amp=laplace(key)
    C=[amp]+[times(amp,add(exp(iv(j*H/2)),exp(iv(-j*H/2)))) for j in range(1,M+1)]
    big=[r+[c] for r,c in zip(a,C)]+[C+[Z]]
    lo,hi=sandwich(big);factor=1<<24
    def score(mat):
        A=[r[:-1] for r in mat[:-1]]
        if not pd_int(A):return None
        # Fraction-free Schur elimination, with final negative bottom quotient.
        n=len(mat);a=[r[:] for r in mat];old=1
        for k in range(n-1):
            p=a[k][k];assert p>0
            for i in range(k+1,n):
                for j in range(i,n):
                    x=p*a[i][j]-a[k][i]*a[k][j]
                    a[i][j]=a[j][i]=x//old
            old=p
        return F(-2*a[-1][-1],old*S)
    l=score(hi);u=score(lo)
    if l is None or u is None:return None
    assert l<=u
    return [l.numerator*factor//l.denominator,-(-u.numerator*factor//u.denominator)]
def main():
    arch,tail=arch_moments();mom,prices,atoms,logs=prime_moments()
    const=constants()[0];logd=[add(ln(iv(d)),const) for d in DS]
    rows=[]
    for key in SHAPES:
        cols=[column(key,k,arch,tail,mom) for k in range(31)]
        for M in (7,11,15):
            l=2 if key=='bell' else key
            endpoint=16 if key=='bell' else F(1,factorial(l))
            lead=2**(2*l+3)*(F(endpoint)*factorial(l))**2
            # Evaluate independent gamma from the autocorrelation's last limb.
            support=1 if key=='bell' else key+1
            v=limb(key,support-1);m=2*l+1
            tail_coeff=[(-1)**j*sum(comb(i,j)*v[i]/H for i in range(j,len(v))) for j in range(len(v))]
            assert all(t==0 for t in tail_coeff[:m])
            gamma=tail_coeff[m]
            assert gamma*factorial(m)*2**(m+2)==lead
            half=F(1,2) if key=='bell' else F(key+1,2)
            scale_row=dict(order=key,span=M,h=str(H),log_support=str((2*M+2*half)*H),real_pair_leading_constant=str(lead),outer_limb_density_leading_constant=str(gamma*factorial(m)*2**(m+2)),P_exponential_rate=str(M+half),P_h_power=2*l+1)
            for t,D in enumerate(DS):
                d=[add(a,times(x,logd[t])) for a,x,r in cols[:2*M+1]]
                w=[add(x,c[2][t]) for x,c in zip(d,cols)]
                envelope=[sub(x,c[2][t]) for x,c in zip(d,cols)]
                E=sector(w,M,1);O=sector(w,M,-1)
                row=dict(scale_row,D=D,PD_even=pd(E),PD_odd=pd(O),bare_D_minus_R_even=pd(sector(envelope,M,1)),
                         bare_D_minus_R_odd=pd(sector(envelope,M,-1)),outer_lag_R_ticks=cols[2*M][2][t],
                         all_inert_outer_lag_R_ticks=cols[2*M][2][-2],edge_score_ticks_over_2pow24=edge(w,M,key))
                cell=2*M+support-1
                def power_price(ch):
                    v=Z
                    for j in range(m+1):
                        v=add(v,scale(mom[ch][cell][j],(-1)**j*comb(m,j)*H**m))
                    return v
                signed=scale(power_price(t),-1);unsigned=power_price(-1)
                normalizer=scale(exp(iv((cell+1)*H/2)),2**(m+1)*factorial(m))
                row.update(signed_terminal_m_ticks=times(signed,inv(normalizer)),
                           signed_over_absolute_terminal_mass_ticks=times(signed,inv(unsigned)))
                assert row['PD_even'] is True and row['PD_odd'] is True and row['edge_score_ticks_over_2pow24'][0]>(1<<24), row
                rows.append(row)
    prior=json.loads((HERE/'v71_overlap.json').read_text())
    for r in rows:
        if (r['order'],r['span'])==(3,7):
            lo,hi=r['edge_score_ticks_over_2pow24'];a,b=prior[str(r['D'])]
            assert hi*S>=a*(1<<24) and b*(1<<24)>=lo*S
    import pole
    return dict(rows=rows,arithmetic_denominator=S,finite_bank=prices,pole_prefix=pole.run(atoms,logs))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');op=p.parse_args();f=HERE/'receipt.json'
    r=main()
    if op.write:f.write_text(json.dumps(r,separators=(',',':'))+'\n')
    else:assert json.loads(f.read_text())==json.loads(json.dumps(r))
    print('Spectral shape/peeled pole prefix complete:',len(r['rows']),'finite matrix charts.')
