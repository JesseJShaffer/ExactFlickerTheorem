"""Independent integer-enclosure replay. No survey code is imported or executed."""
from fractions import Fraction as Q
from math import comb, factorial as fac, isqrt
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parent
LAB = ROOT.parent
S = 1 << 456


def reject(text):
    raise ValueError(text)


def receipt(pattern, check):
    data = next(LAB.glob(pattern)).read_bytes()
    assert sha256(data).hexdigest() == check
    return json.loads(data, parse_float=reject, parse_constant=reject)


SEALED = "850befca6263bc618194cb8c5509be124f14c77db1df1ad26ec3509690117e6d"
ref = receipt('v3_56A_RH*/receipt_v3_56A.json', SEALED)
base = receipt('v3_46A_DirectRH*/receipt_v3_46A.json',ref['upstream_anchor_sha256']['receipt_v3_46A.json'])
track = ref['track_1_direct_rh_noncircular_em_seam']
jac = ref['track_2_grh_appell_stieltjes_and_fejer_ladder']
smooth = track['smoothstep_159_l2_and_bernoulli_exact_q']
counts = {}


def bump(key, n=1):
    counts[key] = counts.get(key,0) + n


def power(a, n):
    r = 1
    while n:
        if n & 1:
            r *= a
        n //= 2
        if n:
            a *= a
    return r


def ceildiv(a,b):
    return -((-a)//b)


class Ball:
    """Closed Euclidean disk (x + i*y, radius e) divided by S."""
    __slots__ = 'x','y','e'

    def __init__(self,x,y=0,e=0):
        self.x,self.y,self.e=x,y,e

    def __add__(self,z):
        z = ball(z)
        return Ball(self.x+z.x,self.y+z.y,self.e+z.e)

    __radd__ = __add__

    def __neg__(self):
        return Ball(-self.x,-self.y,self.e)

    def __sub__(self,z):
        return self + (-ball(z))

    def __rsub__(self,z):
        return -self + z

    def __mul__(self,z):
        if type(z) is int:
            return Ball(self.x*z,self.y*z,self.e*abs(z))
        z = ball(z)
        wide = self.e*(abs(z.x)+abs(z.y)+z.e)+z.e*(abs(self.x)+abs(self.y))
        return Ball((self.x*z.x-self.y*z.y)//S,(self.x*z.y+self.y*z.x)//S,2+ceildiv(wide,S))

    __rmul__ = __mul__

    def __truediv__(self,z):
        if type(z) is int and z>0:
            return Ball(self.x//z,self.y//z,2+ceildiv(self.e,z))
        z = ball(z)
        d = z.x*z.x+z.y*z.y
        r = isqrt(d)
        assert r > z.e
        return self*Ball(z.x*S*S//d, -z.y*S*S//d, 2+ceildiv(S*S*z.e,r*(r-z.e)))

    def mag(self):
        return Ball(isqrt(self.x*self.x+self.y*self.y),0,self.e+1)

    def root(self):
        assert not self.y and self.x > self.e
        a=isqrt((self.x-self.e)*S)
        b=isqrt((self.x+self.e)*S)+1
        return Ball(a,0,b-a)

    def top(self):
        assert self.y==0
        return self.x+self.e

    def low(self):
        assert self.y==0
        return self.x-self.e

    def inflate(self,e):
        return Ball(self.x,self.y,self.e+e)

    def rational(self):
        return [self.x,S]


def ball(x):
    if type(x) is Ball:
        return x
    if type(x) is int:
        return Ball(x*S)
    return Ball(x.numerator*S//x.denominator,0,1)


def log_small(u,v):
    # 2 atanh(u/v), 0 <= u/v <= 1/3. Positive remainder below 3/3^321.
    assert 0<=3*u<=v and 3*S < power(3,321)
    a=u*S//v
    t=0
    for j in range(160):
        t += a//(2*j+1)
        a=a*u*u//(v*v)
    # Each power loses <9/8 ticks, each division <1 more.
    return Ball(2*t,0,800)


LOG2=log_small(1,3)


@lru_cache(None)
def logq(n):
    n=Q(n)
    assert n>=1
    u,v=n.numerator,n.denominator
    k=(u//v).bit_length()-1
    v <<= k
    return k*LOG2+log_small(u-v,u+v)


def ex(z):
    h = max(0, (32*(abs(z.x)+abs(z.y)+z.e)).bit_length()-455)
    t=z/(1<<h)
    assert 32*(abs(t.x)+abs(t.y)+t.e)<=S
    acc=ball(1)
    for i in range(49,0,-1):
        acc=1+acc*t/i
    acc=acc.inflate(ceildiv(2*S,fac(50)*(1<<250)))
    for _ in range(h):
        acc=acc*acc
    return acc


def b_pulse(q,x):
    return x//q-(x-1)//q


def first_owners(lim):
    out=[0,1]
    primes=[]
    for x in range(2,lim+1):
        for p in primes:
            if p*p>x:
                break
            if b_pulse(p,x):
                out.append(p)
                break
        else:
            p=0
        if len(out)==x:
            primes.append(x)
            out.append(x)
        assert out[x]*(x//out[x])==x
    bump('bank_171_primes',len(primes))
    return out


def lattice():
    p,d,L,U=5,3,12,18
    x=15
    saw=lambda k,x: Q(x%k,k)
    v=sum(b_pulse(p*d,t) for t in range(L+1,U+1))
    assert v==Q(U-L,p*d)+(saw(d,L)-saw(d,U))/p+saw(p,L//d)-saw(p,U//d)
    assert U%(p*d)==U%d+d*((U//d)%p)
    return dict(declaration='gem04_lifted_window',algorithm='b_pulse, first_owners, dirichlet',
                L=L,U=U,x=x,tile=x//d,slot=x%d,source=d,cofactor=x//d,
                p=p,lift=p*d,lifted_hits=v,carry=(U//d)%p)


def bernoullis(n):
    B=[Q(1)]
    for i in range(1,n+1):
        B.append(-sum(comb(i+1,k)*b for k,b in enumerate(B))/(i+1))
    for i,fr in smooth['even_P_K_exact_q'].items():
        assert Q(*fr)==abs(B[int(i)])/fac(int(i))
    return B


B=bernoullis(180)


def atan_inv(t):
    a=sum(Q(power(-1,k),(2*k+1)*power(t,2*k+1)) for k in range(108))
    return ball(a).inflate(ceildiv(S,power(t,217)))


PI=16*atan_inv(5)-4*atan_inv(239)


def kernel(k):
    if k%2==0:
        return ball(abs(B[k])/fac(k))
    return ball(2*(1+Q(1,1<<k)+Q(1,(k-1)*(1<<(k-1)))))/power(2*PI,k)


@lru_cache(None)
def ramp(m):
    # Bernstein representation. Convert to monomials independently of the beta formula.
    D=2*m+1
    c=[sum(comb(D,l)*comb(D-l,i-l)*power(-1,i-l)
           for l in range(min(i,m)+1)) for i in range(D+1)]
    s=smooth['smoothsteps']['w_'+str(D)]
    assert c==s['exact_int_coeffs'] and not sum(c)
    jets=[c]
    energies=[]
    for j in range(1,D+1):
        v=[i*z for i,z in enumerate(jets[-1]) if i]
        jets.append(v)
        e=sum(Q(x*y,i+k+1) for i,x in enumerate(v) for k,y in enumerate(v))
        assert e==Q(*s['l2_norm_sq_exact_q'][str(j)])
        energies.append(e)
        assert v[0]==power(-1,j+1)*sum(v)
        if j<=m:
            assert v[0]==0
        bump('jet_energy')
    assert jets[m+1][0]==s['endpoint_jump_at_0']
    return jets,energies


def eval_poly(c,x):
    t=0
    for a in reversed(c):
        t=t*x+a
    return t


def dirichlet(sigma,t,limit,owners):
    # Native prime anchors. A first hit d carries its exact quotient x/d.
    sig=[ball(u) for u in sigma]
    out=[[ball(0),ball(1)] for u in sig]
    for n in range(2,limit+1):
        d=owners[n]
        if d<n:
            for col in out:
                col.append(col[d]*col[n//d])
        else:
            rot=ex(Ball(0,-ball(t).x,ball(t).e)*logq(n))
            for u,col in zip(sig,out):
                col.append(rot*ex(-u*logq(n)))
        if n in (4,15,77,150,2179,limit):
            for u,col in zip(sig,out):
                val=ex(-(u+ball(t)*Ball(0,S))*logq(n))
                assert (col[-1]-val).mag().low()<=0
                bump('independent_quotient_checks')
    bump('physical_terms',(limit-1)*len(sig))
    return out


def zeta_disk(s,col,n,K=152):
    # Ordinary EM on the untapered series, independent of ramp quadrature.
    t=sum(col[1:n+1])+col[n]*(ball(n)/(s-1)-Q(1,2))
    f=col[n]
    for j in range(1,K+1):
        f=f*(s+(j-1))/n
        if j&1:
            t+=f*(B[j+1]/fac(j+1))
    rad=(n*f.mag()*kernel(K)/(Ball(s.x,0,s.e)+K-1)).top()
    assert K>=4 and K%2==0 and n>=1
    assert 0<rad<S//power(10,35)
    bump('finite_em_anchors')
    return t.inflate(rad)


def primitive(m,s,a,b):
    # Evaluate the pole integral independently via shifted monomials and by IBP.
    W=b-a
    A=ex(-s*logq(a))
    F=ex(-s*logq(b))
    L=A*a/(1-s)
    c=ramp(m)[0][0]
    for k in range(len(c)):
        ck=sum(Q(c[l]*comb(l,k)*power(-a,l-k),power(W,l)) for l in range(k,len(c)))
        L+=(F*power(b,k+1)-A*power(a,k+1))*ck/(k+1-s)
    scale=ball((2*m+1)*comb(2*m,m))/(1-s)
    ans=ball(0)
    for j in range(2*m+1):
        scale=scale/((j+2-s)*W)
        if j>=m:
            q=power(-1,j-m)*fac(j)*comb(m,j-m)
            ans+=scale*q*(F*power(b,j+2)-A*(power(-1,j)*power(a,j+2)))
    assert (ans-L).mag().low()<=0
    bump("ibp_monomial_agreement")
    return ans


def xjets(s,a,K):
    data=[ex(-s*logq(a))]
    for j in range(K):
        data.append(data[-1]*(-s-j)/a)
    return data


def boundary(m,K,a,b,ja,jb):
    jets=ramp(m)[0]
    acc=ball(0)
    for k in range(m+1,K):
        if B[k+1]:
            for j in range(m+1,min(k,2*m+1)+1):
                coeff=B[k+1]*comb(k,j)/fac(k+1)/power(b-a,j)
                acc+=(ja[k-j]*jets[j][0]-jb[k-j]*sum(jets[j]))*coeff
    return acc


def direct_jump(m,K,a,b,ja,jb):
    # Multiply the two local Taylor series first, then take endpoint differences.
    out=ball(0)
    for x,col,sg in [(a,ja,1),(b,jb,-1)]:
        coeff=ramp(m)[0][0]
        loc=[sum(Q(v*comb(i,l)*power(x-a,i-l),power(b-a,i))
                 for i,v in enumerate(coeff) if i>=l) for l in range(len(coeff))]
        loc[0]-=int(x==a)
        for k in range(1,K,2):
            v=sum(col[k-i]*loc[i]/fac(k-i) for i in range(min(len(loc),k+1)))
            out+=v*(sg*B[k+1]/(k+1))
    return out


def radius(m,k,a,b,sigma,ja,jb):
    # Pull a^(-p) outside the square root before fixed point rounding.
    W=b-a
    jets,energies=ramp(m)
    t=ball(0)
    p=sigma+k
    for i in range(16):
        lo,hi=Q(i,16),Q(i+1,16)
        wt=eval_poly(jets[0],lo)-eval_poly(jets[0],hi)
        assert wt>0
        t+=ex((1-p)*logq(1+W*lo/a))*wt
    t=t*ja[k].mag()*a/(p-1)
    for j in range(1,min(k,2*m+1)+1):
        r=k-j
        ratio=2*(sigma+r)-1
        u=1-ex(-ratio*logq(Q(b,a)))
        size=(u*Q(a,W)/ratio*energies[j-1]).root()
        t+=size*ja[r].mag()*comb(k,j)/power(W,j-1)
    return t*kernel(k)


def high_head(m,s,a,b,sigma,z,ja,jb):
    # Independent finite interval quadrature. Absolute polynomial coefficient
    # sums replace both the panel bound and the L2 bound here.
    K=30
    W=b-a
    err=ja[K].mag()*(W+ball(a)/(sigma+K-1))
    for j,coeff in enumerate(ramp(m)[0][1:],1):
        err+=ja[K-j].mag()*(comb(K,j)*sum(map(abs,coeff)))/power(W,j-1)
    jump=direct_jump(m,K,a,b,ja,jb)
    return (z-jump).inflate((err*kernel(K)).top())


def ratio_head(H,T,err,U):
    ratio=(H/T).mag()
    assert T.mag().low()>U.top()
    return (err+ratio*U)/(T.mag()-U)


def close(x,q,rel=8,abs_exp=80):
    q=Q(*q)
    d=(x-q).mag()
    assert d.top() <= S*(abs(q)/power(10,rel)+Q(1,power(10,abs_exp))), (q, x.x, x.e)


def em_test():
    samples=track['grid36_noncircular_em_scoreboard']
    target={(v['height'],v['m'],v['K']):v for v in track['exact_em_identity_64d_verification']}
    owners=first_owners(25000)
    raw=[]
    margins=[]
    rows=[]
    paired=[]
    for start in range(0,36,6):
        cells=samples[start:start+6]
        height=cells[0]['height']
        job=base['headline_jobs'][height+'__c_1__a_0p5']
        a,b,t=job['X_0'],job['X_end'],Q(*job['t'])
        assert a>=12 and 2*b==3*a
        is_low=start<18
        n=max(140,ceildiv(t.numerator,t.denominator))
        sigmas=[Q(d['sigma']) for d in cells]
        heads=dirichlet(sigmas,t,max(n,b if is_low else 0),owners)
        for d,sig,col in zip(cells,sigmas,heads):
            assert (d['X_0'],d['X_end'],d['height'])==(a,b,height)
            s=ball(sig)+ball(t)*Ball(0,S)
            cols=(col,[z*z for z in col])
            zs=[zeta_disk(s*j,cols[j-1],n) for j in (1,2)]
            J=[(xjets(j*s,a,30),xjets(j*s,b,30)) for j in (1,2)]
            for m in (4,5,6):
                H=[]
                I=[]
                for r in (0,1):
                    pole=primitive(m,(r+1)*s,a,b)
                    I.append(pole)
                    if is_low:
                        total=sum(cols[r][1:a+1])
                        for i in range(1,b-a+1):
                            weight=eval_poly(ramp(m)[0][0],Q(i,b-a))
                            total+=cols[r][a+i]*weight
                        H.append(total-pole)
                        bump("direct_taper")
                    else:
                        H.append(high_head(m,(r+1)*s,a,b,sig*(r+1),zs[r],*J[r]))
                        bump("finite_em_acceleration")
                for k in sorted({m+1,m+2,8,12,20}):
                    BC=[]
                    err=[]
                    rem=[]
                    for r in (0,1):
                        jump=boundary(m,k,a,b,*J[r])
                        rem.append(radius(m,k,a,b,(r+1)*sig,*J[r]))
                        err.append(jump.mag()+rem[r])
                        BC.append(H[r]+jump)
                        # No threshold is taken from a reference row.
                        assert (zs[r]-BC[r]).mag().top()<=rem[r].low(),(height,sig,m,k,r,'BC',str((zs[r]-BC[r]).mag().top()),rem[r].low(),zs[r].e,BC[r].e)
                        assert (zs[r]-H[r]).mag().top()<=err[r].low()
                        bump('em_both_radii')
                        if k%2==0:
                            bump('even_order_radius_pairs')
                        if r==0 and is_low and sig==Q(501,1000):
                            hit=target[height,m,k]
                            for read,key in [(jump.mag(),'abs_bd1'),(err[r],'eps1_EM'),
                                             (rem[r],'rem1_ub'),((zs[r]-H[r]).mag(),'eps1_true'),
                                             ((zs[r]-BC[r]).mag(),'rem1_true')]:
                                close(read,hit[key],7,70)
                            bump('matched_identity_rows')
                    for pair,radii in [(H,err),(BC,rem)]:
                        e=ratio_head(*pair,*radii)
                        assert (zs[0]/zs[1]-pair[0]/pair[1]).mag().top()<=e.low()
                        bump('ratio_error_bound')
                    if k==8 and m==4:
                        hh=(H[0]/H[1]).mag()
                        e=ratio_head(*H,*err)
                        assert 2*e.top()<hh.low()
                        ez=ball(Q(*d['abs_Z']))
                        gap=ball(Q(*d['S_free']))-2*ez*e
                        if not is_low:
                            gap-=ez*(I[0]/zs[1]).mag()
                        assert gap.low()>0
                        close(gap,d['M_abs_2x_EM_w9_K8'],6,10)
                        margins.append(gap.low())
                        ab=(H[0]+I[0],H[1]+I[1])
                        # Same analytic estimate, pole removed or paid as extra error.
                        off=[err[i]+I[i].mag() for i in (0,1)]
                        off_ok=False
                        if ab[1].mag().low()>off[1].top():
                            off_ok=2*ratio_head(*ab,*off).top() < (ab[0]/ab[1]).mag().low()
                        paired.append(int(off_ok))
                        rows.append([height,d['sigma'],gap.low(),hh.low()-2*e.top(),int(off_ok)])
                        raw.append((zs[0]-H[0]-I[0]).mag().low()>(zs[0]-H[0]).mag().top())
    assert counts['matched_identity_rows']==len(target)==42 and len(margins)==36
    return dict(ON_positive=len(margins),OFF_positive=sum(paired),OFF_larger_H1_error=sum(raw),
                min_margin_ticks=min(margins),scale=S,rows=rows,
                row_fields=['height','sigma','margin_lower','ratio_room_lower','OFF_pass'],
                scope='S_free and abs_Z are fixed survey inputs. Heights and centers use exact rationals. The high finite sums use order-30 EM. Low sums are direct.')


def laguerre():
    data=jac['exact_symbolic_appell_perturbation']
    # Test all coefficients in the bivariate polynomial ring. No degree samples.
    fixed={'k3':Q(1),'k4':Q(-3,2),'k5':Q(3),'k6':Q(-15,2)}
    result={}
    for key in ('D_j_order3_exact_polys_q','E2_k_order4_exact_polys_q'):
        rows=data[key]
        indices=sorted({i for row in rows.values() for i in row})
        def reduce_coeff(index,ratios):
            total=Q()
            for mon,row in rows.items():
                val=Q(*row.get(index,[0,1]))
                for item in mon.split('*'):
                    k,_,exp=item.partition('^')
                    val*=power(ratios[k],int(exp or 1))
                total+=val
            return total
        plain=dict(fixed,k4=0,k5=0,k6=0)
        assert all(reduce_coeff(i,fixed)==0 for i in indices)
        residuals=sum(reduce_coeff(i,plain)!=0 for i in indices)
        assert residuals>0
        bump("bivariate_exact_zeros",len(indices))
        result[key]={'ON_zeros':len(indices),'OFF_residuals':residuals}
    return result


def matrix_test(name,row):
    dim=row['vpole_dim']
    flat=row['raw_lower_triangle']
    vec=row['pole_vector']
    def raw(i,j):
        return flat[max(i,j)*(max(i,j)+1)//2+min(i,j)]
    assert len(flat)==55 and dim==10-int(bool(vec))
    def product(A,B):
        return sum(A[i]*B[j]*raw(i,j) for i in range(10) for j in range(10))
    if vec:
        assert product(vec,vec)<0
        basis=[[int(i==j+1)*vec[0]-int(i==0)*vec[j+1] for i in range(10)] for j in range(9)]
        assert all(not sum(x*y for x,y in zip(b,vec)) for b in basis)
    else:
        basis=[[int(i==j) for i in range(10)] for j in range(10)]
    mat=[[product(a,b) for b in basis] for a in basis]
    def ldlt(A):
        n=len(A)
        L=[[Q(i==j) for j in range(n)] for i in range(n)]
        D=[]
        for i in range(n):
            for j in range(i+1):
                val=A[i][j]-sum(L[i][k]*D[k]*L[j][k] for k in range(j))
                if j==i:
                    assert val
                    D.append(Q(val))
                else:
                    L[i][j]=val/D[j]
        assert all(sum(L[i][k]*D[k]*L[j][k] for k in range(n))==A[i][j]
                   for i in range(n) for j in range(n))
        return L,D
    L,D=ldlt(mat)
    _,U=ldlt([[raw(i,j) for j in range(10)] for i in range(10)])
    assert (min(U)>0)==row['unprojected_ldlt_positive']
    assert min(D)>0 and D==[Q(*r) for r in row['exact_rat_ldlt_pivots']]
    piv=1
    diag=[]
    for z in D:
        piv*=z
        diag.append(piv)
    assert [L[i][j]*diag[j] for i in range(dim) for j in range(i+1)]==row['bareiss_panel_int']
    src=(ROOT/'FejerB1L3FiveTimes19PrimorialCert.lean').read_text()
    block=src.split('def '+name+' : GridCert :=')[1].split('⟩')[0]
    assert list(map(int,re.findall(r'-?[0-9]+',block)))==flat+vec+row['bareiss_panel_int']
    bump('reconstructed_gram_cells',dim*dim)
    return int(min(U)>0)


# Integer Gaussian quadrature convention of the pinned 96-bit input format.
# The independent closed transform below checks the selected test function.
U=1<<96


def log96(n):
    k=n.bit_length()-1
    def series(x):
        v=(x-U)*U//(x+U)
        v2=v*v//U
        out=0
        for i in range(57):
            out+=2*(v//(2*i+1))
            v=v*v2//U
        return out
    return series(n*U//(1<<k))+k*series(U+U)


def exp96(n):
    k,y=divmod(n,log96(2))
    a=U
    for j in reversed(range(1,47)):
        a=U+(a*y)//(U*j)
    return (a<<k) if k>=0 else a>>-k


def cos96(n):
    h=(n>>9)*(n>>9)
    a=U
    for i in reversed(range(1,22)):
        a=U-a*h//(U*U*(2*i-1)*2*i)
    for _ in range(9):
        a=(a*a>>(96-1))-U
    return a


def gauss_nodes():
    def pair(x):
        older,y=U,x
        for j in range(1,24):
            older,y=y,((2*j+1)*x*y//U-j*older)//(j+1)
        return older,y
    roots=[]
    for i in range(128):
        l=i<<89
        r=l+(1<<89)
        pred=pair(l)[1]>0
        if (pair(r)[1]>0)==pred:
            continue
        for k in reversed(range(89)):
            m=l+(1<<k)
            if (pair(m)[1]>0)==pred:
                l=m
        y,z=pair(l)
        assert abs(z)<2048
        w=2*U*(U-l)*(U+l)//(24*y*24*y)
        roots.extend([(l,w),(-l,w)])
    assert len(roots)==24
    return roots


def fejer_transform(beta):
    # 4 ∫_0^L g cosh(t y)(1+cos(40y)) dy from both translated tents.
    h=logq(48498450)/3
    def moment(z):
        plus,minus=ex(h*z),ex(-h*z)
        return (plus+minus-2)*(2-plus*plus-minus*minus)/(h*z*z)
    t=ball(beta-Q(1,2))
    a=moment(t)
    b=moment(t+Ball(0,40*S))
    return Ball(2*(a.x+b.x),0,2*(a.e+b.e))


def q96():
    step=log96(48498450)//3
    shifts=['3/5','11/20','51/100','509/1000']
    q=dict.fromkeys(shifts,0)
    pole=0
    nodes=gauss_nodes()
    for cell in range(48):
        for root,wt in nodes:
            x=step*((2*cell+1)*U+root)//(32*U)
            w=wt*step//(32*U)
            j=x*U//step
            g=2*max(0,U-j)-max(0,U-abs(j-2*U))
            z=(g*cos96(20*x))//U
            pole+=4*w*z*((exp96(x//2)+exp96(-(x//2)))//2)//(U*U)
            coef=4*w*g*(U+cos96(40*x))
            for b in q:
                t=Q(b)-Q(1,2)
                y=x*t.numerator//t.denominator
                q[b]+=coef*((exp96(y)+exp96(-y))//2)//(U*U*U)
    for b,x in q.items():
        diff=(fejer_transform(Q(b))-Q(x,U)).mag()
        assert diff.top()*power(10,15)<S
    bump('tick96_nodes',len(nodes)*48)
    return q,pole



def spectrum():
    ladder=jac['fejer_b1_3x19_and_5x19_ladder']
    matrices=ladder['vpole_5_canonical_3x19_and_5x19']['5*19#']
    test=ladder['fejer_b1_l3_dipoles_3x19_and_5x19']['5*19#']
    names=['zeta5x19B1','chi4_5x19B1','chi12_5x19B1','gauss5x19B1','realQuad5x19B1']
    q,p0=q96()
    passed=[]
    betas=['3/5','11/20','51/100']
    neg={b:[] for b in betas}
    vals={}
    src=(ROOT/'FejerB1L3FiveTimes19PrimorialCert.lean').read_text()
    qtable=src.split('def quartet96')[1].split('def dipoleData')[0]
    branches=src.split('def dipoleData')[1].split('theorem five_negative')[0].split('=> dipoleRead ')[1:]
    assert len(branches)==len(names)==len(test['fejer_B1_opt_L3'])
    for sym,d,branch in zip(names,test['fejer_B1_opt_L3'],branches):
        name=d['conductor']
        cert=matrices[name]
        assert cert['H']==5*2*3*5*7*11*13*17*19==48498450
        passed.append(matrix_test(sym,cert))
        pole,arch,prime=(d[t+'_tick96'] for t in ('pole','arch','prime_H'))
        assert [pole,arch,prime]==list(map(int,re.findall(r'-?[0-9]+',branch.splitlines()[0])))
        assert pole==(p0 if cert['pole_vector'] else 0)
        assert pole+arch-prime==d['online_tick96']
        assert '(quartet96 b)' in branch and '509/1000 then '+str(q['509/1000']) in qtable
        vals[name]={}
        for beta in betas:
            row=d['by_beta'][beta]
            tick=row['q_neg_tick96']
            assert q[beta]==tick
            assert ('b = '+beta+' then '+str(tick)) in qtable
            z=pole+arch-prime+tick
            assert z==row['w_full_tick96'] and Q(z,1<<96)==Q(*row['w_full_rat'])
            assert (z<0)==row['strictly_negative']
            if z<0:
                neg[beta].append(name)
            vals[name][beta]=z
            bump('dipole_ticks')
    assert list(map(len,neg.values()))==[5,3,1]
    assert neg['51/100']==['zeta'] and vals['zeta']['51/100']==-5080808032151883312729722297
    extra=test['fejer_B1_opt_L3'][0]['online_tick96']+q['509/1000']
    assert extra==-2602130807851088368371396372
    vals['zeta']['509/1000']=extra
    return dict(ON_grid_pass=5,OFF_raw_pass=sum(passed),ON_negative=neg,tick96=vals)


def main():
    assert __debug__ and B[7]==0
    data={'flicker':lattice(),'summary':{'appell':laguerre(),'fejer':spectrum(),'em':em_test()},
          'native_operator_receipts':counts,'survey_sha256':SEALED,
          'all_checks_ok':True,'scope':'Finite fixed input replay. No global zero claim.'}
    print(json.dumps(data,sort_keys=True,indent=2,allow_nan=False))


if __name__=='__main__':
    main()
