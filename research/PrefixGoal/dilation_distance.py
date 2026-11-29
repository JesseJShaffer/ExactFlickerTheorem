"""Finite Mellin projection certificates on physical quotient cells. Run with python3 -B."""
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
import json
from math import ceil, floor, gcd, isqrt, lcm

import gmpy2 as mp
import numpy as np

PHASE = 1 << 80
GRAM = 1 << 44
COEFF = 1 << 30
CUT = 3072
CLIP = 1024
TABLE = {2: (0, 1), 3: (0, 1, 2), 4: (0, 1, 1, 0),
         12: (0, 1, 1, 1, 1, 0, 0, -1, -1, -1, -1, 0)}


def cmul(a, b):
    return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]


def cscale(a, s):
    return a[0]*s, a[1]*s


def dyadic(x):
    a, b = x.as_integer_ratio()
    return (int(a)*PHASE)//int(b)


@lru_cache(maxsize=24000)
def power(m, D, s, t):
    # x^(-s-it). All calls use 1 <= x <= 3072, |t| <= 128, and 1/2 <= s <= 1.
    assert 1 <= m/D <= CUT and abs(t) <= 128 and Q(1,2) <= s <= 1
    with mp.context(precision=160, round=mp.RoundToNearest):
        logx = mp.log(mp.mpfr(m)/D)
        size = mp.exp(-logx*(mp.mpfr(s.numerator)/s.denominator))
        phase = -logx*(mp.mpfr(t.numerator)/t.denominator)
        si, co = mp.sin_cos(phase)
        return dyadic(size*co), dyadic(size*si)


@lru_cache(maxsize=None)
def primitives(owner, order):
    period = len(TABLE[owner])
    avg = Q(sum(TABLE[owner]),period)
    polys = [[v-avg] for v in TABLE[owner]]
    edges = []
    suprema = []
    for _ in range(order):
        at = Q(0)
        total = Q(0)
        next_polys = []
        for poly in polys:
            p = [at]+[c/i for i,c in enumerate(poly,1)]
            at = sum(p)
            total += sum(c/i for i,c in enumerate(p,1))
            next_polys.append(p)
        assert at == 0
        mean = total/period
        for p in next_polys:
            p[0] -= mean
        edges.append(next_polys[0][0])
        suprema.append(max(sum(map(abs,p)) for p in next_polys))
        polys = next_polys
    return avg, edges, suprema


@lru_cache(maxsize=None)
def base_transform(owner, s, t):
    tab = TABLE[owner]
    base, edges, suprema = primitives(owner,20)
    prefix = [0,0]
    for m in range(1,CUT):
        jump = tab[m%owner]-tab[(m-1)%owner]
        if jump:
            x,y = power(m,1,s,t)
            prefix[0] += x*jump
            prefix[1] += y*jump
    final = power(CUT,1,s,t)
    inv = (s/(s*s+t*t), -t/(s*s+t*t))
    principal = cmul(tuple((a+(base-tab[(CUT-1)%owner])*b)/PHASE for a,b in zip(prefix,final)),inv)
    rise = (Q(1),Q(0))
    boundary = [Q(0),Q(0)]
    for j,edge in enumerate(edges,1):
        term = cscale(rise,edge/CUT**j)
        boundary[0] += term[0]
        boundary[1] += term[1]
        rise = cmul(rise,(s+j,t))
    adjust = cmul(cscale(final,Q(1,PHASE)),boundary)
    mult = Q(1)
    for j in range(1,len(edges)+1):
        mult *= s+j+abs(t)
    # CUT^(-s) <= 1/floor(sqrt(CUT)), since s >= 1/2.
    tail = suprema[-1]*mult/((s+len(edges))*CUT**len(edges)*isqrt(CUT))
    # The total jump variation is <= 2*CUT and |1/w|<=2. Bound both components.
    phase_error = Q(8,PHASE)*(4*CUT+sum(map(abs,boundary))+8)
    return (principal[0]-adjust[0],principal[1]-adjust[1]), tail+phase_error


def sqrt_lower(x):
    return Q(isqrt((x.numerator*PHASE**2)//x.denominator),PHASE)


def tail_pair(a, b):
    oa, na = a
    ob, nb = b
    pa, pb = oa*na, ob*nb
    g = gcd(pa,pb)
    def means(o,n,p):
        cells = [0]*g
        for m in range(p):
            cells[m%g] += TABLE[o][m//n]
        return cells
    av,bv = means(oa,na,pa),means(ob,nb,pb)
    mean = Q(g*sum(x*y for x,y in zip(av,bv)),pa*pb)
    cap = max(map(abs,TABLE[oa]))*max(map(abs,TABLE[ob]))
    return mean, lcm(pa,pb)*(cap+abs(mean))


def owner_bank(D, owners):
    nset = sorted(set(range(D,2*D+1)) | {D*j for j in range(3,13)})
    return [(o,n) for o in owners for n in nset]


def grid_pass(gain):
    return (7-gain)**2 < 48


def boundary_tests():
    from tilted_zero_count import B, theta_grid, wave_sum
    from pathlib import Path
    old=json.loads(Path(__file__).with_name('circular_zero_count.json').read_bytes())
    out = {}
    for conductor,raw in theta_grid().items():
        owner = 2 if conductor==1 else conductor
        name = {1:'xi',4:'chi4',12:'chi12'}[conductor]
        def sign(t):
            y = wave_sum(t,raw)
            assert abs(y)>7*(B>>160)
            return y>0
        last,side=Q(0),True
        brackets=[]
        for i in range(1,96*8+1):
            t=Q(i,8)
            current=sign(t)
            if current!=side:
                lo,hi=last,t
                while hi-lo>Q(1,2**25):
                    mid=(lo+hi)/2
                    if sign(mid)==side:
                        lo=mid
                    else:
                        hi=mid
                brackets.append((lo,hi))
            last,side=t,current
        prior=old['families'][name][0]['charts'][-1]
        assert prior['T']==96 and prior['meshes']['8']['complete']
        assert len(brackets)==prior['meshes']['8']['inside']
        M=max(map(abs,TABLE[owner]))
        norm_lo=sum(Q(TABLE[owner][j%owner]**2,j*(j+1)) for j in range(1,256))
        norm_hi=norm_lo+Q(M*M,256)
        rows=[]
        first=None
        for left,right in brackets:
            center=(left+right)/2
            dw=(right-left)/2
            def abs_box(h):
                v,err=base_transform(owner,Q(1,2)+h,center)
                v0=sqrt_lower(v[0]**2+v[1]**2)
                return max(Q(0),v0-2*err),v0+Q(1,PHASE)+2*err
            test=Q(1,4096)
            for _ in range(10):
                value,_=abs_box(test)
                lower=value/(test+dw)-8*M*(test+dw)
                if lower>0:
                    break
                test/=2
            assert lower>0,(conductor,left,test)
            # Disks around the known line zeros, with a uniform half-gain certificate
            # throughout the box |t-center| <= width, 0<h<=height.
            width=Q(1,2)
            while 8*M*(2*width+dw)>lower/2:
                width/=2
            h=width
            while (lower/2)**2<32*M*M*h:
                h/=2
            rows.append([int(left*2**25),floor(lower*10**9),width.denominator,h.denominator])
            if first is None:
                samples=[]
                for i in (3,5,7,9):
                    step=Q(1,2**i)
                    lo,hi=abs_box(step)
                    original=(2*step*lo**2/norm_hi,2*step*hi**2/norm_lo)
                    divided=2*step*lo**2/((step+dw)**2*(2*M)**2)
                    samples.append([i,floor(original[0]*10**15),ceil(original[1]*10**15),
                                    floor(divided*10**15)])
                first=dict(theta_bracket=[str(left),str(right)],single_row_e15=samples)
        out[name]=dict(rows=rows,first=first)
    return out


def arithmetic_controls():
    from tilted_zero_count import chi, logq, UNIT
    from signed_lobe_packet import source_profiles, pibox, B
    # Cross-check the physical jump at each arithmetic address before grouping.
    atlas=source_profiles()
    for o in (4,12):
        assert all(TABLE[o][n%o]-TABLE[o][(n-1)%o]==chi(o,n) for n in range(1,126))
    for o in (2,3):
        assert all(TABLE[o][n%o]-TABLE[o][(n-1)%o]==1-o*int(n%o==0) for n in range(1,126))
    pairs=0
    for a in ((2,6),(3,7),(4,8),(12,11)):
        for b in ((2,3),(3,8),(4,12),(12,7)):
            A=lcm(210,12)
            o,n=a
            q,d=b
            period=lcm(o*n,q*d)
            start=CLIP*6+1
            mass=0
            for m in range(start,start+period):
                wave,slot=divmod(m,A)
                u,rem=divmod(m,n)
                v,z=divmod(m,d)
                assert A*wave+slot==n*u+rem==d*v+z
                mass+=TABLE[o][u%o]*TABLE[q][v%q]
            assert Q(mass,period)==tail_pair(a,b)[0]
            pairs+=1
    # A finite rational control for the cost at a hypothetical zero and the coarse grid bound.
    h=Q(1,8)
    alpha=Q(13,64)
    dt=Q(1,16)
    cost=4*h*alpha/((h+alpha)**2+dt**2)
    assert cost==1-((h-alpha)**2+dt**2)/((h+alpha)**2+dt**2)
    # Multiplying all sources by 1+64*256^(-s) places a true common zero in each band.
    p0,p1=(Q(a,B) for a in pibox())
    l0,l1=(Q(a,UNIT) for a in logq(2))
    forced=[]
    for k in (0,50,10000):
        a=(2*k+1)*p0/(8*l1)
        b=(2*k+1)*p1/(8*l0)
        center=Q(round(2*(a+b)),4)
        drift=max(abs(a-center),abs(b-center))
        gain_upper=1-Q(1,4)/(Q(1,4)+drift**2)
        assert (7-gain_upper)**2>48
        forced.append([k,str(center),ceil(10**6*gain_upper)])
    tails={}
    for o,tab in TABLE.items():
        mean,edge,_=primitives(o,1)
        start=edge[0]
        energy=Q(0)
        for value in tab:
            slope=value-mean
            energy+=start**2+start*slope+slope**2/3
            start+=slope
        assert start==edge[0]
        tails[o]=[str(mean),str(energy/o)]
    return dict(full_period_checks=pairs,source_sha256=sha256(str(atlas).encode()).hexdigest(),
                inserted_zero_cost=str(cost),masked_gain_upper_e6=forced,tail_mean_and_primitive_square=tails)


class Bank:
    def __init__(self,D,owners):
        self.D = D
        self.rows = owner_bank(D,owners)
        M = CLIP*D
        cells = np.arange(D,M,dtype=np.int64)
        weights = (GRAM*D+cells*(cells+1)-1)//(cells*(cells+1))
        values = np.array([np.array(TABLE[o])[cells//n%o] for o,n in self.rows])
        assert 4*int(weights.sum()) < 2**62
        self.head = (values @ (values*weights).T).tolist()
        self.mean = []
        self.debit = []
        for a in self.rows:
            pair = [tail_pair(a,b) for b in self.rows]
            self.mean.append([round(v*GRAM/CLIP) for v,_ in pair])
            self.debit.append([ceil(v*GRAM/(CLIP*(M+1))) for _,v in pair])
        # The proposal uses the mean of the folded physical tail plus a small ridge.
        self.fit = [[v+w+(GRAM//16384 if i==j else 0) for j,(v,w) in enumerate(zip(row,self.mean[i]))]
                    for i,row in enumerate(self.head)]
        self.owner_bounds = [max(map(abs,TABLE[o])) for o,_ in self.rows]

    def direction(self, vec):
        target = [round(v*COEFF*GRAM) for v in vec]
        data = [0]*len(target)
        residual = list(target)
        for cycle in range(48):
            order = range(len(data)) if cycle%2==0 else reversed(range(len(data)))
            for j in order:
                col = self.fit[j]
                step = (2*residual[j]+col[j])//(2*col[j])
                if step:
                    data[j] += step
                    residual = [v-step*c for v,c in zip(residual,col)]
        return data

    def energy(self, data):
        head = sum(x*sum(y*v for y,v in zip(data,row)) for x,row in zip(data,self.head))
        folded = sum(x*sum(y*v for y,v in zip(data,row)) for x,row in zip(data,self.mean))
        remainder = sum(abs(x)*sum(abs(y)*v for y,v in zip(data,row)) for x,row in zip(data,self.debit))
        folded += remainder+sum(map(abs,data))**2
        trivial = Q(sum(abs(x)*b for x,b in zip(data,self.owner_bounds))**2*GRAM,CLIP)
        return Q(head+min(trivial,folded),GRAM)

    def certificate(self,h,t):
        s = Q(1,2)+h
        values,errors = [],[]
        for owner,n in self.rows:
            v,err = base_transform(owner,s,t)
            scale = cscale(power(n,self.D,s,t),Q(1,PHASE))
            values.append(cmul(v,scale))
            errors.append(2*err+Q(4,PHASE)*(1+sum(map(abs,v))))
        real = self.direction([v[0] for v in values])
        imag = self.direction([v[1] for v in values])
        overlap = sum(x*v+y*w-(abs(x)+abs(y))*err for (v,w),err,x,y in zip(values,errors,real,imag))
        energy = self.energy(real)+self.energy(imag)
        gain = 2*h*max(Q(0),overlap)**2/energy if energy else Q(0)
        assert 0<=gain<=1
        return floor(gain*10**6)


HEAD = 512
INTEGRAL = 1 << 80
PANEL = 1 << 64


def conjugate(z):
    return z[0],-z[1]


@lru_cache(maxsize=16000)
def primitive(j, real, imag):
    # Antiderivative of x^(real+i*imag-1). The logarithmic case is continuous.
    assert abs(real)<=1 and abs(imag)<=128 and 1<=j<=HEAD+1
    with mp.context(precision=160,round=mp.RoundToNearest):
        u=mp.log(mp.mpfr(j))
        if real==0 and imag==0:
            return dyadic(u),0
        assert real**2+imag**2>=Q(1,256)
        r=mp.mpfr(real.numerator)/real.denominator
        t=mp.mpfr(imag.numerator)/imag.denominator
        b=mp.exp(r*u)
        si,co=mp.sin_cos(t*u)
        den=r*r+t*t
        return dyadic(b*(r*co+t*si)/den),dyadic(b*(r*si-t*co)/den)


def backward_panels(owner, s, t):
    val,err=base_transform(owner,s,t)
    inv=(s/(s*s+t*t),-t/(s*s+t*t))
    jump_sum=[0,0]
    rows=[]
    for j in range(1,HEAD):
        amplitude=TABLE[owner][j%owner]
        delta=amplitude-TABLE[owner][(j-1)%owner]
        term=power(j,1,s,t)
        for i in range(2):
            jump_sum[i]+=delta*term[i]
        c=cmul(cscale(jump_sum,Q(1,PHASE)),inv)
        rising=tuple(round(PANEL*(a-b)) for a,b in zip(c,val))
        constant=tuple(round(-PANEL*amplitude*b) for b in inv)
        assert max(map(abs,rising+constant))<=2**12*PANEL
        rows.append((rising,constant))
    # Uniform source error on x<HEAD includes numerical jump and F errors.
    head_err=HEAD*(2*err+Q(8*HEAD,PHASE))+Q(4*(HEAD+1),PANEL)
    M=max(map(abs,TABLE[owner]))
    avg,_,suprema=primitives(owner,12)
    length=sqrt_lower(s*s+t*t)
    partial=abs(avg)/length
    rise=Q(1)
    tail_bound=Q(M)/s
    if 3*HEAD>=owner*abs(t):
        variation=sum(abs(TABLE[owner][i]-TABLE[owner][i-1]) for i in range(owner))
        tail_bound=min(tail_bound,abs(avg)/length+Q(owner*variation,2*HEAD))
    for j,cap in enumerate(suprema,1):
        partial+=cap*rise/HEAD**j
        rise*=abs(t)+s+j
        tail_bound=min(tail_bound,partial+cap*rise/((s+j)*HEAD**j))
    return rows,head_err,tail_bound


def kernel_norms(owner,h,t,center,delta):
    # Inner products on [1,HEAD) of the two backward sources, plus the raw step.
    s=Q(1,2)+h
    M=max(map(abs,TABLE[owner]))
    A,ea,ta=backward_panels(owner,s,t)
    B,eb,tb=backward_panels(owner,Q(1,2),center)
    exps=((s,t),(Q(1,2),center),(Q(0),Q(0)))
    pairs=[(a,b) for a in range(3) for b in range(a,3)]
    last={}
    for a,b in pairs:
        x,y=exps[a];v,z=exps[b]
        last[a,b]=primitive(1,x+v-1,z-y)
    G={(a,b):[0,0] for a,b in pairs}
    for j,(av,bv) in enumerate(zip(A,B),1):
        mat={}
        for a,b in pairs:
            x,y=exps[a];v,z=exps[b]
            new=primitive(j+1,x+v-1,z-y)
            val=tuple(y-x for x,y in zip(last[a,b],new))
            mat[a,b]=val
            mat[b,a]=conjugate(val)
            last[a,b]=new
        terms=(((0,av[0]),(2,av[1])),((1,bv[0]),(2,bv[1])),
               ((2,(PANEL*TABLE[owner][j%owner],0)),))
        for a,b in pairs:
            for i,x in terms[a]:
                for k,y in terms[b]:
                    v=cmul(cmul(conjugate(x),y),mat[i,k])
                    G[a,b][0]+=v[0]; G[a,b][1]+=v[1]
    assert INTEGRAL==PHASE
    G={k:cscale(v,Q(1,PANEL**2*INTEGRAL)) for k,v in G.items()}
    # The midpoint denotes the rigorously bracketed zero up to delta.
    errors=[ea,eb+4*M*delta,Q(0)]
    tails=[ta,tb+4*M*delta,Q(M)]
    F,ferr=base_transform(owner,s,t)
    low=max(Q(0),sqrt_lower(sum(x*x for x in F))-2*ferr)
    def certificate(k,c):
        csize=sqrt_lower(c[0]**2+c[1]**2)+Q(1,PHASE)
        cross=cmul(c,G[0,k])[0]
        head=G[0,0][0]-2*cross+(c[0]**2+c[1]**2)*G[k,k][0]
        # Endpoint moment error <2^-76, four terms per pair and |coeff|<2^13.
        head+=Q(1,2**37)*(1+csize)**2
        assert head>=0
        root=sqrt_lower(head)+Q(1,PHASE)
        tail=tails[0]+csize*tails[k]
        if k==1 and c==(1,0):
            tail=min(tail,4*M*(h+abs(t-center)+delta))
        upper=(root+errors[0]+csize*errors[k])**2+tail**2/HEAD
        return 2*h*upper
    penalty=certificate(1,(Q(0),Q(0)))
    best=penalty
    for k in (1,2):
        ridge=G[k,k][0]+tails[k]**2/HEAD
        direction=cscale(conjugate(G[0,k]),1/ridge)
        c=tuple(Q(round(v*2**20),2**20) for v in direction)
        best=min(best,certificate(k,c))
        if k==1:
            best=min(best,certificate(k,(Q(1),Q(0))))
    def gain(den):
        return floor(10**6*low**2/(low**2+den))
    return gain(penalty),gain(best)


def resolve(cases,boundary):
    out={}
    for name,owner in (('xi',2),('chi4',4),('chi12',12)):
        zeros=[Q(2*r[0]+1,2**26) for r in boundary[name]['rows']]
        vals=[]
        product_gains=[]
        for h,t in cases:
            z=min(zeros,key=lambda x:abs(x-t))
            vals.append(kernel_norms(owner,h,t,z,Q(1,2**26)))
            F,err=base_transform(owner,Q(1,2)+h,t)
            low=max(Q(0),sqrt_lower(sum(x*x for x in F))-2*err)
            M=max(map(abs,TABLE[owner]))
            best=0
            for sigma0 in (Q(1,32),Q(1,16),Q(1,8),Q(1,4),Q(3,8)):
                trace=Q(1)
                for gamma in zeros:
                    for sign in (-1,1):
                        dt=abs(t-sign*gamma)+Q(1,2**26)
                        factor=(h*h+dt*dt)/((1+h-2*sigma0)**2+dt*dt)
                        trace=Q(ceil(PHASE*trace*factor),PHASE)
                noise=2*h*(M/sigma0)**2*trace
                best=max(best,floor(10**6*low**2/(low**2+noise)))
            product_gains.append(best)
        out[name]=dict(norms=vals,boundary_product=product_gains)
    return out


@lru_cache(maxsize=32768)
def log_center(x):
    with mp.context(precision=160,round=mp.RoundToNearest):
        return Q(dyadic(mp.log(mp.mpfr(x.numerator)/x.denominator)),PHASE)


def positive_products(q,all_roots,prime_rows,pi):
    from tilted_zero_count import chi
    # a=c+1/2. Half-integer a makes the outer Euler samples integer arguments.
    portfolios=((5,7),(7,9,11),(7,9,11,13))
    out={}
    for twice in portfolios:
        aa=[Q(n,2) for n in twice]
        from math import prod
        coeff=[prod(v*v for v in aa)/(2*a*prod(v*v-a*a for v in aa if v!=a)) for a in aa]
        # tan(sum of maximal factor angles) is not needed. The chord estimate for
        # arcsin gives sum angles <= (pi/2)*sum(1.5/a), which is < pi/2 here except
        # the tight four-factor case; there use arcsin(x)<=x/sqrt(1-x^2).
        theta=sum((Q(3,2)/a)/sqrt_lower(1-Q(9,4)/(a*a)) for a in aa)
        assert theta<pi[0]/2
        # On |d|<=1/2, the argument of each denominator is at most
        # 1.5/(a^2-2.25), sharper than the phase bound for all offsets.
        small=sum(Q(3,2)/(a*a-Q(9,4)) for a in aa)
        full=(1-small**2/2)/prod(1+Q(5,2)/(a*a) for a in aa)
        assert full>0
        real=2*(1-sum(1/(a*a-1) for a in aa)**2/2)/prod(1+Q(5,4)/(a*a) for a in aa)
        sign_census=min(real,4*full)
        lipschitz=4*sum(1/(a-1) for a in aa)/prod(1-1/(a*a) for a in aa)
        summary={}
        for center in range(201):
            total=Q(0)
            for a,r in zip(aa,coeff):
                c=int(a-Q(1,2))
                t2=center**2
                d2=Q(((c+1)**2+t2)*((c+2)**2+t2),(c-1)**2+t2) if q==1 else Q(((c+1 if q==4 else c)**2+t2))
                k=log_center(q*q*d2/(4*pi[0 if r>0 else 1]**2))
                for n,p,m,*_ in prime_rows:
                    k-=2*Q(chi(q,p)**m*(n*n-1),m*n**(c+2))*cosine_address(n,center)
                err=Q(2,(c-1)*128**(c-1))+Q(16,PHASE)
                total+=r*k+abs(r)*err
            debit=[]
            for lo,hi in all_roots:
                far=max(abs(lo-center),abs(hi-center))
                if far>16:
                    continue
                near=max(lo-center,center-hi,0)
                weight=Q(0)
                mid=(lo+hi)/2-center
                central=Q(0)
                for a,r in zip(aa,coeff):
                    d=far if r>0 else near
                    val=log_center(((a+1)**2+d*d)/((a-1)**2+d*d))
                    weight+=r*val-abs(r)*Q(2,PHASE)
                    point=log_center(((a+1)**2+mid*mid)/((a-1)**2+mid*mid))
                    central+=r*point-abs(r)*Q(2,PHASE)
                debit.append((far,max(Q(0),weight,central-lipschitz*(hi-lo)/2)))
            for width in (2,3,4,6,8,12,16):
                rem=total-sum(v for dx,v in debit if dx<=width)
                assert rem>=0
                item=summary.setdefault(str(width),[0,0,0,0])
                item[0]+=int(rem<full)
                item[1]+=int(rem<Q(1,2))
                item[2]=max(item[2],ceil(rem*10**6))
                item[3]+=int(rem<sign_census)
        out[str(len(aa))]=dict(twice_a=twice,single_cost_lower_e6=floor(full*10**6),
                               real_census_cost_lower_e6=floor(sign_census*10**6),widths=summary)
    return out


@lru_cache(maxsize=32768)
def cosine_address(n,t):
    with mp.context(precision=160,round=mp.RoundToNearest):
        return Q(dyadic(mp.cos(t*mp.log(mp.mpfr(n)))),PHASE)


def growing_totals():
    from signed_lobe_packet import pibox,B
    from math import prod
    pi0,pi1=(Q(v,B) for v in pibox())
    rows={}
    for exponent in (32,128,512):
        T=2**exponent
        results={}
        for q in (1,4,12):
            ell=log_center(Q(q*(10+T)))
            m=1
            while 2**m<ell:
                m+=1
            assert 2**(m-1)<ell-Q(2,PHASE)<ell+Q(2,PHASE)<2**m
            aa=range(8*m+1,9*m+1)
            weights=[Q(prod(v*v for v in aa),2*a*prod(v*v-a*a for v in aa if v!=a)) for a in aa]
            assert 0<sum(weights)<=sum(map(abs,weights))<=m*28**m
            total=[Q(0),Q(0)]
            for a,r in zip(aa,weights):
                c=Q(a)-Q(1,2)
                d2=((c+1)**2+T*T)*((c+2)**2+T*T)/((c-1)**2+T*T) if q==1 else (c+(1 if q==4 else 0))**2+T*T
                l=log_center(q*q*d2/(4*pi1*pi1))-Q(2,PHASE)
                u=log_center(q*q*d2/(4*pi0*pi0))+Q(2,PHASE)
                total[0]+=min(r*l,r*u)
                total[1]+=max(r*l,r*u)
            error=4*m*Q(28,256)**m
            results[str(q)]=dict(order=m,collar=18*m,total_e6=[floor((total[0]-error)*10**6),
                ceil((total[1]+error)*10**6)],absolute_euler_upper_e9=ceil(error*10**9))
        rows[str(exponent)]=results
    return rows


@lru_cache(maxsize=None)
def sech_euler_prefix():
    from tilted_zero_count import prime_addresses,chi
    rows=prime_addresses(16384)
    sums={q:[0]*201 for q in (1,4,12)}
    with mp.context(precision=160,round=mp.RoundToNearest):
        for n,p,k,*_ in rows:
            a=dyadic(4/mp.const_pi()*mp.log(mp.mpfr(p))*mp.sqrt(mp.mpfr(n))/(n*n+1))
            cosine=dyadic(mp.cos(mp.log(mp.mpfr(n))))
            weights={q:chi(q,p)**k*a for q in sums}
            prev,u=cosine,PHASE
            for j in range(201):
                for q,v in weights.items():
                    sums[q][j]+=v*u
                prev,u=u,2*cosine*u//PHASE-prev
    return sums


@lru_cache(maxsize=8192)
def sech_weight(d):
    with mp.context(precision=160,round=mp.RoundToNearest):
        x=mp.mpfr(d.numerator)/d.denominator
        return Q(dyadic(1/mp.cosh(mp.const_pi()*x/2)),PHASE)


def sech_census(q,roots):
    from signed_lobe_packet import pibox,B
    pi0,pi1=(Q(x,B) for x in pibox())
    sums=sech_euler_prefix()[q]
    data={}
    for t in range(201):
        x=Q(3,8)+Q(int(q==4),4)
        y=Q(t,4)
        shift=16
        a=x+shift
        re=(log_center(a*a+y*y)/2-a/(2*(a*a+y*y))
            -sum((x+j)/((x+j)**2+y*y) for j in range(shift)))
        er=1/(4*(a*a+y*y))
        lo=log_center(2*q/pi1)+re-er-Q(4,PHASE)
        hi=log_center(2*q/pi0)+re+er+Q(4,PHASE)
        candidates=[v/r for v in (lo,hi) for r in (pi0,pi1)]
        polar=Q(0)
        if q==1:
            with mp.context(precision=160,round=mp.RoundToNearest):
                phase=mp.const_pi()*t/2
                polar=Q(dyadic(mp.sqrt(mp.mpfr(2))*mp.cosh(phase)/(mp.sinh(phase)**2+mp.mpfr(1)/2)),PHASE)
        upper=max(candidates)+polar-Q(sums[t],PHASE**2)+Q(12,128)+Q(1,2**53)
        contributions=[]
        for a,b in roots:
            far=max(abs(t-a),abs(t-b))
            if far<=12:
                contributions.append((far,sech_weight(far)-Q(2,PHASE)))
        for width in (Q(1),Q(3,2),Q(2),Q(3),Q(4),Q(6),Q(12)):
            rem=upper-sum(v for d,v in contributions if d<=width)
            assert rem>=0
            agg=data.setdefault(str(width),[0,0,0])
            agg[0]+=int(rem<sech_weight(Q(1,2))-Q(2,PHASE))
            agg[1]+=int(rem<Q(1,2))
            agg[2]=max(agg[2],ceil(rem*10**6))
    return data


def local_census():
    from signed_lobe_packet import B,pibox
    from tilted_zero_count import theta_grid,wave_sum,chi,prime_addresses
    p0,p1=(Q(x,B) for x in pibox())
    prime_rows=prime_addresses(128)
    charts={}
    for q,raw in theta_grid().items():
        family={1:'xi',4:'chi4',12:'chi12'}[q]
        # A doubled Chebyshev index at half frequency reuses the certified cosine routine.
        padded=[0]*(2*len(raw)-1)
        padded[::2]=raw
        def sign(t):
            val=wave_sum(t/2,padded)
            return (val>B>>285)-(val<-(B>>285))
        occupied=[]
        left,side=Q(0),1
        for i in range(1,220*8+1):
            t=Q(i,8)
            current=sign(t)
            if current==0:
                continue
            if current!=side:
                lo,hi=left,t
                while hi-lo>Q(1,512):
                    mid=(lo+hi)/2
                    v=sign(mid)
                    if not v:
                        break
                    if v==side:
                        lo=mid
                    else:
                        hi=mid
                occupied.append((lo,hi))
            left,side=t,current
        all_roots=occupied+[(-b,-a) for a,b in occupied]
        by_width={}
        floor_full=log_center(Q(5))-Q(2,PHASE)
        floor_pair=floor_full+log_center(Q(37,17))-Q(2,PHASE)
        for center in range(201):
            t2=center**2
            denom=Q((9+t2)*(16+t2),1+t2) if q==1 else Q((9 if q==4 else 4)+t2)
            upper=log_center(q*q*denom/(4*p0*p0))
            lower=log_center(q*q*denom/(4*p1*p1))
            signal=Q(0)
            with mp.context(precision=160,round=mp.RoundToNearest):
                for n,prime,m,*_ in prime_rows:
                    co=Q(dyadic(mp.cos(center*mp.log(mp.mpfr(n)))),PHASE)
                    signal-=2*Q(chi(q,prime)**m*(n*n-1),m*n**4)*co
            upper+=signal+Q(2,128)+Q(16,PHASE)
            lower+=signal-Q(2,128)-Q(16,PHASE)
            assert upper>=lower
            contributions=[]
            for a,b in all_roots:
                far=max(abs(a-center),abs(b-center))
                if far<=32:
                    weight=log_center((49+4*far**2)/(9+4*far**2))-Q(2,PHASE)
                    contributions.append((far,weight))
            for width in (4,8,12,16,24,32):
                debit=sum(v for dx,v in contributions if dx<=width)
                remainder=upper-debit
                assert remainder>=0,(q,center,width)
                by_width.setdefault(width,[]).append((remainder,remainder<floor_full,remainder<floor_pair))
        data={}
        for width,rows in by_width.items():
            maxval,loc=max((v,i) for i,(v,*_) in enumerate(rows))
            data[str(width)]=dict(complete=sum(r[1] for r in rows),pair=sum(r[2] for r in rows),
                half=sum(r[0]<Q(1,2) for r in rows),max_upper_e6=ceil(maxval*10**6),at=loc)
        assert all(r[1] for r in by_width[32])
        end=Q(401,2)
        assert all(b<=end or a>=end for a,b in occupied)
        vals=[ceil(v[0]*10**6) for v in by_width[32]]
        last=by_width[32][-1][0]
        reach=Q(1,2)
        while True:
            dx=reach+Q(1,64)
            value=((Q(49,4)+dx*dx)*(9+dx*dx))/((Q(9,4)+dx*dx)*(4+dx*dx))
            if log_center(value)-Q(2,PHASE)<=last:
                break
            reach=dx
        charts[family]=dict(widths=data,charts=201,positive_simple=sum(b<=end for a,b in occupied),
                            signs_to_220=len(occupied),off_line_clear_through=str(200+reach),
                            all_shift_degree=floor((200+reach)**2),
                            positive_products=positive_products(q,all_roots,prime_rows,(p0,p1)),
                            sech=sech_census(q,all_roots),
                            worst_by_decade_e6=[max(vals[i:i+10]) for i in range(0,len(vals),10)])
    return charts


def main():
    cases = [(h,Q(t)) for h in (Q(1,2),Q(1,4),Q(1,8),Q(1,16)) for t in (0,1,4,8,16,32,64)]
    cases += [(Q(1,4),Q(j,4)) for j in range(1,25) if j%4 or j//4 not in (1,4)]
    cases = sorted(set(cases))
    result = {}
    for family,owners in (('xi',(2,3)),('chi4',(4,)),('chi12',(12,))):
        bankrows = {}
        for D in (1,6,30):
            bank = Bank(D,owners)
            gains = [bank.certificate(h,t) for h,t in cases]
            bankrows[str(D)] = dict(columns=len(bank.rows),gain_lower_e6=gains,
                passes=sum(grid_pass(Q(v,10**6)) for v in gains))
        result[family] = bankrows
    boundary=boundary_tests()
    resolved=resolve(cases,boundary)
    output = dict(cases=[[str(h),str(t)] for h,t in cases],families=result,
                  mpfr_bits=160,gram_bits=44,clip=CLIP,mellin_source_cut=CUT,
                  controls=arithmetic_controls(),boundary=boundary,resolvent=resolved,
                  local_census=local_census(),growing_totals=growing_totals())
    print(json.dumps(output,separators=(',',':'),sort_keys=True))


if __name__=='__main__':
    main()
