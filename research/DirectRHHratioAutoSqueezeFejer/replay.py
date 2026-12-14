"""Independent v3.46B replay. Run with Python 3 and g++/libquadmath, no survey inputs.

The Python controller generates the rational correction constants, tests the
packet scores, and serializes only integers, flags and rational pairs. The
inline arithmetic worker streams finite sums. No tables of zeros or primes.
"""
from collections import namedtuple
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
import hashlib
import json
import math
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
getcontext().prec = 44
SIGMAS = (501, 505, 510, 520, 550, 600)
HEIGHTS = ('gamma_1', 'gamma_10', 'gamma_100', 'gamma_7500', 't_15000', 't_25000')
NAMES = ('sharp', 'ratio')
WORKER = r"""
#include <quadmath.h>
#include <array>
#include <cfloat>
#include <cmath>
#include <complex>
#include <iomanip>
#include <iostream>
#include <vector>
#include <cassert>
#include <algorithm>
using namespace std;
using R = long double;
using C = complex<R>;
using Qr = __float128;
using Qc = __complex128;
constexpr R pi = 3.141592653589793238462643383279502884L;
constexpr int NS = 6;
const int sig[NS] = {501,505,510,520,550,600};
static_assert(LDBL_MANT_DIG >= 64);
struct Acc {
    C s{}, c{};
    void add(C a) { C y=a-c, z=s+y; c=(z-s)-y; s=z; }
};
void out(C a){cout << ' ' << a.real() << ' ' << a.imag();}
void quad(Qr r) {
    char b[80]; quadmath_snprintf(b,sizeof(b),"%.32Qe",r); cout << ' ' << b;
}
Qc qi(Qr x, Qr y){Qc z; __real__ z=x; __imag__ z=y; return z;}
C small(Qc z){return C(crealq(z),cimagq(z));}
Qr em[25];
Qc zeta(Qc s,int more=0){
    int n = int(fabsq(cimagq(s))*0.65Q)+80+more;
    Qc sum=0, rising=s/n;
    for (int i=n-1;i>0;--i) sum+=cexpq(-s*logq(i));
    Qc patch=n/(s-1)+0.5Q;
    for (int j=1;j<=24;++j) {
        patch+=em[j]*rising;
        rising*=((s+(2*j-1))/n)*((s+(2*j))/n);
    }
    return sum+cexpq(-s*logq(n))*patch;
}
// The real projection only locates brackets. The full complex residual
// is checked after refinement, with two truncations.
R locate(R t){
    R theta=t/2*(logl(t/(2*pi))-1)-pi/8+1/(48*t);
    int n=int(t)+50;
    C s(0.5L,t), sum=0;
    for(int k=1;k<n;k++) sum+=polar(1/sqrtl(k),-t*logl(k));
    C a=s/R(n), b=R(n)/(s-1.L)+.5L;
    for(int j=1;j<=10;j++){
        b+=R(em[j])*a;
        a*=((s+R(2*j-1))/R(n))*((s+R(2*j))/R(n));
    }
    return real(polar(1.L,theta)*(sum+polar(1/sqrtl(n),-t*logl(n))*b));
}
Qr crossing(R lo,R hi){
    R f=locate(lo);
    for(int j=0;j<32;j++){
        R mid=(lo+hi)/2;
        if(locate(mid)*f>0) lo=mid; else hi=mid;
    }
    Qr a=lo,b=hi;
    Qc old=zeta(qi(.5Q,a));
    for(int i=0;i<4;++i){
        Qc now=zeta(qi(.5Q,b));
        if(cabsq(now)<1.e-26Q) break;
        Qr next=b-crealq(now/(now-old))*(b-a);
        a=b; b=next; old=now;
    }
    assert(b>=lo && b<=hi);
    return b;
}
vector<Qr> heights(){
    vector<Qr> result;
    for(int track=0;track<=1;track++){
        R start=track?7500:12, step=track?.08L:.10L, last=locate(start);
        int goal=track?1:100, index=0;
        for(int i=1;i<2500 && index<goal;++i){
            R t=start+i*step, value=locate(t);
            if(value*last<0) {
                ++index;
                if(index==1||index==10||index==100) result.push_back(crossing(t-step,t));
            }
            last=value;
        }
        assert(index==goal);
    }
    result.push_back(15000); result.push_back(25000);
    return result;
}
// Generate only the square-horizon bank. Stream its Newton power pulses
// through 900-address waves. The terminal quotient is one or a prime.
// A zero height also enumerates the sources needed for the Weil sum.
int pulse(int p,int x){return x/p-(x-1)/p;}
struct Bank {
    static constexpr int width=900;
    vector<int> sources;
    vector<C> phase;
    Qr height;
    int u[width],sign[width];
    bool sf[width];
    C unit[width];
    C read(int p){
        if(p==1 || height==0) return C(1);
        if(p>=int(phase.size())) return small(cexpq(qi(0,-height*logq(p))));
        if(phase[p]==C(0)) phase[p]=small(cexpq(qi(0,-height*logq(p))));
        return phase[p];
    }
    Bank(int top,Qr height):phase(height==0?0:top/2+1),height(height){
        for(int p=2;p<=top/p;++p){
            bool clear=true;
            for(int d:sources){
                if(d>p/d) break;
                if(pulse(d,p)){clear=false;break;}
            }
            if(clear) sources.push_back(p);
        }
    }
    void wave(int L,int U){
        for(int x=L+1;x<=U;x++){
            int i=x-L-1;
            u[i]=x; sign[i]=1; sf[i]=true; unit[i]=1;
        }
        for(int p:sources){
            if(p>U/p) break;
            C root=read(p);
            for(long long power=p;power<=U;power*=p){
                for(int m=L/power+1;m<=U/power;m++){
                    int x=power*m,i=x-L-1;
                    assert(pulse(power,x) && pulse(p,u[i]));
                    u[i]/=p; sign[i]=-sign[i]; unit[i]*=root;
                    if(power!=p) sf[i]=false;
                }
            }
        }
        for(int i=0;i<U-L;i++) if(u[i]>1){
            assert(u[i]>U/u[i]);
            sign[i]=-sign[i];unit[i]*=read(u[i]);
        }
    }
};
vector<int> primeSources(int top){
    vector<int> result;
    Bank bank(top,0);
    for(int L=0;L<top;L+=Bank::width){
        int U=min(top,L+Bank::width);
        bank.wave(L,U);
        for(int x=L+1;x<=U;x++){
            if(x<2) continue;
            if(x<=U/x ? binary_search(bank.sources.begin(),bank.sources.end(),x) : bank.u[x-L-1]==x)
                result.push_back(x);
        }
    }
    return result;
}
R taper(int w,R t){
    // Complement coordinate t = (Xe-x)/(Xe-X0).
    R u=1-t, t2=t*t, u2=u*u;
    if(w==5) return t2*t*(1+3*u+6*u2);
    if(w==7) return t2*t2*(1+4*u+10*u2+20*u2*u);
    return t2*t2*t*(1+5*u+15*u2+35*u2*u+70*u2*u2);
}
struct Sums{
    Acc z, h1, h2;
    vector<Acc> tail;
};
void finite(int idx,Qr t){
    int k=int(ceilq(t/(2*acosq(-1)))), x0=k*(k+1), xe=x0+x0/2;
    int s=int(sqrtl(xe)), Q=xe/(s+1);
    vector<int> orders{5,9};
    if(idx<3) orders.push_back(7);
    Sums vals[3][NS];
    for(auto &row:vals) for(auto &a:row) a.tail.resize(Q+2);
    vector<array<C,NS>> head(Q+1);
    Bank bank(xe,t);
    vector<array<Acc,NS>> flat(Q+2);
    array<C,NS> f;
    for(int n=1;n<=xe;++n){
        int slot=(n-1)%Bank::width;
        if(!slot) bank.wave(n-1,min(xe,n-1+Bank::width));
        C unit=bank.unit[slot];
        R ln=logl(n);
        for(int i=0;i<NS;i++){
            f[i]=unit*expl((-R(sig[i])/1000)*ln);
            if(n<=Q) head[n][i]=bank.sf[slot]?f[i]:C(0);
        }
        for(int j=0;j<int(orders.size());j++){
            R w=n<=x0?1:taper(orders[j],R(xe-n)/(xe-x0));
            for(int i=0;i<NS;i++){
                Sums& a=vals[j][i]; C h=w*f[i];
                a.h1.add(h); a.h2.add(h*f[i]); a.z.add(R(bank.sign[slot])*h);
            }
        }
        if(n<=s || n>xe/2) continue;
        for(auto &v:f) v*=bank.sign[slot];
        // A single flat range 2..x0/n followed by the outward ramp.
        int top=x0/n;
        if(top>=2) for(int i=0;i<NS;i++) flat[top][i].add(f[i]);
        for(int q=max(2,top+1);q<=xe/n;q++)
            for(int j=0;j<int(orders.size());j++){
                R w=taper(orders[j],R(xe-q*n)/(xe-x0));
                for(int i=0;i<NS;i++) vals[j][i].tail[q].add(w*f[i]);
            }
    }
    for(int i=0;i<NS;i++){
        Acc common;
        for(int q=Q;q>=2;--q) {
            common.add(flat[q][i].s);
            for(int j=0;j<int(orders.size());j++) vals[j][i].tail[q].add(common.s);
        }
        cout<<"grid "<<idx<<' '<<sig[i]<<' '<<x0<<' '<<xe<<' '<<s<<' '<<Q<<'\n';
        for(int j=0;j<int(orders.size());j++){
            Sums& a=vals[j][i];
            cout<<"sum "<<orders[j]; out(a.z.s);out(a.h1.s);out(a.h2.s);cout<<'\n';
        }
        for(int q=1;q<=Q;++q){
            cout<<"row "<<q; out(head[q][i]);
            for(int j=0;j<int(orders.size());j++) out(vals[j][i].tail[q].s);
            cout<<'\n';
        }
        // Only the verification stage gets this reference.
        Qc z=qi(sig[i]/1000.Q,t);
        cout<<"ref";
        for(int j=1;j<=2;j++){
            Qc a=zeta(j*z), b=zeta(j*z,113);
            quad(crealq(a));quad(cimagq(a));quad(cabsq(a-b));
        }
        cout<<'\n';
    }
}

// Integrate each linear piece of the physical dipole, including both
// halves of its positive-axis side lobe, with two different panel grids.
struct Gauss {
    R x[6],w[6];
    Gauss(){
        for(int j=0;j<6;j++){
            R t=cosl(pi*(j+.75L)/12.5L), d=0;
            for(int i=0;i<10;i++){
                R a=1,b=t;
                for(int k=2;k<=12;k++){
                    R c=((2*k-1)*t*b-(k-1)*a)/k;a=b;b=c;
                }
                d=12*(t*b-a)/(t*t-1); t-=b/d;
            }
            x[j]=t; w[j]=2/((1-t*t)*d*d);
        }
    }
    template<class Fun> R integrate(Fun f,R a,R b,R freq,int refine) const {
        int n=refine*max(18,int(ceill(freq*(b-a)/pi)));
        R dx=(b-a)/(2*n), sum=0, err=0;
        for(int i=0;i<n;i++){
            R m=a+(2*i+1)*dx;
            for(int j=0;j<6;j++) {
                R u=dx*x[j], term=dx*w[j]*(f(m-u)+f(m+u))-err;
                R z=sum+term;err=(z-sum)-term;sum=z;
            }
        }
        return sum;
    }
};
void dipole(int i, R t,int H,int div,const vector<int>& primes){
    static const Gauss gauss;
    constexpr R eg=.57721566490153286060651209008240243L;
    R L=logl(H),h=L/div,A=L-h;
    auto lap=[&](C z) {
        C u=z*h/2.L, a=z*A/2.L;
        C sc=abs(u)==0?C(1):sinh(u)/u;
        C b=sc*sinh(a);
        return -4.L*h*b*b;
    };
    auto arch=[&](int refine){
        auto mid=[&](R y){
            R num=expm1l(-2*y)-expm1l(-y/2);
            R si=sinl(t*y/2);
            return 4*(num+expl(-y/2)*(y/h+(1-y/h)*2*si*si))/(-expm1l(-2*y));
        };
        auto side=[&](R y){
            return 2*(1-fabsl(y-A)/h)*cosl(t*y)*expl(-y/2)/(-expm1l(-2*y));
        };
        return -2*(eg+logl(pi)+logl(-expm1l(-2*h)))+
            gauss.integrate(mid,0,h,t,refine)+gauss.integrate(side,A-h,A,t,refine)
            +gauss.integrate(side,A,A+h,t,refine);
    };
    R ar=arch(2), diff=fabsl(ar-arch(1)), pole=2*real(lap(C(.5L,t)));
    auto tent=[&](R y){return max(0.L,1-fabsl(y)/h);};
    R ph=0,err=0;
    int marks=0;
    for(int p:primes){
        if(p>H) break;
        for(long long n=p;n<=H;n*=p){
            R y=logl(n), g=2*tent(y)-tent(y-A)-tent(y+A);
            if(n==H) g=0;
            if(!g) continue;
            ++marks;
            R term=2*logl(p)*g*cosl(t*y)/sqrtl(n)-err;
            R z=ph+term;err=(z-ph)-term;ph=z;
        }
    }
    R score=pole+ar-ph;
    auto eval=[&](R delta){return score+2*real(lap(C(delta))+lap(C(delta,2*t)));};
    R a=0,b=.5L;
    bool hit=eval(b)<0;
    if(hit) for(int k=0;k<62;k++){
        R m=(a+b)/2;
        if(eval(m)<0)b=m;else a=m;
    }
    cout<<"dipole "<<i<<' '<<H<<' '<<div<<' '<<marks<<' '<<pole<<' '<<ar<<' '<<ph
        <<' '<<diff<<' '<<b<<' '<<hit<<'\n';
}
int main(){
    cout<<scientific<<setprecision(20);
    for(int j=1;j<=24;j++) {
        string a,b;cin>>a>>b;
        em[j]=strtoflt128(a.c_str(),nullptr)/strtoflt128(b.c_str(),nullptr);
    }
    auto t=heights();
    auto primes=primeSources(510510);
    for(int j=0;j<6;j++){
        cout<<"height "<<j; quad(t[j]);
        if(j<4) quad(cabsq(zeta(qi(0.5Q,t[j]),113)));
        cout<<'\n';
        if(j<4) for(int H:{210,2310,30030,510510}) for(int d:{3,20})
            dipole(j,t[j],H,d,primes);
        finite(j,t[j]);
        cout.flush();
    }
}
"""


def worker(tmp):
    # x/(exp x - 1) coefficients through degree 48.
    coeff = [F(1)]
    for i in range(1, 49):
        coeff.append(-sum(a / math.factorial(i + 1 - j) for j, a in enumerate(coeff)))
    assert coeff[2:6] == [F(1, 12), 0, F(-1, 720), 0]
    inp = ''.join(f'{a.numerator} {a.denominator}\n' for a in coeff[2::2])
    env = dict(os.environ, TMPDIR=str(tmp), LC_ALL='C')
    exe = tmp / 'finite'
    subprocess.run(['g++', '-std=gnu++17', '-O3', '-fno-fast-math', '-ffp-contract=off',
                    '-Wall', '-Wextra', '-Werror', '-x', 'c++', '-', '-lquadmath', '-o', exe],
                   input=WORKER, text=True, check=True, cwd=tmp, env=env)
    with (tmp / 'stream').open('w') as out:
        subprocess.run([exe], input=inp, text=True, check=True, cwd=tmp, env=env, stdout=out)
    return tmp / 'stream'


class Pair(namedtuple('Pair', 're im')):
    def __add__(self, b):
        return Pair(self.re + b.re, self.im + b.im)

    def __sub__(self, b):
        return Pair(self.re - b.re, self.im - b.im)

    def __mul__(self, b):
        if isinstance(b, Pair):
            return Pair(self.re*b.re - self.im*b.im, self.im*b.re + self.re*b.im)
        return Pair(self.re*b, self.im*b)

    def sq(self):
        return self.re*self.re + self.im*self.im

    def __abs__(self):
        return self.sq().sqrt()

    def __truediv__(self, b):
        return self * Pair(b.re, -b.im) * (D(1)/b.sq())


ZERO = Pair(D(0), D(0))
TOL = D('1e-32')


def pair(seq, j):
    return Pair(D(seq[j]), D(seq[j+1]))


def factorial_marks(Q):
    n, k = 2, 2
    while n < Q:
        yield n
        k += 1
        n *= k


def suffix(H, tail):
    Q = len(H)-1
    v = [ZERO]*(Q+1)
    for q in range(Q-1, 1, -1):
        v[q] = v[q+1] + (H[Q] - H[q]) * (tail[q] - tail[q+1])
    return v


def select(product, v):
    """No reference values here. Compare with both moving packet partitions."""
    Q = len(v)-1
    scores = {q: abs(product-v[q])-abs(v[q]) for q in range(Q-1, 1, -1)}
    best = max(scores, key=scores.get)
    for marks in (set(factorial_marks(Q)), set(range(900, Q, 900))):
        right, fixed, last = Q, D(0), None
        for q, score in scores.items():
            total = fixed + abs(v[q]-v[right])
            multi = abs(product-v[q])-total
            limit = scores[last] if last else score
            assert -TOL <= total-abs(v[q])
            assert multi <= limit+TOL and multi <= score+TOL
            if q in marks:
                if last is None:
                    last = q
                right, fixed = q, total
    return best, scores[best]


def sign_test(a, v):
    x = (a-v).sq()-v.sq()
    y = a.sq()-2*(v.re*a.re+v.im*a.im)
    assert abs(x-y) < TOL and abs(y) > TOL
    assert (abs(a-v) > abs(v)) == (y > 0)


def pulse(d, x):
    return x//d-(x-1)//d


def gem04(X, H, tail, v, a, cut):
    Q = len(H)-1
    if not 2 <= cut < Q:
        return None
    knots = [cut] + [q for q in factorial_marks(Q) if q > cut] + [Q]
    T = D(0)
    terms = []
    for l, r in zip(knots, knots[1:]):
        macro = tail[l]-tail[r]
        inner = sum(((H[l-1]-H[q])*(tail[q]-tail[q+1]) for q in range(l,r)), ZERO)
        assert abs(v[l]-v[r] - ((H[Q]-H[l-1])*macro+inner)) < TOL
        T += abs(v[l]-v[r])
        terms.append((l, abs(macro), abs(inner)))
    lhs = abs(a-v[cut])
    report = {'cut': cut, 'knots': knots, 'joint': lhs, 'packet_norm': T, 'coherent': lhs > T}
    for name, W in (('horizon',X), ('fixed',900)):
        total, saw = D(0), D(0)
        pulses, residual, cap = ZERO, ZERO, D(0)
        d = Q
        for l, jump, inside in reversed(terms):
            while d >= l:
                amp = H[d]-H[d-1]
                # d*floor(W/d) times the squarefree weight at d.
                count, rem = divmod(W,d)
                pulses += amp*(d*count)
                residual += amp*rem
                if not pulse(d,W):
                    cap += abs(amp)*(d-1)
                assert rem == W-d*count and (rem == 0) == bool(pulse(d,W))
                d -= 1
            assert abs(pulses+residual - (H[Q]-H[l-1])*W) < TOL
            assert abs(residual) <= cap+TOL
            total += jump*(abs(pulses)+cap)/W + inside
            saw += jump*cap/W
        assert total+TOL >= T
        report[name] = {'total': total, 'saw_cap': saw, 'pass': lhs > total}
    return report


def process_grid(grid, data, heads, tails, reference):
    idx, sig, X, Xe, S, Q = grid
    assert S == math.isqrt(Xe) and Q == Xe//(S+1)
    H = [ZERO]
    for h in heads[1:]:
        H.append(H[-1]+h)
    Z, h1, h2 = data[9]
    v = suffix(H,tails[9])
    proxies = dict(zip(NAMES, (H[Q],h1/h2)))
    cuts = {label: select(Z*h,v) for label,h in proxies.items()}
    # Verification only. The selected proxy and cut are already fixed.
    s1, s2 = pair(reference,0), pair(reference,3)
    delta = max(D(reference[2]), D(reference[5]))
    assert delta < D('1e-23')
    target = s1/s2
    result = {'height': HEIGHTS[idx], 'sigma': F(sig,1000), 'X0': X, 'Xe': Xe,
              'S': S, 'Q': Q, 'reference_dilation_error': delta,
              'observed_ratio_errors': {str(w): abs(target-n/d) for w,(_,n,d) in data.items()}}
    for q in range(2,Q):
        sign_test(Z*target,v[q])
    for label, proxy in proxies.items():
        q, margin = cuts[label]
        eps = abs(target-proxy)
        raw, strict = margin-abs(Z)*eps, margin-2*abs(Z)*eps
        assert raw <= abs(Z*target)+TOL and min(abs(raw),abs(strict)) > D('1e-15')
        assert abs((Z*target-v[q])-(Z*proxy-v[q]+Z*(target-proxy))) < TOL
        ceiling = abs(proxy)-2*eps
        assert strict <= abs(Z)*ceiling+TOL
        assert raw <= 0 or target.sq() < 2*(proxy.re*target.re+proxy.im*target.im)
        result[label] = {'q0':q,'free_score':margin,'observed_error':eps,
                         'twice_error_headroom':ceiling,
                         'one_margin':raw,'twice_margin':strict,'one':raw>0,'twice':strict>0}
    e1,e2 = abs(s1-h1),abs(s2-h2)
    assert e2 < abs(h2)
    propagated = (e1+abs(proxies['ratio'])*e2)/(abs(h2)-e2)
    assert abs(target-proxies['ratio']) <= propagated+TOL
    result['observed_component_budget'] = {
        'eps1':e1,'eps2':e2,'denominator_floor':abs(h2)-e2,'ratio_error':propagated,
        'one':cuts['ratio'][1] > abs(Z)*propagated,
        'twice':cuts['ratio'][1] > 2*abs(Z)*propagated}
    a = data[5][0]*target
    s5 = suffix(H,tails[5])
    result['gem04'] = {lab:gem04(X,H,tails[5],s5,a,q0)
                       for lab,q0 in (('quarter',Q//4),('900',900))}
    return result


def evaluate(lines):
    cells, heights, dipoles = [], {}, {}
    for line in lines:
        kind,*v = line.split()
        if kind=='height':
            idx = int(v[0])
            heights[HEIGHTS[idx]] = {'t': D(v[1])}
            if idx < 4:
                heights[HEIGHTS[idx]]['critical_residual'] = D(v[2])
                assert D(v[2]) < D('1e-23')
        elif kind=='dipole':
            i,H,k,count = map(int,v[:4])
            pole,arch,ph,diff,delta = map(D,v[4:9])
            assert diff < D('1e-12') and pole+arch-ph > 0
            row = {'pole':pole,'arch':arch,'P_H':ph,'power_terms':count,
                   'quadrature_change':diff,'online':pole+arch-ph,'omitting_PH':pole+arch,
                   'delta':delta,'crossing':bool(int(v[9]))}
            dipoles.setdefault(HEIGHTS[i],{}).setdefault(str(H),{})[str(k)] = row
        elif kind=='grid':
            grid = tuple(map(int,v))
            data,heads,tails = {},[ZERO],{}
        elif kind=='sum':
            order = int(v[0])
            data[order] = tuple(pair(v,j) for j in (1,3,5))
            tails[order] = [ZERO]
        elif kind=='row':
            assert int(v[0]) == len(heads)
            heads.append(pair(v,1))
            for j,w in enumerate(data):
                tails[w].append(pair(v,3+2*j))
        else:
            assert kind=='ref' and len(heads) == grid[-1]+1
            row=process_grid(grid,data,heads,tails,v)
            if grid[0] < 3:
                row['decimal_drift'] = direct_check(heights[HEIGHTS[grid[0]]]['t'], D(grid[1])/1000,
                    grid[3],grid[4],data,heads,tails,taper_polynomials()[0])
            cells.append(row)
    return cells, heights, dipoles


def digits(d, W):
    # Translate the boundary to a nonzero wave. Verify the lifted
    # remainder and pulse identity for the full arbitrary-start rule.
    L, U = 900+37, 900+37+W
    for p in (2,3,5):
        for x in (L,U):
            a,r = divmod(x,d)
            assert divmod(x,p*d)[1] == r+d*divmod(a,p)[1]
        diff = (U//(d*p)-L//(d*p))*d*p-W
        assert abs(diff) < d*p
        assert diff == divmod(L,d*p)[1]-divmod(U,d*p)[1]
    return 6


def taper_polynomials():
    # Integrate -c*u^m*(1-u)^m term by term over the unit interval.
    kernels, jumps = {}, []
    for m in (2,3,4):
        c = F(math.factorial(2*m+1), math.factorial(m)*math.factorial(m))
        terms = [F(1)]+[F(0)]*m
        for j in range(m+1):
            terms.append(c * (1 if j&1 else -1)*math.comb(m,j)/(m+1+j))
        assert sum(terms)==0
        jumps.append(terms[m+1]*math.factorial(m+1))
        kernels[2*m+1] = terms
    assert jumps == [-60,-840,-15120]
    return kernels,[abs(b/a) for a,b in zip(jumps,jumps[1:])]


def direct_check(t,sigma,xe,S,grid,heads,tails,weights):
    # Independent Decimal sums on the first three heights. No phase cache,
    # quotient reuse or C++ taper evaluation in these direct sums.
    pi = D('3.1415926535897932384626433832795028841971693993751')
    X = xe*2//3
    vals, signs = [ZERO], [0]
    for n in range(1,xe+1):
        ln = D(n).ln()
        theta = (-t*ln).remainder_near(2*pi)
        y = Pair(D(1),D(0))
        for k in range(65,0,-1):
            y = Pair(1-y.im*theta/k,y.re*theta/k)
        vals.append(y*(-sigma*ln).exp())
        rem, sign, squarefree = n,1,True
        for p in range(2,math.isqrt(n)+1):
            if p*p > rem:
                break
            if pulse(p,rem):
                rem //= p
                sign = -sign
                while pulse(p,rem):
                    rem //= p
                    sign, squarefree = -sign, False
        signs.append(-sign if rem>1 else sign)
        if n < len(heads):
            assert abs(heads[n]-(vals[n] if squarefree else ZERO)) < D('1e-16')
    drift = D(0)
    for w,coeff in weights.items():
        wt = [D(1)]*(X+1)
        for m in range(X+1,xe+1):
            x, val = F(m-X,xe-X), F(0)
            for c in reversed(coeff):
                val=val*x+c
            wt.append(D(val.numerator)/val.denominator)
        t1=t2=z=ZERO
        for n in range(1,xe+1):
            term = vals[n]*wt[n]
            t1 += term
            t2 += term*vals[n]
            z += term*signs[n]
        drift=max(drift,*(abs(u-v) for u,v in zip((z,t1,t2),grid[w])))
        for q in range(2,len(heads)):
            expected=sum((vals[n]*(signs[n]*wt[q*n]) for n in range(S+1,xe//q+1)),ZERO)
            drift=max(drift,abs(expected-tails[w][q]))
    assert drift < D('1e-15'), drift
    return drift


def summary(cells, heights, dipoles):
    assert [(c['height'], c['sigma']) for c in cells] == [
        (h,F(sig,1000)) for h in HEIGHTS for sig in SIGMAS]
    count = {lab:[sum(c[lab][k] for c in cells) for k in ('one','twice')]
             for lab in (*NAMES, 'observed_component_budget')}
    assert count['sharp']==[29,8] and count['ratio']==[32,29]
    assert all(c['ratio'][k]==c['observed_component_budget'][k]
               for c in cells for k in ('one','twice'))
    missed = [[c['height'],c['sigma']] for c in cells if not c['ratio']['twice']]
    rule_out = {lab:sum(c[lab]['twice_error_headroom'] <= 0 for c in cells) for lab in NAMES}
    gem, lifted = {},0
    for label, exp in [('quarter',[30,17,9,0]),('900',[18,18,17,6])]:
        data = [c['gem04'][label] for c in cells if c['gem04'][label]]
        obs = [len(data),sum(x['coherent'] for x in data),
               sum(x['horizon']['pass'] for x in data),sum(x['fixed']['pass'] for x in data)]
        assert obs==exp
        gem[label] = dict(zip(('eligible','coherent','horizon','fixed'),obs))
        for w in ('fixed','horizon'):
            gem[label][w+'_peak_saw'] = max(x[w]['saw_cap'] for x in data)
    for c in cells[::6]:
        for d in range(1,c['Q']+1):
            for W in (900,c['X0']):
                lifted += digits(d,W)
    paired = [v for d in dipoles.values() for v in d.values()]
    crossings = [x for x in paired if x['3']['crossing']]
    both = [x for x in crossings if x['20']['crossing']]
    assert len(paired)==16 and len(crossings)==15 and len(both)==14
    assert all(x['3']['delta'] < x['20']['delta'] for x in crossings)
    assert all(x['3']['delta']==x['20']['delta']==D('0.5') for x in paired if x not in crossings)
    observed = [p['20']['delta']/p['3']['delta'] for p in both]
    fail = dipoles['gamma_1']['510510']['20']
    assert D('-24.610') < fail['omitting_PH'] < D('-24.608') and fail['online']>0
    leverage=F(4,27)/(F(1,20)*F(19,20)*F(19,20))
    assert leverage==F(32000,9747)
    weights, ratios = taper_polynomials()
    assert ratios == [14,18] and heights['gamma_1']['t']/2 < ratios[0]
    assert all(c['observed_ratio_errors']['5']<c['observed_ratio_errors']['7']<
               c['observed_ratio_errors']['9'] for c in cells[:6])
    return {
        'mission':'P5-RH-V346B-HRATIO-AUTOSQUEEZE-FEJER',
        'all_checks_ok':True,
        'scope':'Finite numerical diagnostics. Rational encodings of numerical readings are not interval bounds.',
        'native_operator_receipts':{
            'bPulse_address_reconstruction':max(c['Xe'] for c in cells),
            'lifted_remainder_eq':lifted,
            'headFreeGen_finite_cuts':2*sum(c['Q']-2 for c in cells),
            'mabs_single_packet_pos_iff':sum(c['Q']-2 for c in cells),
            'gem04_packet_suffix':2*sum(len(v['knots'])-1 for c in cells for v in c['gem04'].values() if v),
            'comparison_decimal_cells':sum('decimal_drift' in c for c in cells),
            'dipole_prime_power_terms':sum(x[k]['power_terms'] for x in paired for k in ('3','20'))},
        'heights':heights,'grid':cells,
        'summary':{'cells':len(cells),'one_then_twice_passes':count,'ratio_twice_misses':missed,
                   'cuts_ruled_out_by_twice_error':rule_out,'taper_coefficients':weights,'jump_ratios':ratios,'gem04':gem,
                   'leverage_gain':leverage,'delta_both_cross':len(both),
                   'delta_wide_only':len(crossings)-len(both),'delta_both_clipped':len(paired)-len(crossings),
                   'delta_strict_reductions':len(crossings),'observed_reduction_range':[min(observed),max(observed)]},
        'dipoles':dipoles}


def encode(value):
    if isinstance(value,(D,F)):
        f=F(value)
        return [f.numerator,f.denominator]
    raise TypeError(type(value))


def main():
    if not __debug__:
        raise RuntimeError('Assertions required')
    scratch=ROOT/'.work'
    scratch.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=scratch) as tmp:
        stream=worker(Path(tmp))
        with stream.open() as f:
            receipt=summary(*evaluate(f))
        receipt['arithmetic_stream_sha256']=hashlib.sha256(stream.read_bytes()).hexdigest()
        print(json.dumps(receipt, default=encode, sort_keys=True, indent=2))


if __name__=='__main__':
    main()
