"""Finite-dimensional GRH34 diagnostic at multiprecision; the infinite tail uses an analytic majorant."""
from common15 import *
import mpmath as mp
from functools import lru_cache
@lru_cache(None)
def arch_density(twice_center):
    # alpha=1/2. Split the Gaussian integrals and retain a quantitative quadrature check.
    center=mp.mpf(twice_center)/2
    f=lambda x:mp.exp(-x*x)*mp.re(mp.digamma(mp.mpf(1)/4+mp.j*(center+x)/2))
    return mp.quad(f,[-15,-6,-2,0,2,6,15])
def run():
    from probe_grh34_s3_weil_toeplitz_all_dim import sieve_prime_powers
    dec=lambda x:mp.nstr(x,52)
    rows=[];ps=sieve_prime_powers(27720)
    for B in (5,7,11):
        anchor=math.lcm(*range(1,B+1))
        for N in (2,4):
            for t0,dt in ((1000,2),(0,2),(100,2),(1000,.5)):
                dt=mp.mpf(dt);ts=[t0+j*dt for j in range(N)];alpha=mp.mpf('.5');pref=2*mp.sqrt(mp.pi)
                def damp(j,k):return mp.exp(-(ts[j]-ts[k])**2/4)
                M=mp.matrix(N)
                for j in range(N):
                    for k in range(j,N):
                        d=damp(j,k);x,y=ts[j],ts[k]
                        pole=sum(mp.re(mp.exp(((v-mp.j*x)**2+(v-mp.j*y)**2)/2)) for v in [alpha,-alpha])
                        M[j,k]=M[k,j]=d*(arch_density(x+y)-mp.sqrt(mp.pi)*mp.log(mp.pi))+2*mp.pi*pole
                norm=max(sum(damp(j,k) for k in range(N)) for j in range(N))
                def bound(H):
                    u=mp.log(H);return (mp.log(4)+4)*pref*norm*(1+1/(alpha*u-alpha))*mp.sqrt(H)*mp.exp(-alpha*u*u/2)
                for H in (B,anchor):
                    cut=[(p,e,mp.log(n),pref*mp.exp(-mp.log(n)**2/4)*mp.log(p)/mp.sqrt(n)) for n,p,e,_,_ in ps if n<=H]
                    weights={e:[mp.fsum(v*mp.cos((t0+dt*j/2)*u) for _,d,u,v in cut if d==e) for j in range(2*N-1)] for e in sorted(set(row[1] for row in cut))}
                    def prime_mat(coefficient):
                        return mp.matrix([[damp(j,k)*sum(coefficient(e)*w[j+k] for e,w in weights.items()) for k in range(N)] for j in range(N)])
                    full=prime_mat(lambda e:1);lm=mp.eigsy(M-full,eigvals_only=True)[0]
                    for k in (2,3):
                        a=prime_mat(lambda e:1-k*(e%k==0));b=prime_mat(lambda e:k*(e%k==0))
                        err=mp.mnorm(full-a-b)
                        assert err<mp.mpf('1e-58')
                        rows.append(dict(B=B,lcm=anchor,cut=H,N=N,k=k,t0=t0,dt=dec(dt),lambda_min=dec(lm),C_tail=dec(bound(H)),
                           margin=dec(lm-bound(H)),kfree_only_eigen=dec(mp.eigsy(M-a,eigvals_only=True)[0]),recombine_residual=dec(err)))
    return rows
