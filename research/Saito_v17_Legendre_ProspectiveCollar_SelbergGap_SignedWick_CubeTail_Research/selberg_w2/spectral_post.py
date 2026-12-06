"""Retrospective native matrix with 160-bit directed logs and exact GMP inertia certification."""
import argparse, subprocess, tempfile
from pathlib import Path
import numpy as np
from scipy.linalg import eigh,solve
from spectral_forecast import *
from exact import *

class Inertia:
    def __init__(self):
        self.tmp=tempfile.TemporaryDirectory()
        bin=Path(self.tmp.name)/'definite'
        subprocess.run(['g++','-O3','-std=c++17',str(Path(__file__).with_name('posdef.cpp')),'-lgmpxx','-lgmp','-o',str(bin)],check=True)
        self.proc=subprocess.Popen([str(bin)],text=True,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
    def __call__(self,mat):
        self.proc.stdin.write(str(len(mat))+'\n')
        self.proc.stdin.write(' '.join(str(row[j]) for i,row in enumerate(mat) for j in range(i+1))+'\n')
        self.proc.stdin.flush()
        return self.proc.stdout.readline().strip()=='1'
    def close(self):
        self.proc.stdin.close();self.proc.wait();self.tmp.cleanup()

def shell(n):
    q=2*n;l=n*n;u=l+q
    rem=list(range(l+1,u+1));head=[1]*q
    for p in primes(n):
        for a in range((-l-1)%p,q,p):
            while rem[a]%p==0:
                rem[a]//=p
                head[a]*=p
    return rem,head

def bil(x,A,y):
    return sum(xi*sum(v*yj for v,yj in zip(row,y)) for xi,row in zip(x,A))

def floattable(x):
    return np.array([[v/S for v in row] for row in x])
def diff(x,y):
    return [[i-j for i,j in zip(a,b)] for a,b in zip(x,y)]
def vec(v):
    out=[F(float(x)) for x in v];den=max(a.denominator for a in out)
    return [int(t*den) for t in out],den

def spectral(n,b,bank,v,s,spd):
    l=n*n;q=2*n;rem,head=bank
    es,glo,ghi=gram_cap(n,b,None,v)
    k=len(es);bl=[[0]*k for _ in es];bh=[[0]*k for _ in es]
    ps=0;R=0
    for a,(left,h) in enumerate(zip(rem,head)):
        m=l+1+a
        if gcd(m,b)!=1:continue
        if left==m:ps+=1
        # Every accepted charge refers to the true head and never enters a forecast.
        lo=ln(l)[0]-ln(h)[1];hi=ln(l)[1]-ln(h)[0]
        ix=[j for j,e in enumerate(es) if h%e==0]
        for i in ix:
            for j in ix:bl[i][j]+=lo;bh[i][j]+=hi
    assert spd(glo)
    bg=diff(bl,ghi);bgH=diff(bh,glo)
    subneg=[[-v for v in r[1:]] for r in bgH[1:]]
    assert spd(subneg),(n,b,'submatrix is not certified strictly negative')
    ff=floattable(bl);gg=floattable(glo)
    vals,vs=eigh(ff,gg,check_finite=True)
    best,den=vec(vs[:,-1]/vs[0,-1]);assert best[0]==den
    lower=F(bil(best,bl,best),bil(best,ghi,best));lt=ticks(lower);ut=lt+1
    def ratio_test(u):return spd([[u*g-T*x for g,x in zip(gr,br)] for gr,br in zip(glo,bh)])
    while not ratio_test(ut):ut=lt+2*(ut-lt)
    mvec,_=vec([1.,*solve(-floattable(bg)[1:,1:],floattable(bg)[1:,0],assume_a='pos')])
    mlo=F(bil(mvec,bg,mvec),S*mvec[0]**2);mt=ticks(mlo);mu=mt+1
    def margin_test(u):
        mat=[[-T*x for x in row] for row in bgH];mat[0][0]+=u*S
        return spd(mat)
    while not margin_test(mu):mu=mt+2*(mu-mt)
    # Exact directed normalization by H_target (preflight's actual convention) and
    # a separate supported H_S attached to the standard coefficient vector.
    gb=F(bil(best,glo,best),S*best[0]**2);gt=F(bil(best,ghi,best),S*best[0]**2)
    bstd=fit(isqrt(q//b),b);st=[bstd[1].get(e,0) for e in es]
    stdlo=F(bil(st,bl,st),bil(st,ghi,st));stdhi=F(bil(st,bh,st),bil(st,glo,st))
    hl=F(ps*ln(l)[0],S);hu=F(ps*ln(l)[1],S)
    margin_bottom=min(F(mt,T)/hl,F(mt,T)/hu);margin_top=max(F(mu,T)/hl,F(mu,T)/hu)
    # H_S(λ) on mixed arms equals sum_{2≤d≤N,(d,b)=1}(2N/d) amplitude(d)^2.
    sums=[]
    for d in range(2,n+1):
        if gcd(d,b)==1:
            aa=sum(best[i] for i,e in enumerate(es) if d%e==0)
            sums.append(F(q*aa*aa,d))
    while len(sums)>1:sums=[sums[j]+sums[j+1] for j in range(0,len(sums)-1,2)]+(sums[-1:] if len(sums)%2 else [])
    hs=sums[0]/(best[0]**2)
    return {'N':n,'base':b,'dimension':k,'evidence_class':'RETROSPECTIVE_CONTROL','divisors':list(es),
            'rho_max_ticks_2^-66':[str(lt),str(ut)],'upper_G_minus_B_positive_definite':True,
            'negative_submatrix_strictly_certified':True,'margin_lambda1_one_ticks_2^-66':[str(mt),str(mu)],
            'margin_over_target_log_mass_ticks_2^-66':[str(ticks(margin_bottom)),str(-ticks(-margin_top))],
            'harmonic_std_B_over_G_ticks_2^-66':[str(ticks(stdlo)),str(-ticks(-stdhi))],
            'near_optimal_vector_G_over_H_S_ticks_2^-66':[str(ticks(gb/hs)),str(-ticks(-gt/hs))],
            'near_optimal_vector_G_over_prime_log_mass_ticks_2^-66':[str(ticks(gb/hu)),str(-ticks(-gt/hl))],
            'G_over_H_interpretation':'witness vector realizing the certified Rayleigh lower, not an interval bound for every exact optimizer',
            'rho_witness':[str(t) for t in best],'margin_witness':[str(t) for t in mvec],
            'cap_d_max_raw_period':s.max_period,'physical_prime_count':ps,'post_opening':True}
def main():
    p=argparse.ArgumentParser();p.add_argument('n',nargs='*',type=int,default=[128,256,512,1024,2048,4096,8192]);a=p.parse_args()
    spd=Inertia()
    try:
        allrows=[]
        for n in a.n:
            bank=shell(n);v,s=caps(n)
            for b in [1,2,6,30]:
                rr=spectral(n,b,bank,v,s,spd)
                print(n,b,[int(u)/T for u in rr['rho_max_ticks_2^-66']],rr['negative_submatrix_strictly_certified'],flush=True)
                allrows.append(rr)
        suffix='' if len(a.n)==7 else '_'+'_'.join(map(str,a.n))
        dump(ROOT/'receipts'/f'selberg_spectral{suffix}.json',{'evidence_class':'RETROSPECTIVE_CONTROL','rows':allrows})
    finally:spd.close()
if __name__=='__main__':main()
