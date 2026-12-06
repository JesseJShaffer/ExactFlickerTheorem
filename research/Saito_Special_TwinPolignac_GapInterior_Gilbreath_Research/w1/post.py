"""Physical two-arm census, independent checks and exact directed generalized eigenvalue certificates."""
from support import *
from hashlib import sha256
from tempfile import TemporaryDirectory
import subprocess
import numpy as np
from scipy.linalg import eigh
S=1<<96
def upper_ticks(a,b):
    return [lo66(a),hi66(b)]
def matadd(A,B):return [[a+b for a,b in zip(r,s)] for r,s in zip(A,B)]
def view(A,n):return [r[:n] for r in A[:n]]
def quad(A,x):
    return sum(v*sum(z*w for z,w in zip(row,x)) for v,row in zip(x,A))
def test_pd(A):
    # Approximate Schur complement from below in Loewner order. Subtract m I
    # after elementwise downward rounding; row sums of the error are at most m.
    a=[r[:] for r in A];n=len(a)
    for k in range(n):
        pivot=a[k][k]
        if pivot<=0:return False
        m=n-k-1
        for i in range(k+1,n):
            for j in range(i,n):
                a[i][j]+=(-a[k][i]*a[k][j])//pivot
            a[i][i]-=m
    return True
def certify(bl,bh,gl,gh):
    # All four bounds are Gram bounds from each atom's outward log interval.
    B=np.asarray(bl,dtype=float);G=np.asarray(gl,dtype=float)
    _,vectors=eigh(B,G,subset_by_index=[len(B)-1,len(B)-1]);x=vectors[:,-1];x=x/max(abs(x))
    v=[int(round(a*2**60)) for a in x];assert v[0]!=0
    n,d=quad(bl,v),quad(gh,v);assert d>0
    lo=lo66(F(n,d));hi=lo+1
    def diff(t):return [[t*g-SCALE*b for b,g in zip(r,s)]for r,s in zip(bh,gl)]
    assert test_pd(diff(hi)),(lo,hi,len(gl))
    # The largest eigenspace is separated from its lambda_1=0 restriction.
    restricted=[r[1:]for r in diff(lo)[1:]]
    assert test_pd(restricted)
    return dict(ticks66=[lo,hi],direction=v,ratio_lower=str(F(n,d)),upper_test='positive definite; downward Schur-complement certificate',affine_attainment=True)
def weighted(evidence,den,w):
    lo=quad(evidence[0],w);hi=quad(evidence[1],w)
    dl=quad(den[0],w);dh=quad(den[1],w)
    return upper_ticks(F(lo,dh),F(hi,dl))
def fraction_bound(lo,hi,dl,dh):
    if not hi:return [0,0]
    return upper_ticks(F(lo,dh),F(hi,dl))
def load_raw(path):
    species={};matrices={};owners={};n=len(basis(65536,30))
    for line in path.open():
        k,*data=line.split()
        if k=='O':
            X,W,d,ch,low,up,*v=map(int,data)
            owners[X,W,d,ch]=[low,up,[[v[t],v[t+1]]for t in range(0,len(v),2)]]
        elif k=='S':
            X,W,d,ch,*v=map(int,data)
            cells=[tuple(v[j:j+3])for j in range(0,len(v),3)]
            assert tuple(sum(r[t]for r in cells[:6])for t in range(3))==cells[-1]
            assert cells[5][1:]==(0,0)
            species[X,W,d,ch]=cells
        else:
            d,k,*v=map(int,data)
            lo=[[0]*n for i in range(n)];hi=[[0]*n for i in range(n)];counts=[[0]*n for i in range(n)]
            t=0
            for i in range(n):
                for j in range(i+1):
                    l,nt,num=v[t:t+3];t+=3
                    lo[i][j]=lo[j][i]=l;hi[i][j]=hi[j][i]=l+2*nt;counts[i][j]=counts[j][i]=num
            assert t==len(v);matrices[d,k]=(lo,hi,counts)
    return species,matrices,owners
def check_small(species,owners):
    # Independent Python factorization, different (multiplicative) loop and Decimal logs.
    # Full preflight-scale count; symbolic MPFR interval compared on a stratified log basis separately.
    L=500000;U=1000000;z=isqrt(U+210)
    rem=np.arange(L+1,U+211,dtype=np.int64);first=np.zeros(len(rem),dtype=np.int32)
    for p in primes(z):
        pp=p;marks=first[(-L-1)%p::p];marks[marks==0]=p
        while pp<=U+210:
            rem[(-L-1)%pp::pp]//=p;pp*=p
    addr=np.arange(L+1,U+211,dtype=np.int64)
    ty=np.where(rem==addr,0,np.where(rem>1,1,2))
    for W,d,ch in product((30,210),(2,4,6,12,30,210),(1,3)):
        x=addr[:U-L];a=ty[:U-L];b=ty[d:d+U-L];mask=(np.gcd(x,W)==1)&(np.gcd(x+d,W)==1)&(x%4==ch)
        codes=np.array([[0,1,2],[1,3,4],[2,4,5]])[a,b]
        counts=np.bincount(codes[mask],minlength=6)
        assert list(counts)==[t[0] for t in species[U,W,d,ch][:-1]]
        lo,up,v=owners[U,W,d,ch];assert lo==int((mask&(a==0)).sum()) and up==int((mask&(b==0)).sum())
        p,c=np.unique(first[d:d+U-L][mask&(a==0)&(b!=0)],return_counts=True);assert v==[[int(u),int(vv)]for u,vv in zip(p,c)]

def run():
    seal=(ROOT/'FORECAST_COMMITMENTS.txt').read_text().splitlines();assert len(seal)==8
    for s in seal:
        h,p=s.split();assert sha256((ROOT/p).read_bytes()).hexdigest()==h
    with TemporaryDirectory() as td:
        exe=Path(td)/'census';raw=Path(td)/'raw'
        subprocess.run(['g++','-O3','-std=c++17',str(Path(__file__).with_name('census.cpp')),'-l:libmpfr.so.6','-lgmp','-o',str(exe)],check=True)
        controls=subprocess.check_output([str(exe),'--arithmetic-check'],text=True).splitlines()
        for line in controls[:-1]:
            q,lower=map(int,line.split());a,b=ilog(q)
            assert lower<=a*S and b*S<=lower+(2 if q>1 else 0)
        assert int(controls[-1].split()[1])==isqrt(2<<360)
        subprocess.run([str(exe),str(raw)],check=True);species,matrices,owners=load_raw(raw)
    check_small(species,owners);rows=[]
    for X,W,d in sorted({k[:3]for k in species}):
        a,b=species[X,W,d,1],species[X,W,d,3];c=[[u+v for u,v in zip(l,r)]for l,r in zip(a,b)];dl,dh=c[-1][1],c[-1][1]+2*c[-1][2]
        sh=[fraction_bound(f,f+2*nt,dl,dh) for cnt,f,nt in c[:-1]]
        ones=sum(z[1]for z in c[1:3]);ot=sum(z[2] for z in c[1:3])
        chiral={};owners_by_chiral={}
        for ch in (1,3):
            low,up,miss=owners[X,W,d,ch];m=sum(v for p,v in miss)
            pop=species[X,W,d,ch];win=pop[-1][0];cc=sum(v[0]for v in pop[3:6]);pp=pop[0][0]
            assert low==pp+m and low+up-win+cc==pp
            chiral[str(ch)]=[win,low,up,m,cc,pp];owners_by_chiral[str(ch)]=miss
        totals=[a+b for a,b in zip(chiral['1'],chiral['3'])]
        assert totals[1]==totals[-1]+totals[3] and totals[-1]==totals[1]+totals[2]-totals[0]+totals[4]
        rows.append(dict(X=X,W=W,d=d,omc_order=['Wwin','P_low','P_up','A_miss','CC','Wpair'],omc=totals,
             omc_by_chiral=chiral,miss_Pven_LPF_by_chiral=owners_by_chiral,exact_square_cutoff=isqrt(X+210),chiral_counts={str(ch):[u[0]for u in species[X,W,d,ch]]for ch in(1,3)},
            counts=[u[0]for u in c],charge_ticks96=[[u[1],u[1]+2*u[2]]for u in c],share_ticks66=sh,
            one_prime_share_ticks66=fraction_bound(ones,ones+2*ot,dl,dh),PP_over_one_prime_ticks66=fraction_bound(c[0][1],c[0][1]+2*c[0][2],ones,ones+2*ot),
            term_conservation=[sum(u[i]for u in c[:-1])-c[-1][i]for i in range(3)]))
    save('receipts/w1_omc.json',dict(evidence_class='RETROSPECTIVE_CONTROL',order=['PA-PA','P-M','P-S','M-M','M-S','S-S','all'],rows=rows,
        exact_charge_definition='Natural log of product of residual(x)*residual(x+d) over this class. w1/exact_charge.py can export the prime exponents.',
        independent_preflight_scale_chiral_counts=24*6,mpfr4_lp64_controls={"natural_log_Decimal":len(controls)-1,"sqrt2_180bit_floor":controls[-1].split()[1]}))
    spec=[];bank=[]
    for f in json.loads((ROOT/'forecasts/F1.json').read_text())['rows']:
        Q,d,W,L,U=f['Q'],f['d'],f['W'],f['L'],f['U']
        E,_,A=gram(Q,d,Source(Q,L,U));n=len(E);ale=ilog(U)[0]+ilog(U+d)[0];ahe=ilog(U)[1]+ilog(U+d)[1]
        gmin=(ale*S).__floor__();gmax=(ahe*S).__ceil__()
        # Multiply all atom measures by 2 because the Richert numerator has half-units.
        physical=tuple([[2*x for x in r]for r in view(matrices[d,0][i],n)]for i in (0,1))
        gup=tuple([[2*base*x for x in r]for r in A]for base in (gmin,gmax))
        # Raw feature Gram dominates the on-rail unweighted covariance by construction.
        Ac=view(matrices[d,0][2],n);assert all(0<=Ac[i][i]<=A[i][i] for i in range(n))
        row=dict(Q=Q,d=d,W=W,ratios={},weight_num=f['weight_num'],weight_den=f['weight_den'])
        for label,k in [('PA_PA',1),('Chen_all_P2_literal',2),('Chen_mixed_P2_literal',3),('Chen_all_P2_Richert_R',{4096:4,16384:5,65536:6}[Q])]:
            mult=2 if k==1 else 1
            num=tuple([[mult*x for x in r]for r in view(matrices[d,k][i],n)]for i in(0,1))
            row['ratios'][label]=dict(source_Gup=certify(*num,*gup),sharp_physical=certify(*num,*physical),fixed_weight_share=weighted(num,physical,f['weight_num']))
            rb=row['ratios'][label]['source_Gup']['ticks66'];ub=f['rho_PA_tick66' if k==1 else 'rho_Chen_tick66'][1]
            assert rb[1]<=ub
        assert row['ratios']['PA_PA']['fixed_weight_share'][1]<=f['weighted_PA_share_tick66'][1]
        spec.append(row)
    for (d,k),(l,h,c) in sorted(matrices.items()):
        t=lambda a:[a[i][j]for i in range(len(a)) for j in range(i+1)]
        bank.append(dict(d=d,k=k,lower=t(l),width=t([[x-y for x,y in zip(r,s)] for r,s in zip(h,l)]),counts=t(c)))
    save('receipts/w1_spectral.json',dict(evidence_class='RETROSPECTIVE_CONTROL',rows=spec,precision='every accepted maximum bracketed between adjacent 2^-66 ticks'))
    save('receipts/w1_gram_bank.json',dict(evidence_class='RETROSPECTIVE_CONTROL',basis=basis(65536,30),precision=96,layout='row-wise lower triangle; matrix 0 total, 1 PA, 2/3 twice Chen literal all/mixed, 4/5/6 twice Chen R=64/128/256, 7 twice mixed R=256',rows=bank))
if __name__=='__main__':
    run()
    from audit import verify
    verify()
