"""Fresh finite anchor/mesh enclosures from frozen directed arithmetic primitives.
No extrapolation to a uniform-in-B claim. The all-dimension receiver is tapered.
"""
from core import *
from fractions import Fraction
from collections import defaultdict
import sys
sys.path.insert(0,str(ROOT/'inputs'))
import peer_w2 as w
S=w.HI_SCALE
add=w.tp_add;sub=w.tp_sub

def mul(a,b):return w.tp_mul(a,b,S)
def div(a,b):return w.tp_div(a,b,S)
def sc(a,b,c=1):return w.tp_scale_rat(a,b,c)
def exneg(a):return w.tp_exp_neg_hi(a,S)
def cosh(a):return w.tp_cosh_hi(a,S)
def pt(n):return (n*S,n*S)
def tick(a,b=1):return (a*S//b,ceildiv(a*S,b))
def rows_power(B,delta,cells,table):
    banks=[[[ (0,0) for _ in range(8)] for _ in range(cells)] for _ in range(4)]
    counts=[0,0,0];knots=0
    for x,p,e,lp,y,wt in table:
        if x>=B:break
        c=div(y,delta);l,h=c[0]//S,c[1]//S
        if l!=h:
            assert h==l+1
            if ipow(x,cells)>=ipow(B,h):l=h
            knots+=1
        v=(max(0,c[0]-l*S),min(S,c[1]-l*S))
        assert 0<=l<cells and 0<=v[0]<=v[1]<=S
        R,A,C=species(((p,e),));assert R*A*A*C*C*C==x
        j=0 if R==x else 1 if C==1 else 2
        assert j==(0 if e==1 else 1 if e%2==0 else 2)
        t,r=qrmul(840,grid(840,p),grid(840,x//p));assert 840*t+r==x
        assert depth(p,x)==e and band(p,e,x)==-1 and proper(p,x)==(e>=2)
        counts[j]+=1
        for k in range(8):
            banks[j][l][k]=add(banks[j][l][k],wt);banks[3][l][k]=add(banks[3][l][k],wt);wt=mul(wt,v)
    return banks,counts,knots

def pole_cancelled_tail(delta,kind,support,n,J=5):
    alpha=sc(cosh(sc(delta,1,2)),2);base=support-2
    raw,denom={'cubicBSpline':(w.B7_RAW_INT,5040),'sonine':(w.SONINE_RAW_INT,30),'fejerTent':(w.B3_RAW_INT,6)}[kind]
    I=Fraction(0)
    for row in raw.values():
        for k,c in enumerate(row):I+=Fraction(c,denom*(k+1))
    mass=sc(mul(delta,delta),I.numerator,I.denominator);total=(0,0)
    for j in range(1,J):
        c=1+4*j;fac=sub(sc(cosh(sc(delta,c,2)),2),alpha);fac=(max(0,fac[0]),max(0,fac[1]))
        v=mul(mul(mass,mul(fac,fac)),cosh(sc(delta,c*base,2)))
        total=add(total,div(mul(v,exneg(sc(delta,c*n))),sub(pt(1),exneg(sc(delta,c)))))
    gap=2*n-support;assert gap>0;c=1+4*J
    aa=add(alpha,pt(2));mass=mul(mass,mul(aa,aa))
    denom=mul(sub(pt(1),exneg(sc(delta,c))),sub(pt(1),exneg(sc(delta,2*gap))))
    total=add(total,div(mul(mass,exneg(sc(delta,c*gap,2))),denom))
    return sc(total,4)[1]+10

def coarse_tail(delta,kind,support,n):
    mass=sc(mul(delta,delta),16,9) if kind=='sonine' else mul(delta,delta)
    alpha=sc(cosh(sc(delta,1,2)),2);v=add(alpha,pt(2));mass=mul(mass,mul(v,v))
    u=sc(delta,2*n-support);v=mul(mass,exneg(sc(u,5,2)))
    v=div(v,sub(pt(1),exneg(sc(u,2))))
    return sc(div(v,sub(pt(1),exneg(sc(delta,5)))),2)[1]+10

def pd(lags,n,margin):
    return w.s10_pd_w_certified(w.subtract_diag_hi(lags,margin),n)

def taper(n,kind):
    if kind=='uniform':return [1]*n
    if kind=='triangular':return [min(i+1,n-i) for i in range(n)]
    if kind=='parabolic':return [(i+1)*(n-i) for i in range(n)]
    # Principal iteration on the rational interval-midpoint sinc matrix with
    # bandwidth 1/(2n). No eigenvector optimality claim.
    vals=[tick(1,n)[0]]
    for r in range(1,n):
        angle=sc(w.PI_HI,r,n);co,si=w.tp_cos_sin_any_hi(angle)
        k=div(si,sc(w.PI_HI,r));vals.append((k[0]+k[1])//2)
    assert min(vals)>0
    c=[1000000]*n
    for _ in range(6):
        z=[sum(vals[abs(i-j)]*c[j] for j in range(n)) for i in range(n)];m=max(z)
        c=[max(1,v*1000000//m) for v in z]
    return c

def taper_receipt(n):
    rows=[]
    for kind in ('uniform','triangular','parabolic','principal_iterate'):
        c=taper(n,kind);norm=sum(v*v for v in c);s=sum(c)
        leff=Fraction(norm+s*s,2*norm);assert leff<=Fraction(n+1,2)
        rows.append({'kind':kind,'vector':c,'norm2':norm,'Leff':{'num':leff.numerator,'den':leff.denominator}})
    return rows

def sliding_checks():
    count=0
    for n in range(1,9):
        for N in range(1,14):
            for k in range(6):
                lag=[((i+1)*(k+3)*17)%23-11 for i in range(max(n,N))];x=[(i*37+k*19)%13-6 for i in range(N)]
                c=[(i*19+k*7)%11-5 for i in range(n)];c[0]+=7
                cor=[sum(c[i]*c[i+r] for i in range(n-r)) for r in range(n)]+[0]*N
                L=sum(cor[abs(i-j)]*lag[abs(i-j)]*x[i]*x[j] for i in range(N) for j in range(N))
                R=0;norm=0
                for st in range(1-n,N):
                    v=[c[i]*x[st+i] if 0<=st+i<N else 0 for i in range(n)]
                    R+=sum(lag[abs(i-j)]*v[i]*v[j] for i in range(n) for j in range(n));norm+=sum(y*y for y in v)
                assert L==R and norm==cor[0]*sum(y*y for y in x);count+=1
    return count

def boole_arch_cell(delta,gamma):
    # Independently enclose actual first nonsingular Archimedean moment.
    # In t coordinates [1,2], radius 1/2 -> Re t>=1/2.
    # |2 delta exp(-delta z/2)/(1-exp(-2 delta z))| <= M.
    M=div(sc(delta,2),sub(pt(1),exneg(delta)))[1]
    out=[]
    for N in (32,64,128):
        ws=w.boole_weights(N);acc=(0,0)
        for j,v in enumerate(ws):
            u=sc(delta,N+j,N)
            f=div(sc(mul(delta,exneg(sc(u,1,2))),2),sub(pt(1),exneg(sc(u,2))))
            acc=add(acc,sc(f,v))
        box=sc(acc,2,45*N);rem=ceildiv(2*720*64*M,945*ipow(N,6))
        b=[box[0]-rem,box[1]+rem];assert max(b[0],gamma[0])<=min(b[1],gamma[1]);out.append({'N':N,'remainder_ticks':rem,'box':b})
    assert out[0]['remainder_ticks']>=out[1]['remainder_ticks']>=out[2]['remainder_ticks']
    return out

def main():
    out=[];Bmax=max(PLAN['spectral_B']);bank=prime_bank(Bmax);tab=w.build_prime_power_table(bank,Bmax)
    tap={n:taper_receipt(n) for n in (81,97)};quads=[]
    for B in PLAN['spectral_B']:
        for cells,n in ((172,81),(204,97)):
            delta=sc(w.tp_ln_nat_hi(B),1,cells);gamma=w.compute_gamma_bank_certified(delta,2*(n-1)+8,max_deg=7)
            banks,counts,knots=rows_power(B,delta,cells,tab);quads.append({'B':B,'mesh':cells,'quadrature':boole_arch_cell(delta,gamma[1][0])})
            for kind in ('cubicBSpline','sonine','fejerTent'):
                rows,s,deg=w.build_grh49b_rows_hi(kind,delta,delta,1);assert 2*(n-1)+s<=cells
                lags=w.assemble_species_resolved_weil_lags_hi(rows,s,deg,delta,2,n,gamma,*banks)
                for x,y in zip(lags['W'],lags['W_recomb']):assert max(x[0],y[0])<=min(x[1],y[1])
                tail=coarse_tail(delta,kind,s,n);tight=pole_cancelled_tail(delta,kind,s,n);t=min(tail,tight)
                # Use a conservative fixed candidate margin, falling back by
                # powers of ten. Do not claim an optimal eigenvalue estimate.
                margin=0
                for d in (1000000000,1000000,1000,1):
                    if pd(lags['W'],n,t+d):margin=d;break
                out.append({'B':B,'mesh':cells,'n':n,'kind':kind,'support_cells':s,'counts':counts,'knot_checks':knots,'arch_tail_coarse_ticks':tail,'arch_tail_cancelled_ticks':tight,'tail_used_ticks':t,'PD_after_tail':margin>0,'margin_ticks':margin,'tapered_Leff':{'num':n+1,'den':2},'W_lags':lags['W']})
            print('SPECTRAL',B,cells,[(r['kind'],r['margin_ticks'],r['arch_tail_cancelled_ticks']) for r in out if r['B']==B and r['mesh']==cells],flush=True)
    save('spectral',{'scale':S,'rows':out,'tapers':tap,'weighted_sliding_checks':sliding_checks(),'boole_checks':quads,'scope':'finite anchors and specified meshes only; all dimensions for weighted tapered Toeplitz via exact identity, no uniform B conclusion'})
if __name__=='__main__':main()
