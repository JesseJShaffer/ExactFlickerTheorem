"""Pillar 33: fresh one-sided lag boxes and discrete sliding-window Fejer.
Frozen peer numerical primitives are reused, not their verdicts.
"""
from native import *
import sys
sys.path.insert(0,str(ROOT/'inputs'))
import peer_w2 as w
S=w.HI_SCALE
add=w.tp_add; sub=w.tp_sub

def mul(a,b):return w.tp_mul(a,b,S)
def div(a,b):return w.tp_div(a,b,S)
def sc(a,b,c=1):return w.tp_scale_rat(a,b,c)
def exneg(a):return w.tp_exp_neg_hi(a,S)
def cosh(a):return w.tp_cosh_hi(a,S)
def pt(n):return (n*S,n*S)
def rows_power(B,delta,cells,table):
    banks=[[[ (0,0) for _ in range(8)] for _ in range(cells)] for _ in range(4)]
    counts=[0,0,0];knots=0;mask=[set(),set(),set()]
    for x,p,e,lp,y,wt in table:
        if x>=B:break
        c=div(y,delta);l,h=c[0]//S,c[1]//S
        if l!=h:
            assert h==l+1
            if x**cells>=B**h:l=h
            knots+=1
        v=(max(0,c[0]-l*S),min(S,c[1]-l*S))
        assert 0<=l<cells and 0<=v[0]<=v[1]<=S
        sp=species(((p,e),));j=0 if sp=='P_A' else (1 if sp in ('SQ_A','SQ_B') else 2)
        assert j==(0 if e==1 else 1 if e%2==0 else 2)
        assert decode(840,qrmul(840,grid(840,p),grid(840,x//p)))==x
        assert depth(p,x)==e and band(p,e,x)==-1 and proper(p,x)==(e>=2)
        g=grid(840,x);mask[j].add(g);counts[j]+=1
        for k in range(8):
            banks[j][l][k]=add(banks[j][l][k],wt);banks[3][l][k]=add(banks[3][l][k],wt);wt=mul(wt,v)
    assert not(mask[0]&mask[1] or mask[1]&mask[2] or mask[0]&mask[2])
    assert [len(v) for v in mask]==counts
    return banks,counts,knots

def pole_cancelled_tail(delta,kind,support,n,J=5):
    """Arch-only: omit Laplace mode j=0 exactly; price j>=1.
    Arch kernel is 2 exp(-u/2)/(1-exp(-2u)); 1/2 in far-lag term.
    Extra factor 2 is a conservative absolute-tail debit.
    """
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
    def at(j):
        u=sc(delta,2*j-support);v=mul(mass,exneg(sc(u,5,2)))
        return div(v,sub(pt(1),exneg(sc(u,2))))
    tail=sc(div(at(n),sub(pt(1),exneg(sc(delta,5)))),2)[1]+10
    prev=at(n-1)[1]+10
    return tail,prev

def pd(lags,n,margin=0):
    return w.s10_pd_w_certified(w.subtract_diag_hi(lags,margin),n)

def lower_margin(lags,n,tail):
    if not pd(lags,n,tail):return 0
    v=max(1,abs(lags[0][0])//4)
    while v and not pd(lags,n,tail+v):v//=2
    return v

def sliding_checks():
    count=0
    for n in range(1,10):
        for N in range(1,18):
            for k in range(8):
                lag=[((i+1)*(k+3)*17)%23-11 for i in range(max(n,N))];x=[(i*37+k*19)%13-6 for i in range(N)]
                L=sum(max(0,n-abs(i-j))*lag[abs(i-j)]*x[i]*x[j] for i in range(N) for j in range(N))
                R=0
                for st in range(1-n,N):
                    v=[x[st+i] if 0<=st+i<N else 0 for i in range(n)]
                    R+=sum(lag[abs(i-j)]*v[i]*v[j] for i in range(n) for j in range(n))
                assert L==R;count+=1
    return count

def main():
    plan=json.loads((ROOT/'PLAN.json').read_text());out=[];Bmax=max(plan['spectral_anchors']);bank=prime_bank(Bmax)
    tab=w.build_prime_power_table(bank,Bmax);assert len(tab)==len({r[0] for r in tab})
    for B in plan['spectral_anchors']:
        nmax=97 if B>=360360 else 65
        delta=sc(w.tp_ln_nat_hi(B),1,140);gamma=w.compute_gamma_bank_certified(delta,2*(nmax-1)+6,max_deg=7)
        banks,counts,knots=rows_power(B,delta,140,tab)
        for kind in ('cubicBSpline','sonine','fejerTent'):
            rows,s,deg=w.build_grh49b_rows_hi(kind,delta,delta,1)
            lags=w.assemble_species_resolved_weil_lags_hi(rows,s,deg,delta,2,nmax,gamma,*banks)
            for x,y in zip(lags['W'],lags['W_recomb']):assert max(x[0],y[0])<=min(x[1],y[1])
            cells=[]
            for n in ([65,81,97] if nmax==97 else [65]):
                tail,prev=coarse_tail(delta,kind,s,n);tight=pole_cancelled_tail(delta,kind,s,n)
                lp,hp=lags['D'][n-1];assert lp<=prev and hp>=-prev
                previous_box_contained=max(abs(lp),abs(hp))<=prev
                t=min(tail,tight);margin=lower_margin(lags['W'],n,t)
                finite=[{'n':d,'PD':pd(lags['W'],d,t)} for d in (15,24,31,63,64,65) if d<=n] if n==65 else []
                cells.append({'n':n,'prime_support_complete':2*(n-1)+s<=140,'arch_tail_peer_ticks':tail,'arch_tail_pole_cancelled_ticks':tight,'arch_tail_used_ticks':t,'strict_PD':margin>0 and 2*(n-1)+s<=140,'truncated_form_PD':margin>0,'all_dim_fejer_margin_ticks':margin,'Leff':rat(n+1,2),'finite_frames':finite,'tail_check_previous':prev,'previous_box_fully_contained':previous_box_contained})
            rr=[i for i in range(65,nmax)];actual=sum(2*max(abs(lags['R_sqpow'][i][0]),abs(lags['R_sqpow'][i][1])) for i in rr)
            if nmax>65:assert all(lags[k][i]==(0,0) for i in range(74,nmax) for k in ('R_prime','R_sqpow','R_oddpow'))
            out.append({'B':B,'kind':kind,'support_cells':s,'counts':counts,'exact_knot_checks':knots,'scale':S,'lags':{k:lags[k] for k in ('G','D','R','W','R_prime','R_sqpow','R_oddpow')},'cells':cells,'omitted_square_prime_lag_l1_upper_ticks':actual if nmax>65 else None})
        print('SPECTRAL',B,[(r['kind'],[(x['n'],x['strict_PD'],x['all_dim_fejer_margin_ticks']) for x in r['cells']]) for r in out if r['B']==B],flush=True)
    save('spectral',{'rows':out,'sliding_identity_checks':sliding_checks(),'scale':S,'scope':'fresh directed GRH49b lag assembly from frozen R44 numerical primitives; Fejer all dimensions for each tested B only; arch tail distinct from omitted prime-power tail'})
if __name__=='__main__':main()
