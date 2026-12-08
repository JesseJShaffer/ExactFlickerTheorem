"""Independent post-opening reconstruction; never imported by advance producers."""
from native import *
from math import comb, factorial, prod
from prefix30 import kflex

def g(d,r):return sum((-1)**j*comb(r,j) for j in range(min(d,r)+1))
def g4(r):
    if r==0:return 1
    return kflex(r-1,3)//24

def main():
    plan=json.loads((ROOT/'PLAN.json').read_text());checks=Counter();bank=prime_bank(max(plan['strip_N']));bi=json.loads((ROOT/'results/bilateral.json').read_text());brows=[]
    # Guard failures from v29 are tested, not presumed resolved by naming.
    for x,fs,sg in [(175,((5,2),(7,1)),-1),(245,((5,1),(7,2)),1)]:
        r=record(24,x,fs);assert r[-1]==sg and r[3][8]==3;checks['species_controls']+=1
    assert not proper(5,15) and 5<15 and 15%5==0
    assert proper(3,15) and (-1)*(-1)>0
    assert (120*6+1)%7==0 and 6%7!=0 and factor(8*13+1,bank)[0][0]==3
    checks['negative_controls']=5
    for r in range(80):
        assert g4(r)==g(4,r)>=int(r==0) and g(3,r)<=int(r==0)
        for d in range(r, r+3):assert g(d,r)==int(r==0);checks['rank_adaptive']+=1
        for t in range(7):
            for b in range(8):
                assert g4(r)*g4(b)>=0
                assert g(3,r+b)-g4(r)*g4(b)*t<=int(r+b+t==0);checks['gb4']+=1
    for r in bi:
        E=r['E'];a,U=r['range'];H=13 if E==518400 else 17;head=prime_bank(H)
        # Full physical labels are intentionally opened ONLY here. This
        # independent reference uses direct divisibility, not QR bit masks.
        R=[x for x in range(a,U+1) if all(x%p and (E-x)%p for p in head)]
        assert len(R)==r['R'];F=[]
        for x in R:
            fl,fu=factor(x,bank),factor(E-x,bank)
            L=tuple(p for p,e in fl if p*p<=x);Uu=tuple(p for p,e in fu if p*p<=E-x)
            assert (not L)==(fl==((x,1),)) and (not Uu)==(fu==((E-x,1),));F.append((L,Uu));checks['bilateral_addresses']+=1
        assert sum(not L and not Uu for L,Uu in F)==r['PA_PA']
        for row in r['rows']:
            c=row['cut'];sur=raw=owner=overlap=gb4debit=early3=early5=0
            for L,Uu in F:
                l=sum(p<=c for p in L);u=sum(p<=c for p in Uu);t=len(L)+len(Uu)-l-u
                tL=int(len(L)>l);tU=int(len(Uu)>u)
                early3+=g(3,l+u);early5+=g(5,l+u);gb4debit+=g4(l)*g4(u)*(tL+tU)
                if l+u:continue
                sur+=1;raw+=t;owner+=tL+tU;overlap+=tL*tU
            assert [sur,raw,owner,overlap]==[row[k] for k in ('early_surplus','raw_conditional_tail','owner_conditional_tail','opened_overlap')]
            assert early3==row['early_g3'] and early5==row['early_g5']
            assert gb4debit>=owner
            brows.append({'E':E,'cut':c,'g3_g4_owner_floor':early3-gb4debit,'g5_g4_owner_floor':early5-gb4debit,'rank_adaptive_exact_early_g4_owner_floor':sur-gb4debit,'exact_early_owner_floor':sur-owner})
            checks['bilateral_cuts']+=1
    s=json.loads((ROOT/'results/strip.json').read_text())
    for row in s['rows']:
        N=row['N'];a,U,L=geom(N);head=prime_bank(L)
        R=[x for x in range(a,U+1) if all(x%p for p in head)];assert len(R)==row['R']
        fs=[factor(x,bank) for x in R];assert sum(f==((x,1),) for x,f in zip(R,fs))==row['PA']
        assert sum(sum(p*p<=x for p,e in f) for x,f in zip(R,fs))==row['M1'];checks['pronic_addresses']+=len(R)
        fcast=json.loads((ROOT/'results'/f'strip_forecast_{N}.json').read_text())
        for p in fcast['plans']:
            for x,f in zip(R,fs):
                if f==((x,1),):continue
                q=f[0][0];u=x//q;assert any(b[0]<=q<=b[1] for b in p['support_blocks']);assert q*u==x
            checks['macro_plans']+=1
    # Complete-wave, masked Gram and high-scale intensional witnesses.
    for X in (10**6,10**9,10**12,10**18,10**24):
        for A in (24,120,840,30030):
            for d in (2,3,5,7,11,101,1009):
                for y in (X-1,X,X+1,X+d*d):
                    t,r,u,v=witness(A,y,d);assert shear(y,d,A)==divmod(y,A*d)
                    assert decode(A,reflect(A,2*X,y))==2*X-y
                    assert proper(d,y)==(v==0 and y>=d*d)
                    for k in range(1,5):
                        m=y//(d**k);assert d**k*m<=y<d**k*(m+1)
                        assert bandpass(y,d**k,X+d*d)==int(d**k<=y<=X+d*d)
                    checks['cosmic_intensional']+=1
    for z in (3,7,31,101,1009):
        for k in range(2,7):
            U=10**9;mass=sum(U//p**k for p in bank if z<p<=min(root(U,k),20000));assert Fraction(mass)<=Fraction(U,(k-1)*z**(k-1));checks['rational_tail']+=1
    # Actual p19 count for the v29 correction ledger, physical interval.
    N=10**6;a=N*N+1;U=(N+1)**2-1;p=19
    n=U//p**2-(a-1)//p**2;d=U//p-(a-1)//p
    assert (n,d)==(5540,105263)
    save('controls',{'checks':dict(checks),'gb4_opened_controls':brows,'r44_ratio_corrected':rat(n,d),'independent_reference_scope':'post-opening exact direct divisibility on both bilateral windows and five pronic windows; shared native source bank, not an independent prime-bank proof; analytic checks separate'})
    print('CONTROLS',dict(checks),flush=True)
if __name__=='__main__':main()
