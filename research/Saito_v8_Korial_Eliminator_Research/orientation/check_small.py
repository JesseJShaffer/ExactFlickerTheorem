"""Direct ordered-factor census on D=163 for every reported physical cut and peeled rail."""
from bisect import bisect_left
from fractions import Fraction
import json
from math import isqrt
from pathlib import Path

HERE=Path(__file__).resolve().parent

def trial_prime(n):
    return n>=2 and all(n%p for p in range(2,isqrt(n)+1))

def contrast(cells):
    counts=[0,0]
    masses=[[0,0],[0,0]]
    for q,n,l,u in cells:
        if q not in (0,2):continue
        k=q//2
        counts[k]+=n
        masses[k][0]+=l
        masses[k][1]+=u
    (p0,p1),(n0,n1)=masses
    if not (p0+n0):bounds=None
    else:
        lo=Fraction(p0-n1,p0+n1)
        hi=Fraction(p1-n0,p1+n0)
        bounds=[lo*10**9//1,-((-hi*10**9)//1)]
    return dict(pairs=sum(counts),T_over_C_billionths=bounds)

def main():
    data=json.loads((HERE/'receipt.json').read_text())
    D=163;Y=D*D;A=30*D;tick=data['reciprocal_scale'];assert tick==1<<44
    def chi(n):
        t=pow(n,(D-1)//2,D)
        return -1 if t==D-1 else t
    points=[n for n in range(Y+1,2*Y+1) if trial_prime(n)]
    small=next(n for n in range(7,D) if trial_prime(n) and chi(n)==1)
    far=next(n for n in points if chi(n)==1)
    rows=[r for r in data['rows'] if r['D']==D]
    assert len(rows)==2 and [r['peeled'] for r in rows]==[small,far]
    points=[(n,chi(n),int(n%4==3),tick//n,chi(n*n-1)>=0) for n in points]
    for row in rows:
        s=row['peeled'];V=A*s
        near=s==small;slots=s if near else 2
        assert row['original']==A and row['extended']==V and row['prime_count']==len(points)
        C=V*((2*Y*Y)//V)
        proposed=(Y*Y,V*((3*Y*Y)//(2*V)),C,C+V//2,C+V,V*((3*Y*Y)//V),4*Y*Y)
        cuts=sorted({max(Y*Y,min(4*Y*Y,x)) for x in proposed})
        assert cuts==[v for v,rows_at_cut in row['bands']]
        cells=[[[0,0,0] for _ in range(16*slots)] for _ in cuts]
        shear=[[0,0,0,0,0] for _ in range(s)]
        quad_lookup={(1,1):0,(-1,1):1,(-1,-1):2,(1,-1):3}
        for i,(a,sa,ca,av,good) in enumerate(points):
            if not good:continue
            for b,sb,cb,bv,_ in points[i+1:]:
                x=a*b
                slot=x%s
                if not near:slot=int(slot>0)
                quadrant=quad_lookup[sa,sb]
                cell=cells[bisect_left(cuts,x)][16*slot+4*quadrant+2*ca+cb]
                cell[0]+=1
                cell[1]+=av*bv
                cell[2]+=(av+1)*(bv+1)
                if sa==sb:
                    digit=shear[(x//A)%s];offset=1 if sa>0 else 3
                    digit[0]+=1;digit[offset]+=av*bv;digit[offset+1]+=(av+1)*(bv+1)
        assert cells==[cs for _,cs in row['bands']]
        def summary(rs,lane=None):
            return contrast((q,*cs[16*r+4*q+2*ca+cb]) for cs in cells for r in rs
                            for q in (0,2) for ca in range(2) if lane is None or ca==lane
                            for cb in range(2))
        assert row['zero_rail']==summary([0]) and row['whole']==summary(range(slots))
        assert row['translated_rails']==[summary([r]) for r in range(slots)]
        assert row['whole_chiral']==[summary(range(slots),c) for c in range(2)]
        predicted=0 if near else sum(b>far and bsign==1 for b,bsign,*_ in points)*int(chi(far*far-1)>=0)
        assert row['zero_rail']['pairs']==predicted
        for v,signs in row['witnesses']:
            tag,a,b,T,h,r,co,rem=v
            assert (T,h,r)==(a*b//V,(a*b//A)%s,a*b%A) and (co,rem)==(b,0)
            assert trial_prime(a) and trial_prime(b) and Y<a<b<=2*Y and chi(a*a-1)>=0
            assert tag==8*(chi(a)<0)+4*(a%4==3)+2*(chi(b)<0)+(b%4==3)
            assert len({tuple(w[:3]) for w in signs})==8
            for sign_a_product,ya,zb,T2,s2,r2 in signs:
                assert sign_a_product*a*b==V*T2+A*s2+r2 and 0<=s2<s and 0<=r2<A
        plus=sum(row[1]>row[4] for row in shear)
        minus=sum(row[3]>row[2] for row in shear)
        assert sum(v[0] for v in shear)==row['whole']['pairs']
        print(f'Separate wave-digit check: T_over_C signs +{plus}, -{minus}, digit-zero pairs {shear[0][0]}.')
        print(f'D={D}, s={s}: {len(cuts)*16*slots} exact count-and-two-price cells; zero-rail matched pairs {predicted}.')
if __name__=='__main__':main()
