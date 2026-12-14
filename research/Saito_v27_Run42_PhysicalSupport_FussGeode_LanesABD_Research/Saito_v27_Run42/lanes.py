"""Reference-only Lane A/B algebraic controls and complete conductor census."""
import json
from pathlib import Path
from collections import Counter
from itertools import permutations,product
import fg_engine as g
ROOT=Path(__file__).resolve().parent

def chi(D,p):
    if p==2:return 0 if D%2==0 else (1 if (-D)%8 in (1,7) else -1)
    a=(-D)%p
    if a==0:return 0
    # exact modular squares, small conductors' first split search uses precomputed residue sets.
    return 1 if any((x*x)%p==a for x in range(1,(p+1)//2)) else -1

def census(lo,hi):
    sq=bytearray(hi+1)
    for p in g.prime_bank(g.iroot(hi,2)):
        for x in range(p*p,hi+1,p*p):sq[x]=1
    DS=[D for D in range(lo,hi+1) if (D%4==3 and not sq[D]) or (D%4==0 and D//4%4 in (1,2) and not sq[D//4])]
    rem=set(DS);hist=[Counter(),Counter()];mx=[0,0];top=[[],[]];first_noninert={};tracked={100003,111763,222643,253507,289963,375523,951043,991027};tr={};p=1
    while rem:
        p=g.next_prime(p);qr={(a*a)%p for a in range(1,(p+1)//2)} if p>2 else set()
        found=set()
        for D in rem:
            r=(-D)%p;c=(0 if D%2==0 else (1 if (-D)%8 in (1,7) else -1)) if p==2 else (0 if r==0 else (1 if r in qr else -1))
            if c>=0 and D not in first_noninert:first_noninert[D]=p
            if c==1:
                found.add(D);i=int(D>1000000);hist[i][p]+=1
                if p>mx[i]:mx[i]=p;top[i]=[]
                if p==mx[i]:top[i].append(D)
                if D in tracked:tr[D]={'first_split':p,'first_noninert':first_noninert[D]}
        rem-=found
    out=[]
    for i in range(2):
        ds=[D for D in DS if int(D>1000000)==i];cnt=Counter(first_noninert[D] for D in ds)
        out.append({'range':[lo,1000000] if not i else [1000001,hi],'population':len(ds),'first_split_hist':dict(hist[i]),'first_split_max':mx[i],'first_split_max_D':sorted(top[i]),'first_split_ge53_count':sum(c for p,c in hist[i].items() if p>=53),'first_noninert_max':max(cnt),'first_noninert_ge53_D':[D for D in ds if first_noninert[D]>=53]})
    return {'bands':out,'tracked':tr,'last_dynamic_prime':p}

def mul(a,b,d,mod):
    # basis 1, sqrt(d), sqrt(2), sqrt(2d); xor coordinates.
    c=[0]*4
    for i in range(4):
        for j in range(4):
            z=i&j;k=i^j;v=a[i]*b[j]
            if z&1:v*=d
            if z&2:v*=2
            c[k]=(c[k]+v)%mod
    return tuple(c)
def pw(a,e,d,mod):
    t=(1,0,0,0)
    while e:
        if e&1:t=mul(t,a,d,mod)
        a=mul(a,a,d,mod);e//=2
    return t

def det(rows,d,m):
    n=len(rows);out=[0]*4
    for p in permutations(range(n)):
        sign=-1 if sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))%2 else 1
        x=(1,0,0,0)
        for i in range(n):x=mul(x,rows[i][p[i]],d,m)
        for j in range(4):out[j]=(out[j]+sign*x[j])%m
    return tuple(out)

def frob(Ds):
    checks=0;descent=0;nontrivial=0;rows=[]
    for D in Ds:
        for p in g.prime_bank(47):
            if p==2 or chi(D,p)!=-1:continue
            s=-1;t=chi(-2,p);d=-D;mod=p*p*p
            th=[(i+1,i*i+1,2*i+3,i*i*i+2) for i in range(6)]
            gt=[(a,s*b,t*c,s*t*z) for a,b,c,z in th]
            for x,y in zip(th,gt):assert pw(x,p,d,p)==tuple(v%p for v in y);checks+=1
            # Closed 6-row triangular monomial family: 1, g, g^2, theta^p, theta^p*g, theta^(2p).
            exps=[(0,0),(0,1),(0,2),(p,0),(p,1),(2*p,0)]
            A=[[mul(pw(x,a,d,mod),pw(y,b,d,mod),d,mod) for x,y in zip(th,gt)] for a,b in exps]
            B=[]
            for a,b in exps:
                k,r=divmod(a,p);assert p>1
                vals=[]
                for x,y in zip(th,gt):
                    z=pw(x,p,d,mod);diff=tuple((v-w)%mod for v,w in zip(z,y))
                    vals.append(mul(mul(pw(x,r,d,mod),pw(diff,k,d,mod),d,mod),pw(y,b,d,mod),d,mod))
                B.append(vals)
                assert all(v%g.ipow(p,k)==0 for row in vals for v in row)
            da=det(A,d,mod);db=det(B,d,mod);assert da==db==(0,0,0,0);descent+=1
            # Mod p^5 sees whether the determinant is nonzero beyond forced p^4.
            mod2=g.ipow(p,5)
            C=[[mul(pw(x,a,d,mod2),pw(y,b,d,mod2),d,mod2) for x,y in zip(th,gt)] for a,b in exps]
            dc=det(C,d,mod2);assert all(v%g.ipow(p,4)==0 for v in dc)
            nontrivial+=int(any(dc))
            rows.append([D,p,4,list(dc)])
    return {'frob_checks':checks,'determinant_descent_checks':descent,'nonzero_mod_p5':nontrivial,'controls':rows,'scope':'finite ring congruences and closed toy row family, not greedy interpolation or analytic boundary signs'}

def cubic_char(N):
    # F7 quotient omega -> 2. Unit means invertible in residue field, not global ring unit.
    C=Counter();r=g.iroot(4*N//3,2)+2
    for b in range(-r,r+1):
        for a in range(-r,r+1):
            if a*a-a*b+b*b<=N:C[(a+2*b)%7]+=1
    def ch(a):return g.ipow(a%7,2)%7
    def conj(a):return g.ipow(a,2)%7
    n=0;lhsE=rhsE=0
    for a,b,c in product(range(7),repeat=3):
        l=ch(a*b*b*c*c*c);rr=(ch(a)*conj(ch(b))*int(c!=0))%7;assert l==rr;n+=1
        wt=C[a]*C[b]*C[c];lhsE+=wt*int(l!=0);rhsE+=wt*int(a!=0 and b!=0 and c!=0)
    assert lhsE==rhsE
    return {'norm_cap':N,'lattice_points':sum(C.values()),'residue_counts':dict(C),'residue_triples':n,'weighted_triples':g.ipow(sum(C.values()),3),'energy_nonzero':lhsE,'zero_character_mass':g.ipow(sum(C.values()),3)-lhsE,'global_unit_negative_control':{'c':2,'chi_cubed':ch(8),'c_norm':4}}

def main():
    C=census(100000,2000000);print('census',C,flush=True)
    F=frob((100003,111763,222643,253507,289963,375523,951043,991027));print('frob', {k:v for k,v in F.items() if k!='controls'},flush=True)
    B=cubic_char(100000);print('cubic',B,flush=True)
    ROOT.joinpath('results','lanes.json').write_text(json.dumps({'A_census':C,'A_frobenius':F,'B_cubic_character':B},sort_keys=True,indent=2)+'\n')
if __name__=='__main__':main()
