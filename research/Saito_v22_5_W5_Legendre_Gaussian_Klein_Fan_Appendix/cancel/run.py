"""Physical pulse and endpoint-quotient comparisons on nested Gaussian carrier sets."""
from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd,isqrt,prod
from pathlib import Path
import json
import subprocess
from tempfile import TemporaryDirectory

UNIT=2**80

HERE=Path(__file__).resolve().parent
JS=(0,1,2,4,8)
LARGE=(128,256,1024,3954,10000,100000,250000)

def frac(x):
    return f'{x.numerator}/{x.denominator}'

def roots(U):
    lo,hi=0,1
    while hi**3<=U:hi*=2
    while hi-lo>1:
        m=(lo+hi)//2
        if m**3<=U:lo=m
        else:hi=m
    return lo

def primes(n):
    s=bytearray([1])*(n+1);s[:2]=b'\0\0'
    for p in range(2,isqrt(n)+1):
        if s[p]:s[p*p::p]=bytes((n-p*p)//p+1)
    return [i for i,b in enumerate(s) if b]

def carry(x,p,d):
    q,r=divmod(x,d);a,b=divmod(q,p)
    return a,r+b*d

def rad_divisors(head,limit):
    ds=[(1,1)]
    for h in head:
        ds.extend([(d*h,-mu) for d,mu in ds if d<=limit//h])
    return ds

def gaussian(n):
    lo=n*n;hi=lo+2*n;first={}
    for j in range(9):
        a=n-j
        # The signed first coordinate is part of the literal prescribed finite set.
        a2=a*a
        if a2>hi:continue
        kl=isqrt(lo-a2)+1 if a2<=lo else 0
        for k in range(kl,isqrt(hi-a2)+1):
            if (a-k)%2 and gcd(a,k)==1:first.setdefault(a2+k*k,j)
    return first

def factors_on_rail(n,bank):
    lo=n*n;hi=lo+2*n
    first=lo+1+(-lo)%4
    values=list(range(first,hi+1,4));rest=values.copy();fs=[[] for _ in values]
    for p in bank:
        if p==2:continue
        i=(-first*pow(4,-1,p))%p
        for j in range(i,len(rest),p):
            while rest[j]%p==0:
                fs[j].append(p);rest[j]//=p
    for i,r in enumerate(rest):
        if r>1:fs[i].append(r)
        assert prod(fs[i])==values[i]
    return values,fs

def collapse(face):
    v=[sum(row[i] for row in face.values()) for i in range(5)]
    short,plus,minus,up,um=v
    assert plus-minus==up-um and up<=plus and um<=minus
    return dict(short_signed=short,positive=plus,negative=minus,net=plus-minus,
        total_abs=plus+minus,cancel=frac(Fraction(2*min(plus,minus),plus+minus)) if plus+minus else None,
        toggle_positive=up,toggle_negative=um)

def direct_periods(n,z,bank,carriers,positive_hits):
    lo=n*n;hi=lo+2*n;oddhead=[p for p in bank if 2<p<=z]
    den_signed=Fraction(0);den_abs=Fraction(0);sign_classes=Counter()
    # All eligible ODD periods, including every zero and unavailable source face.
    periods=[]
    ds=rad_divisors(oddhead,hi)
    for p in bank:
        if p<=z or p==2:continue
        for d,mu in ds:
            a=p*d
            if not 2*n<a<=hi:continue
            q,r=carry(lo,p,d);Q,R=carry(hi,p,d)
            assert (q,r)==divmod(lo,a) and (Q,R)==divmod(hi,a) and 0<=Q-q<=1
            assert ((-(n+1)**2)%a)==((-lo)%a-(2*n+1))%a
            periods.append((p,d,mu,Q*a if Q>q else 0));sign_classes[mu]+=1
            den_signed+=Fraction(mu,a);den_abs+=Fraction(1,a)
    out={}
    for label,carrier in carriers.items():
        pos=neg=0;hit_recip=Fraction(0);direct=Fraction(0);direct_abs=Fraction(0);C=len(carrier)
        for p,d,mu,x in periods:
            hit=x in carrier
            if hit:
                if mu>0:pos+=1
                else:neg+=1
                hit_recip+=Fraction(1,p*d)
            e=Fraction(int(hit))-Fraction(C,p*d)
            direct+=mu*e;direct_abs+=abs(e)
        assert [pos,neg]==positive_hits[label]
        assert direct==pos-neg-C*den_signed and direct_abs==pos+neg+C*(den_abs-2*hit_recip)
        out[label]=dict(hit_positive=pos,hit_negative=neg,zero_pulses=len(periods)-pos-neg,
            centered_signed=frac(direct),centered_absolute=frac(direct_abs),
            centered_cancellation=frac(1-abs(direct)/direct_abs) if direct_abs else None)
    return dict(positive_index_count=sign_classes[1],negative_index_count=sign_classes[-1],by_mask=out)

def measure(n,small):
    lo=n*n;hi=lo+2*n;z=roots(hi);bank=primes(isqrt(hi))
    assert bank==[p for p in bank if p<=n] and z**3<=hi<(z+1)**3
    vs,fs=factors_on_rail(n,bank);first_g=gaussian(n);assert set(first_g)<=set(vs)
    labels=('Wplus',)+tuple(f'J{j}' for j in JS)
    # These accumulators use disjoint birth faces. The following cumulative mask
    # expansion cannot count a physical address twice in a given carrier.
    full=100
    faces={a:defaultdict(lambda:[0]*5) for a in (*range(9),full)}
    labels_born={a:Counter() for a in faces}
    hit_recip={a:[0,0] for a in faces}
    for v,fac in zip(vs,fs):
        birth=first_g.get(v)
        tags=(full,) if birth is None else (full,birth)
        if birth is not None:assert all(p%4==1 for p in fac)
        head=sorted({q for q in fac if q<=z})
        owners=sorted({q for q in fac if z<q<=n})
        semiprime=len(fac)==2
        for tag in tags:
            c=labels_born[tag];c['population']+=1;c['head_clear']+=not head;c['physical_prime']+=len(fac)==1
            c['physical_P2']+=semiprime;c['survivor_P2']+=semiprime and not head
            c['both_inert_P2']+=semiprime and fac[0]%4==3 and fac[1]%4==3
        if not owners:continue
        ds=rad_divisors(head,v);h=head[0] if head else 0
        for p in owners:
            t,r=divmod(v,4);u,rem=divmod(v,p);assert 4*t+r==v and r==1 and rem==0 and p*u==v
            piece='L' if v<lo+n else ('C' if v==lo+n else 'R')
            key=f'{p.bit_length()-1},{p%4},{piece}'
            rows=[faces[tag][key] for tag in tags]
            for d,mu in ds:
                a=p*d
                if a<=2*n:
                    for row in rows:row[0]+=mu
                    continue
                q0,r0=carry(lo,p,d);q1,r1=carry(hi,p,d)
                assert q1==q0+1 and q1*a==v and (q0,r0)==divmod(lo,a) and (q1,r1)==divmod(hi,a)
                ix=1 if mu>0 else 2
                border=h and d%h==0 and a//h<=2*n
                if n in LARGE:
                    tick=UNIT//a
                    for tag in tags:
                        hit_recip[tag][0]+=tick;hit_recip[tag][1]+=tick+(UNIT%a!=0)
                for row in rows:
                    row[ix]+=1
                    if border:row[ix+2]+=1
    out={};hit={};masksets={}
    for label,threshold in zip(labels,(None,*JS)):
        born=[full] if threshold is None else list(range(threshold+1))
        c=Counter();joint=defaultdict(lambda:[0]*5)
        for i in born:
            c.update(labels_born[i]);
            for key,row in faces[i].items():
                for j,x in enumerate(row):joint[key][j]+=x
        m=collapse(joint)
        assert c['head_clear']-m['short_signed']-m['net']==c['physical_prime']
        assert m['short_signed']+m['net']==c['survivor_P2']
        one=c['head_clear']-m['short_signed']-m['toggle_positive']
        out[label]=dict(physical=dict(c),long=m,one_sided_prime_floor=max(0,one))
        if n in LARGE:
            out[label]['dyadic_owner_rail_piece_faces']=dict(joint)
            out[label]['hit_reciprocal_ticks']=[sum(hit_recip[a][i] for a in born) for i in range(2)]
        hit[label]=[m['positive'],m['negative']]
        if small:masksets[label]=set(vs) if threshold is None else {v for v,t in first_g.items() if t<=threshold}
    record=dict(N=n,z=z,by_mask=out)
    if small:record['period_first_and_centered']=direct_periods(n,z,bank,masksets,hit)
    return record

def grouped_center(out):
    with TemporaryDirectory() as temp:
        exe=str(Path(temp)/'periods')
        subprocess.run(['c++','-std=c++17','-O2',str(HERE/'reciprocal.cpp'),'-o',exe],check=True)
        native=subprocess.check_output([exe,*map(str,LARGE)],text=True)
        subprocess.run(['c++','-std=c++17','-O2',str(HERE/'period_check.cpp'),'-o',exe],check=True)
        ctrl={r[0]:r[1:] for r in (list(map(int,l.split())) for l in subprocess.check_output([exe,*map(str,LARGE)],text=True).splitlines())}
    records={r['N']:r for r in out}
    for line in native.splitlines():
        n,z,groups,num_pos,num_neg,p0,p1,m0,m1=map(int,line.split());rec=records[n]
        assert z==rec['z'] and 0<=p0<=p1 and 0<=m0<=m1
        pc,mc,v0,v1,w0,w1=ctrl[n]
        assert (pc,mc)==(num_pos,num_neg) and max(p0,v0)<=min(p1,v1) and max(m0,w0)<=min(m1,w1)
        orig=[p0,p1,m0,m1]
        p0,p1,m0,m1=max(p0,v0),min(p1,v1),max(m0,w0),min(m1,w1)
        A,B=p0+m0,p1+m1;s0,s1=p0-m1,p1-m0
        g=dict(scale=UNIT,eligible_even_mu_count=num_pos,eligible_odd_mu_count=num_neg,
               nonempty_d_groups=groups,divisor_first_ticks=orig,prime_first_ticks=[v0,v1,w0,w1],positive_reciprocal_ticks=[p0,p1],negative_reciprocal_ticks=[m0,m1],by_mask={})
        if 'period_first_and_centered' in rec:
            direct=rec['period_first_and_centered']
            assert num_pos==direct['positive_index_count'] and num_neg==direct['negative_index_count']
        for label,cell in rec['by_mask'].items():
            L=cell['long'];C=cell['physical']['population'];h0,h1=cell['hit_reciprocal_ticks']
            net=L['net'];mass=L['total_abs'];e0,e1=net*UNIT-C*s1,net*UNIT-C*s0
            d0,d1=mass*UNIT+C*(A-2*h1),mass*UNIT+C*(B-2*h0)
            assert 0<d0<=d1 and e0<=e1
            mag0=max(e0,-e1,0);mag1=max(abs(e0),abs(e1))
            lo=max(Fraction(0),1-Fraction(mag1,d0));hi=min(Fraction(1),1-Fraction(mag0,d1))
            assert lo<=hi and num_pos+num_neg>=mass
            if 'period_first_and_centered' in rec:
                j=direct['by_mask'][label];exact=Fraction(j['centered_cancellation'])
                assert lo<=exact<=hi and Fraction(e0,UNIT)<=Fraction(j['centered_signed'])<=Fraction(e1,UNIT)
                assert Fraction(d0,UNIT)<=Fraction(j['centered_absolute'])<=Fraction(d1,UNIT)
            g['by_mask'][label]=dict(zero_pulses=num_pos+num_neg-mass,centered_signed_ticks=[e0,e1],centered_absolute_ticks=[d0,d1],centered_cancellation_bounds=[frac(lo),frac(hi)])
        rec['grouped_centered']=g

def main():
    grid=sorted(set(range(2,65))|set(LARGE))
    out=[measure(n,n<=256) for n in grid]
    grouped_center(out)
    obj=dict(evidence_class='POST_OPENING_EXACT_MASKED_PHYSICAL_AND_QUOTIENT_CROSSCHECK',
       dyadic_face_key='floor_log2_owner,owner_mod4,physical_pronic_piece',
       face_columns=['short_signed','long_positive','long_negative','long_toggle_positive','long_toggle_negative'],
       centered_scope='All odd periods 2N < pd <= U, individual pulse minus exact mean under common carrier translations by 4t modulo pd, including zero pulses. Exact fractions for N<=256 among scheduled rows, independent 2^80-tick outward enclosures for all seven large rows. Full positive-hit terms for every shell.',rows=out)
    path=HERE/'cancellation.json';path.write_text(json.dumps(obj,sort_keys=True,separators=(',',':'))+'\n')
    print('W5 quotient: {} shells, {} masked cells, {} exact rational zero-inclusive centered cells, 42 directed grouped checks.'.format(len(out),len(out)*6,sum('period_first_and_centered' in r for r in out)*6))
if __name__=='__main__':main()
