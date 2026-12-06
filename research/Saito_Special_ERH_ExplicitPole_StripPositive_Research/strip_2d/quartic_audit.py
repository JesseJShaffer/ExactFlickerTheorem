"""Independent direct quartic prime-power audit at sigma=2, with guarded decimal logs."""
import json
from decimal import Decimal, localcontext
from fractions import Fraction
from math import isqrt
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'pole_engine'))
from bank import load,F as BSCALE

S=1<<80
FACTORS={163:(163,),427:(7,61),643:(643,),1007:(19,53),1307:(1307,),1451:(1451,),1723:(1723,)}
def char_table(d):
    # For fundamental -d congruent to one modulo four the character is (n/d).
    residues=[]
    for p in FACTORS[d]:
        sq={j*j%p for j in range(1,p)}
        assert len(sq)==(p-1)//2
        residues.append([0 if j==0 else (1 if j in sq else -1) for j in range(p)])
    tab=[]
    for n in range(d):
        w=1
        for p,values in zip(FACTORS[d],residues):
            w*=values[n%p]
        tab.append(w)
    return tab

def log_bounds(n,ctx):
    # Decimal.ln is correctly rounded (nearest-even). The adjacent decimals
    # therefore enclose the exact value before conversion into fixed-point.
    u=ctx.ln(Decimal(n))
    a,b=ctx.next_minus(u).as_integer_ratio()
    c,d=ctx.next_plus(u).as_integer_ratio()
    return a*S//b,(c*S+d-1)//d

def audit(pairs):
    limit=max(max(p)**2 for p in pairs)
    sieve=bytearray([1])*(limit+1)
    sieve[:2]=bytes(2)
    for p in range(2,isqrt(limit)+1):
        if sieve[p]:
            sieve[p*p::p]=bytes(1+(limit-p*p)//p)
    chars={d:char_table(d) for pair in pairs for d in pair}
    totals=[[0]*6 for pair in pairs]
    caps=[max(pair)**2 for pair in pairs]
    with localcontext() as ctx:
        ctx.prec=36
        for p,flag in enumerate(sieve):
            if not flag:continue
            char=[(chars[d][p%d],chars[f][p%f]) for d,f in pairs]
            lo,hi=log_bounds(p,ctx)
            e=1
            n=p
            while n<=limit:
                den=n*n
                for j,(c1,c2) in enumerate(char):
                    if n>caps[j]:continue
                    a,b,c,d,pr,pp=totals[j]
                    w=(1+c1**e)*(1+c2**e)
                    assert w in (0,1,2,4)
                    a+=w*lo//den
                    b+=(w*hi+den-1)//den
                    c+=w*e*lo**2//(den*S)
                    d+=(w*e*hi**2+den*S-1)//(den*S)
                    totals[j]=[a,b,c,d,pr+(e==1),pp+(e>1)]
                n*=p;e+=1
    out=[]
    for pair,numbers in zip(pairs,totals):
        prefix=load(pair,4)
        assert numbers[-2:]==[prefix.record['pi'],prefix.record['higher']]
        bank=prefix.sum_ticks(2)
        x,y,u,v,pr,pp=numbers
        for (l,h),(l2,h2) in zip(((x,y),(u,v)),bank):
            assert l2*S<=l*BSCALE<=h*BSCALE<=h2*S
        out.append({'D':pair,'X':max(pair)**2,'pi':pr,'higher_powers':pp,
                    'direct_S1':[x,y],'direct_S2':[u,v],'bin_S1':bank[0],'bin_S2':bank[1]})
    return {'evidence_class':'CERTIFIED_FINITE','sigma':'2','direct_scale':S,'bin_scale':BSCALE,'rows':out}
