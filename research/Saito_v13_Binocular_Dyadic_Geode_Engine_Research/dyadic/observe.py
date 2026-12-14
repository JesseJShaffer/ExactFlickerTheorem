"""Post-commitment physical factor census and integer Walsh tomography."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
from math import isqrt,prod
from pathlib import Path
import json
from arithmetic import address,log_interval,LN2,primes_to
from predict import balanced

HERE=Path(__file__).resolve().parent

def fwht(sequence):
    a=list(sequence);n=len(a);assert n and not n&(n-1)
    step=1
    while step<n:
        for start in range(0,n,2*step):
            for j in range(start,start+step):
                x,y=a[j],a[j+step];a[j],a[j+step]=x+y,x-y
        step*=2
    return a

def spectrum(a):
    n=len(a);w=fwht(a);assert fwht(w)==[n*x for x in a]
    assert sum(x*x for x in w)==n*sum(x*x for x in a)
    k=n.bit_length()-1
    def reverse(x):return int(f'{x:0{k}b}'[::-1],2)
    # In sequency order the basis at ordinal s is bitreverse(gray(s)).
    order=[reverse(s^(s>>1)) for s in range(n)]
    if n<=128:
        for s,i in enumerate(order):
            v=[(j&i).bit_count()%2 for j in range(n)]
            assert sum(x!=y for x,y in zip(v,v[1:]))==s
    lower=sum(w[i]**2 for i in order[1:n//2]);upper=sum(w[i]**2 for i in order[n//2:])
    peak=max(map(abs,w[1:]))
    return w,{'coefficients':w,'dc':w[0],'ac_peak':peak,'peak_natural_modes':[i for i,v in enumerate(w) if i and abs(v)==peak],
              'sequency_AC_energy_halves':[lower,upper],'parseval_integer':lower+upper+w[0]**2}

def cross(v,w):
    # The two child halves are averaged on the same low k address bits.
    n=len(v);assert len(w)==2*n
    x=v[1:];y=w[1:n];dot=sum(a*b for a,b in zip(x,y))
    den=sum(a*a for a in x)*sum(a*a for a in y)
    return {'shared_AC_dot':dot,'squared_correlation':str(F(dot*dot,den)) if den else None,
            'sign':(dot>0)-(dot<0),'new_high_bit_AC_energy':sum(a*a for a in w[n:])}

def control_windows(n):
    r=max(2,n//3);h=[int(j<r) for j in range(n)]
    H=fwht(h);transform=[x*x for x in H];inv=fwht(transform)
    assert all(x%n==0 for x in inv)
    xor=[x//n for x in inv]
    cyc=[max(0,r-j)+max(0,r-(n-j)) for j in range(n)]
    assert min(xor)>=0 and min(cyc)>=0 and sum(cyc)==sum(xor)==r*r
    # Direct dot-products on deterministic sentinel translates check both group laws.
    for j in (0,1,n//3,n//2,n-1):
        assert xor[j]==sum(x*h[t^j] for t,x in enumerate(h))
        assert cyc[j]==sum(x*h[(t-j)%n] for t,x in enumerate(h))
    return {'box':[1]*n,'xor_autocorrelation':xor,'cyclic_autocorrelation':cyc}

def high_product(n):
    out={}
    for name,w in control_windows(n).items():
        W=sum(w);head=[p for p in primes_to(min(53,n)) if p>2];common=prod(head)
        acc={3:[0,0,0,0],5:[0,0,0,0]}
        for k in range(1,6):
            for fac in combinations(head,k):
                d=prod(fac)
                if d<=2*n:continue
                t=(n*n+2*n)//d;u=t*d-n*n
                for degree,coeff in ((3,(6,-6,5,-3)),(5,(15,-15,15,-15,14,-10))):
                    if k>degree:continue
                    actual=w[(u-1)//2] if 0<u<=2*n and u%2 else 0
                    e=coeff[k]*(actual*common-W*(common//d))
                    a=acc[degree];a[0]+=e;a[1]+=abs(e);a[2]+=e*e;a[3]+=1
        for deg,(s,l,ss,count) in acc.items():
            scale=common*W*(deg*(deg+1)//2)
            out[f'{name}/G{deg}']={'signed_per_unit':str(F(s,scale)),'L1_per_unit':str(F(l,scale)),
                'sum_squared_per_unit_squared':str(F(ss,scale**2)),'signed_square_over_sum_squares':str(F(s*s,ss)) if ss else None,'terms':count}
    return out

def mass(values):
    # Exact log2(total product) is specified by the integer product and its directed bounds.
    p=balanced(values);lo,hi=log_interval(p)
    return {'count':len(values),'log2_lo':str(F(lo,LN2[1])),'log2_hi':str(F(hi,LN2[0])),
            'product_sha256':sha256(p.to_bytes((p.bit_length()+7)//8,'big')).hexdigest()}

def case(row,prev):
    n=row['n'];L=n*n;U=n*(n+2);k=row['k'];ps=primes_to(isqrt(U))
    assert isqrt(U)==n and L.bit_length()==U.bit_length()==2*k+1
    rest=list(range(L+1,U+1));distinct=[0]*len(rest);multi=[0]*len(rest)
    owners=[0]*len(rest);pulses=[0]*n;prior_pulses=[0]*n
    previous_head=primes_to(n//2);clock=[]
    for p in ps:
        start=(-L-1)%p
        for i in range(start,2*n,p):
            m=L+i+1;assert address(m,p,n)[1]==0
            distinct[i]+=1
            if owners[i]==0:owners[i]=p
            while rest[i]%p==0:rest[i]//=p;multi[i]+=1
            if i%2==0 and p>2:
                pulses[i//2]+=1
                if p<=n//2:prior_pulses[i//2]+=1
        if p>2 and p<=n//2:
            old=(-((n//2)**2+1)*pow(2,-1,p))%p
            new=(-(L+1)*pow(2,-1,p))%p
            assert (2*new-8*old-3)%p==0 and L%p==4*((n//2)**2%p)%p
            clock.append([p,old,new])
    binary=[int(owners[2*j]==0) for j in range(n)]
    assert all((pulses[j]==0)==bool(binary[j]) for j in range(n))
    # Independent segmented square-cutoff binary label census.
    mask=bytearray(b'\1')*(2*n)
    for p in ps:
        lo=max(p*p,(L//p+1)*p)
        mask[lo-L-1::p]=bytes((U-lo)//p+1) if lo<=U else b''
    pi=sum(binary);assert pi==sum(mask)
    lower,upper=row['count_interval_exact_product'];assert lower<=pi<=upper
    species=defaultdict(list);small=defaultdict(list);slices=Counter();chiral=Counter()
    for i,(r,j,q) in enumerate(zip(distinct,multi,rest)):
        m=L+i+1
        chiral[(('lower' if m<n*(n+1) else 'seam' if m==n*(n+1) else 'upper'),m%4,owners[i])]+=1
        if r and q>1:
            d=m//q;assert 2<=d<=n<q and q*q>m
            assert (1<<(j-r))*prod(ps[:r])<=d
            species[(r,j)].append(q);small[d].append(q);slices[d]+=1
    assert [slices[d] for d in range(2,n+1)]==row['slice_counts']
    pw,pinfo=spectrum(binary);hw,hinfo=spectrum(pulses);old_hw=fwht(prior_pulses)
    assert not prev or all(hw[i]==old_hw[i]+v for i,v in enumerate(fwht([a-b for a,b in zip(pulses,prior_pulses)])))
    xcorr={'prime':cross(prev[0],pw),'pulse':cross(prev[1],hw),'pulse_old_bank_only':cross(prev[1],old_hw)} if prev else {}
    both=[q for seq in small.values() for q in seq]
    out={'evidence_class':'CERTIFIED_FINITE','n':n,'pi':pi,'k':k,
              'coverage':isqrt(U),'clock':clock,'odd_prime':pinfo,'odd_source_pulse':hinfo,
              'squared_AC_peak_over_pi':{'prime':str(F(pinfo['ac_peak']**2,pi)),'pulse':str(F(hinfo['ac_peak']**2,pi))},
              'correlations':xcorr,'high_D_controls':high_product(n),'all_mixed':mass(both),
              'species':{f'{i},{j}':mass(v) for (i,j),v in sorted(species.items())},
              'small_multipliers':{str(t):mass([q for d,seq in small.items() if d<=t for q in seq])for t in (8,32,isqrt(n))},
              'owner_partition':[[*key,c] for key,c in sorted(chiral.items())]}
    return out,(pw,hw)

def main():
    src=(HERE/'prospective.json').read_bytes();rows=[];previous=None
    for inp in json.loads(src)['rows']:
        row,previous=case(inp,previous);rows.append(row)
    payload={'evidence_class':'CERTIFIED_FINITE','forecast_sha256':sha256(src).hexdigest(),'rows':rows}
    (HERE/'receipt.json').write_text(json.dumps(payload,separators=(',',':'),sort_keys=True)+'\n')
if __name__=='__main__':main()
