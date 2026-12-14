"""Source-only physical prime mass bounds on a dyadic Legendre shell."""
from bisect import bisect_left, bisect_right
from functools import lru_cache
from math import isqrt, prod
from pathlib import Path
import json
from arithmetic import log_interval, SCALE, fine_price, address, primes_to

HERE=Path(__file__).resolve().parent

def bank(n):
    top=n*(n+2)//2
    c=1
    while (c+1)**3<=top:c+=1
    head=primes_to(c)
    p=c+1
    while any(p%a==0 for a in head):p+=1
    assert c**3<=top<p**3 and top//p<p*p
    # Source candidates below P² are decided entirely by the announced head.
    cap=max(n,top//p);assert cap<p*p
    mark=bytearray(cap+1)
    for a in head:
        mark[a*a::a]=bytes([1])*max(0,(cap-a*a)//a+1)
    sources=[a for a in range(2,cap+1) if not mark[a]]
    return c,p,head,sources

def count_sources(lo,hi,c,p,head,sources):
    candidates=bytearray(b'\1')*(hi-lo+1)
    for a in head:
        start=max(a*a,((lo+a-1)//a)*a)
        if start<=hi:candidates[start-lo::a]=bytes((hi-start)//a+1)
    rough=[lo+i for i,v in enumerate(candidates) if v]
    pairs=0
    for i in range(bisect_left(sources,p),bisect_right(sources,isqrt(hi))):
        a=sources[i];bottom=max(a,(lo+a-1)//a);top=hi//a
        if bottom<=top:pairs+=bisect_right(sources,top)-bisect_left(sources,bottom)
    count=len(rough)-pairs;assert 0<=count<=len(rough)
    return rough,pairs,count

def balanced(factors):
    factors=list(factors)
    if not factors:return 1
    while len(factors)>1:
        values=[a*b for a,b in zip(factors[::2],factors[1::2])]
        if len(factors)%2:values.append(factors[-1])
        factors=values
    return factors[0]

def shell(n, save_details=False):
    L=n*n;U=n*(n+2);c,p,head,sources=bank(n)
    known=[];small_exponents={};species_inputs=[];price_lo=price_hi=0
    for a in sources[:bisect_right(sources,n)]:
        e=0;j=a
        while j<=U:
            e+=U//j-L//j;j*=a
        small_exponents[a]=e
        if e:
            known.append(a**e)
            pl,ph=log_interval(a);price_lo+=e*pl;price_hi+=e*ph
    assert small_exponents[2]==2*n-1
    upper=[];lower=[];mixed=0;pairtotal=0;slicecounts=[];cap_data=[]
    for d in range(2,n+1):
        lo=L//d+1;hi=U//d
        rough,pairs,count=count_sources(lo,hi,c,p,head,sources)
        if count:
            upper.extend(rough[-count:]);lower.extend(rough[:count])
        mixed+=count;pairtotal+=pairs
        slicecounts.append(count)
        if save_details:cap_data.append((lo,hi,len(rough),count))
    residual,rem=divmod(balanced(range(L+1,U+1)),balanced(known));assert rem==0
    largest=balanced(upper);smallest=balanced(lower)
    # Lower bound via least t with U^t times the upper mixed product reaching residual.
    a=0;b=2*n
    while a<b:
        q=(a+b)//2
        if largest*U**q>=residual:b=q
        else:a=q+1
    lb=a
    assert largest*U**lb>=residual and (lb==0 or largest*U**(lb-1)<residual)
    # A second (upper) count from lower mixed product and the minimal target address L+1.
    lo=0;hi=2*n+1
    while lo+1<hi:
        mid=(lo+hi)//2
        if smallest*(L+1)**mid<=residual:lo=mid
        else:hi=mid
    from hashlib import sha256
    def fingerprint(x):return sha256(x.to_bytes((x.bit_length()+7)//8,'big')).hexdigest()
    ticks_lo=sum(fine_price(x,5)[0] for x in range(L+1,U+1));ticks_hi=sum(fine_price(x,5)[1] for x in range(L+1,U+1))
    small_lo=sum(fine_price(a,5)[0]*e for a,e in small_exponents.items());small_hi=sum(fine_price(a,5)[1]*e for a,e in small_exponents.items())
    pu=sum(fine_price(x,5)[1] for x in upper);pl=sum(fine_price(x,5)[0] for x in lower)
    tick_lb=max(0,-(-(ticks_lo-small_hi-pu)//fine_price(U,5)[1]))
    result={'evidence_class':'CERTIFIED_FINITE','n':n,'k':n.bit_length()-1,'C':c,'P':p,'support':[L+1,U],
            'mixed_count_aggregate':mixed,'forced_pair_count':pairtotal,'slice_counts':slicecounts,
            'known_source_valuations':small_exponents,'total_valuation_of_two':small_exponents[2],'binomial_two_valuation':small_exponents[2]-(2*n-(2*n).bit_count()),
            'count_interval_exact_product':[lb,lo],'residual_product_sha256':fingerprint(residual),
            'mixed_extreme_products_sha256':[fingerprint(smallest),fingerprint(largest)],
            'binocular_target_binary_ticks_1_over_32':[ticks_lo-small_hi-pu,ticks_hi-small_lo-pl],
            'binocular_count_lower':tick_lb,'target_label_queries':0}
    if save_details:return result,cap_data,residual
    return result

def write():
    rows=[shell(1<<k) for k in range(5,16)]
    assert all(row['binomial_two_valuation']==0 for row in rows)
    obj={'evidence_class':'CERTIFIED_FINITE','stage':'source_only','rows':rows}
    (HERE/'prospective.json').write_text(json.dumps(obj,sort_keys=True,separators=(',',':'))+'\n')
if __name__=='__main__':write()
