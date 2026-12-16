"""Finite checks for the original #053 read. Decimal log evaluations are diagnostic only."""
from decimal import Decimal as D, localcontext
from replay_height import frozen,pulse,prod,Counter,Q,json

def supports(bank,L):
    # Each active set has one largest contributor. Larger supersets of a
    # clipped set have zero height. The bank loop is strictly finite.
    terms=[((),1,L,D(1))]
    for p in bank:
        extra=[]
        for S,v,h,w in terms:
            d=v*p
            t=L-D(d).ln()
            if t>0:extra.append((S+(p,),d,t,w/(p-1)))
        terms.extend(extra)
    return terms

def run(n,b,c,ops):
    B=frozen(b)
    L=D(c).ln()*D(9999999)/10000000
    terms=supports(B,L)
    assert terms==supports(frozen(c),L)
    logs={p:D(p).ln() for p in B}
    M=[sum(w*(h/L)**j for _,_,h,w in terms) for j in range(1,6)]
    J=sum(w*h for _,_,h,w in terms)
    rows=Counter()
    K=sum(w*h*h for _,_,h,w in terms)-sum(
        sum(w*min(logs[p],h)**2 for S,_,h,w in terms if p not in S)/p for p in B)
    def f(S,x):return prod(1-p if pulse(p,x) else 1 for p in S)
    L0=n*n
    for x in range(L0+1,L0+2*n+1):
        hit=[p for p in B if pulse(p,x)]
        read=sum(w*h*f(S,x) for S,_,h,w in terms)
        alt=sum(w*h*prod(1-p*(x//p-(x-1)//p) for p in S) for S,_,h,w in terms)
        assert alt==read
        for p in hit:
            co=sum(w*min(h,logs[p])*f(S,x//p) for S,_,h,w in terms if p not in S)
            assert abs(co-read)<D('1e-48')
            ops['quotient_strike_read']+=1
        rows['M']+=int(not hit)
        rows['strike']+=len(hit)*read*read
        rows['refund']+=max(len(hit)-1,0)*read*read
        rows['energy']+=read*read
        ops['comb_addresses']+=1
    actual=rows['energy']-rows['strike']
    assert abs(rows['M']*J**2-rows['refund']-actual)<D('1e-44')
    assert abs(actual-2*n*K)<=c*c+2*b*c*c
    return dict(n=n,b=b,c=c,M=rows['M'],support=len(terms),moments=list(map(str,M)),
                flow=str(K),physical=str(actual),refund=str(rows['refund']),clip=str(actual-2*n*K))

def main():
    ops=Counter()
    with localcontext() as ctx:
        ctx.prec=60
        runs=[run(*u,ops) for u in [(95,5,4),(210,7,6),(1030,12,9),(3500,20,13)]]
    integral=-Q(1,8)-Q(293,1800)+Q(3,8)-Q(1,10)+Q(1,72)
    assert integral==Q(1,900)
    assert (1+Q(155,16000))**16>Q(70000000,59999994)
    return dict(all_checks_ok=True,integral=str(integral),native_operator_receipts=ops,runs=runs,
        scope="Below analytic onset. Decimal reads test symmetries. Exact price and flow bounds are Lean statements.")
if __name__=='__main__':
    assert __debug__
    print(json.dumps(main(),sort_keys=True,separators=(',',':')))
