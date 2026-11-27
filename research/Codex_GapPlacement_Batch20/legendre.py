"""Frozen-anchor source marginals and clipped, rational two-lane shell meters."""
from common20 import *
from decimal import Decimal,localcontext
from bisect import bisect_right

def enclosure(S, table, half=False):
    a=S*S+1; b=(S+1)**2 if half else (S+1)**2-1
    rows=[]
    for lane in (0,1):
        wc=[F(0),F(0)];wt=[F(0),F(0)]
        N=0;pi=0
        for t,row in enumerate(table[:,lane,:].tolist()):
            i=-(-t*S//64); j=-(-(t+1)*S//64)-1
            i+=(lane-i)%2;j-=(j-lane)%2
            if i>j:continue
            n=sum(row);c=n-row[0]; N+=n;pi+=row[0]
            assert n==(j-i)//2+1
            for v,count in ((wc,c),(wt,n)):
                v[0]+=F(count,(a+2*j)**2);v[1]+=F(count,(a+2*i)**2)
        if half and lane==0:
            N+=1
            for v in (wc,wt):
                for i in (0,1):v[i]+=F(1,b*b)
        def endpoint(x,up):
            z=x*10**45
            return (math.ceil if up else math.floor)(z)
        meter=[N*(1-wc[1]/wt[0]),N*(1-wc[0]/wt[1])]
        limits=[max(0,math.ceil(F(a*a,b*b)*meter[0])),min(N,math.floor(F(b*b,a*a)*meter[1]))]
        assert limits[0]<=pi<=limits[1]
        # Geometric midpoint g=sqrt(a*b), so g^2=a*b stays rational.
        geom=[a*b*(wt[0]-wc[1]),a*b*(wt[1]-wc[0])]
        rows.append(dict(N=N,prime=pi,all=[endpoint(v,k) for k,v in enumerate(wt)],
            comp=[endpoint(v,k) for k,v in enumerate(wc)],meter=[endpoint(v,k) for k,v in enumerate(meter)],
            geometric=[endpoint(v,k) for k,v in enumerate(geom)],integer_sandwich=limits))
    return rows

def pin(T,qa,qb):
    # A,B,AB <=2 under the shell guards. Sum A,B from separate prime columns.
    # Shared incidence cannot be negative and AB<=2 min(A,B).
    mah=min(T*2,2*min(qa,qb))
    def bounds(q):
        lo=max(q,3*q-2*T);return [q,q],[lo,2*q],min(T,q-(lo-q+1)//2)
    A=bounds(qa);B=bounds(qb)
    return dict(T=T,A=A,B=B,AB=[[0,mah],[0,2*mah]],
                lower=max(0,T-A[2]-B[2],T-qa-qb),upper=T-max((qa+1)//2,(qb+1)//2))

def run():
    fn=kernel('shell').shell
    u=ctypes.c_uint64;ptr=ctypes.c_void_p;fn.argtypes=[u,u,u,ptr,ptr];fn.restype=None
    archive=read(B19/'t1.json')
    result=[]
    for ref in archive:
        S=ref['S'];z=ref['z'];c=ref['c'];end=(S+1)**2-1
        assert end<(z+1)**4 and (c-1)*c*c<=S*S and c**3<=end<(c+1)**3
        table=np.zeros((64,2,5),np.uint64); pred=np.zeros(11+3*78,np.uint64)
        fn(S,z,c,table.ctypes.data,pred.ctypes.data)
        children=[pin(*map(int,v)) for v in pred[:9].reshape(3,3)]
        # Exterior moments use clipped source counts before imposing the head.
        # All 1155 odd slots span a whole 2310 period. Count the same wheel on the full raster.
        a=S*S+1
        allowed=sum((S-1-i)//1155+1 for i in range(1155) if math.gcd(a+2*i,2310)==1)
        pop=children[-1]['T'];outside=allowed-sum(math.gcd(a+2*i,2310)==1 for i in range(1155))
        Tupper=pop+outside; qa,qb=map(int,pred[9:11])
        cells=pred[11:].reshape(-1,3);offset=(a//30)*30
        assert np.array_equal(cells.sum(axis=0),pred[6:9])
        # Additive lower bounds on a shared frozen partition. Switching chart at
        # a cell boundary never changes its population, origin, or head.
        dp=[0]+[-1]*len(cells);charts={}
        for A in (210,840,2310,4620,30030,60060):
            v=0
            for tile in sorted(set((offset+30*i)//A for i in range(len(cells)))):
                ids=[i for i in range(len(cells)) if (offset+30*i)//A==tile]
                v+=pin(*map(int,cells[ids].sum(axis=0)))['lower']
            charts[A]=v
        for i in range(len(cells)):
            if dp[i]<0:continue
            for A in charts:
                tile=(offset+30*i)//A
                j=i+1
                while j<len(cells) and (offset+30*j)//A==tile:j+=1
                dp[j]=max(dp[j],dp[i]+pin(*map(int,cells[i:j].sum(axis=0)))['lower'])
        assert dp[-1]>=max(charts.values())
        floor=max(dp[-1],max(v['lower'] for v in children))
        Qa,Qb=[children[-1][k][0][0] for k in ('A','B')]
        qa=min(qa,Qa+2*outside);qb=min(qb,Qb+2*outside)
        envelopes=dict(T=[pop,Tupper],A=[[Qa,qa],[children[-1]['A'][1][0],2*qa]],
                   B=[[Qb,qb],[children[-1]['B'][1][0],2*qb]],
                   AB=[[0,2*min(qa,qb,Tupper)],[0,4*min(qa,qb,Tupper)]])
        assert envelopes['T'][0]<=ref['T']<=envelopes['T'][1]
        for name,index in [('A',0),('B',1),('AB',2)]:
            assert all(l<=v<=u for (l,u),v in zip(envelopes[name],ref['moments'][index][:2]))
        whole=pin(ref['T'],ref['moments'][0][0],ref['moments'][1][0]) # calibration only
        reports=[enclosure(S,table,h) for h in (False,True)]
        plus,minus=[r['prime'] for r in reports[0]]
        assert plus+minus==ref['primes']
        assert all(sum(r['prime'] for r in window)==ref['primes'] for window in reports)
        assert all(int(table[:,lane,1+2*p+(1^(lane^p))].sum())==0 for p in (0,1) for lane in (0,1))
        with localcontext() as cx:
            cx.prec=40
            aa=Decimal(S*S);bb=Decimal((S+1)**2)
            classical=str(+(bb/bb.ln()-aa/aa.ln()))
        # The signed odd-only denominator is positive here by pairing consecutive odd slots.
        # It is tiny relative to either positive-lane mass.
        def diff(n):return F(4*n+4,n*n*(n+2)**2)
        signed_den=[S//2*diff(end-3),S//2*diff(a)]
        rr=reports[0];U=10**45
        pp=[F(rr[0]['all'][i]-rr[0]['comp'][1-i],U) for i in range(2)]
        pm=[F(rr[1]['all'][i]-rr[1]['comp'][1-i],U) for i in range(2)]
        quot=[S*x/y for x in (pp[0]-pm[1],pp[1]-pm[0]) for y in signed_den]
        fixed=sum((S-1-i)//15015+1 for i in range(15015) if math.gcd(a+2*i,30030)==1)
        result.append(dict(S=S,z=z,c=c,bin_counts=table.tolist(),windows=reports,predictive=children,
          full_predictive_moments=envelopes,odd_only_candidate_count=S,fixed13_candidate_count=fixed,
          unsplit_signed_meter_integer_envelope=[math.floor(min(quot)),math.ceil(max(quot))],
          predictive_floor=floor,charts=charts,frozen_cells=cells.tolist(),chart_dp=dp,archived_whole_marginal=whole,
          oracle=ref['primes'],pi_odd_increment=plus+minus,delta4_increment=plus-minus,
          classical_x_over_log_difference=classical))
        print('shell',S,plus,minus,children[-1]['lower'],flush=True)
    # A genuinely contiguous telescope checks both coordinates against an independent sieve.
    top=513**2; sieve=bytearray(b'\1')*top;sieve[:2]=b'\0\0'
    for p in range(2,math.isqrt(top)+1):
        if sieve[p]:
            for n in range(p*p,top,p):sieve[n]=0
    accum=[0,0]
    primes=[n for n in range(3,top,2) if sieve[n]]
    for k in range(1,513):
        for n in range(k*k,(k+1)**2):
            if n>1 and n%2 and sieve[n]:accum[(n%4)//2]+=1
        assert sum(accum)==bisect_right(primes,(k+1)**2-1)
    assert accum==[sum(p%4==r for p in primes) for r in (1,3)]
    # Independently evaluate both Abel (2k+1) telescopes in finite rational arithmetic.
    for a,b in [(100,121),(101,120),(225,256),(729,784)]:
        for rail in (1,3):
            total=F(0);debit=F(0);count=0
            for k in range(a,b+1):
                if k%4==rail and sieve[k]:total+=F(1,k*k);count+=1
                if k<b:debit+=(2*k+1)*total
            assert b*b*total-debit==count
    return dict(rows=result,scale=10**45,child_odd_widths=[105,420,1155],
                telescope_1_to_512=accum)
if __name__=='__main__':save('t1.json',run())
