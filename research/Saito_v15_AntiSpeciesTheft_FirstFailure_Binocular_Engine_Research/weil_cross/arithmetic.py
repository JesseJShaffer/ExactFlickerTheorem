"""Integer bank + global range/clock error enclosures for physical packet prices."""
import subprocess
from math import isqrt
from fractions import Fraction as F
from analysis_tools import Q,ZERO,iv,ticks,fixed,Z,row,radius
T=4096

def table_text():
    def price(j):
        a=T+j
        return (fixed(iv.log(iv.mpf(a)/T)),isqrt((Q*Q*T)//a),isqrt((Q*Q*T)//(2*a)))
    return ''.join('%d %d %d\n'%price(j) for j in range(T))

def source_rows(exe,D,table,extra=False):
    ld=fixed(iv.log(D));l2=fixed(iv.log(2))
    s=subprocess.check_output([str(exe)]+(['--extra'] if extra else []),input=f'{D} {ld} {l2}\n'+table,text=True)
    bank={};samples=[]
    for line in s.splitlines():
        if line.startswith('A '):
            samples.append(tuple(map(int,line.split()[1:])));continue
        cell,chi,num,chiral,higher,*mom=map(int,line.split())
        assert len(mom)==8 and max(mom)<=mom[0] and 0<=higher<=num
        bank[cell,chi]=(num,chiral,higher,mom)
    from audit import verify_bank,sample_errors
    if extra:
        y,w=sample_errors(D,samples)
        return bank,{'extra_spot_checks':len(samples),'max_clock_error_ticks':y,'max_weight_error_ticks':w}
    return bank,verify_bank(D,bank,samples)

def prices(bank,rows,D,extended=False):
    qweight=Q*(1<<14)
    # Replace true y=36 log n/log D by its 56-bit clock. The chosen clock can
    # move across a spline knot. Its physical price is protected by a global
    # derivative bound on the continuous piecewise polynomial, on either side.
    height=max(sum(abs(x) for x in coef).b for coef in rows.values())
    slope=max(sum(j*abs(x) for j,x in enumerate(coef)).b for coef in rows.values())
    out={}
    for lag in (range(105) if extended else (*range(15),*range(76,105))):
        totals=[Z,Z];err=[Z,Z]
        for (cell,chi),(num,chiral,higher,mom) in bank.items():
            cm=row(rows,cell-lag);cp=row(rows,cell+lag)
            if height==0:continue
            # A clock in an adjoining cell can enter the compact support.
            if min(abs(cell-lag),abs(cell+lag))>5:continue
            coeff=[a+b for a,b in zip(cm,cp)]
            val=sum((a*b/qweight for a,b in zip(coeff,mom)),Z)
            # Read-rounded input log error <=45 ticks. The scaled clock error is <=512 ticks.
            # Point price <= ln(n)/sqrt(n) <1; direct fixed-point price error <=384 ticks.
            # Successive fractional-cell multiplications cost at most j integer ticks.
            rounding=sum((j*abs(c) for j,c in enumerate(coeff)),Z)
            # When n>=D^2, 2^floor(k/2)>D/2 and the absolute error shrinks accordingly.
            # The last multiplication accumulates 14 extra fractional bits.
            price_cap=(iv.mpf(640)/D if cell>=70 else iv.mpf(320))+iv.mpf(1)/(1<<14)
            if extended:
                scale=(iv.mpf(640)/D if cell>=73 else iv.mpf(640)/isqrt(D) if cell>=38 else iv.mpf(320))
                price_cap=scale+iv.mpf(1)/(1<<14)
            absolute=(num*(2*price_cap*height+rounding/(1<<14))+1024*slope*(iv.mpf(mom[0])/qweight+price_cap*num/Q))/Q
            for k,sign in enumerate((1,chi)):
                totals[k]-=sign*val
                err[k]+=abs(sign)*absolute
        out[lag]=[v+radius(e) for v,e in zip(totals,err)]
    return out
