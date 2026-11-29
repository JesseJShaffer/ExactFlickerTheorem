"""Verified literal-width sections and unconditional analytic brackets for the remaining supports."""
from weil23 import *
from math import isqrt
from hashlib import sha256

def frontier(low,row,shape,key,dim):
    """Extend an integer Rayleigh upper witness by zeros. Bound the unresolved tail by row sum."""
    m=row['M']; n=horizon(key,dim); c=STEPS[key][1]
    b={'Fejer':Q(1,3),'Hann':Q(3,8),'B3':Q(151,1260),'Sonine':Q(8,15)}[shape]
    s=ORDERS[shape]
    coerc=6*b*Q(3,5)**(2*s)
    bound_tail=Q(952*c*c*(dim+2)*(isqrt(n)+1),10000)+6*dim
    out={}
    for disc,idx in zip(DS,COLS):
        # First-column absolute bound, doubled for both sides of the diagonal.
        head=sum(2*max(abs(r[2*idx]),abs(r[2*idx+1])) for r in low)
        lo=-ceil(UNIT*(Q(head,GRID)+bound_tail)/coerc)
        short=row['spectra'][str(disc)]['D_over_w']['intersect_scaled_D']
        out[str(disc)]=dict(width_support_bound=[lo,short[1]],certified_head_diameter=m-1,
                near_absolute_column_row_upper_numerator=head,coercivity=[coerc.numerator,coerc.denominator])
    return out

def run(replay=False):
    base=json.loads((HERE/'weil23.json').read_bytes())['rows']
    lookup={(r['model'],r['shape'],r['M']):r for r in base}
    out=[]; analytic=[]
    for key,m in [('w008',256),('w012',160)]:
        for s in SHAPES:
            low=[list(map(int,r.split())) for r in (TABS/f'{key}_{m}_{s}.tab').read_bytes().splitlines()]
            row=one(low,bounds(key),m,s,lookup[key,s,128])
            row.update(model=key,support_ceiling=horizon(key,m))
            out.append(row)
            for dim in DIMS:
                if dim<=m:continue
                analytic.append(dict(model=key,M=dim,shape=s,ceiling=horizon(key,dim),
                                     signed_bounds=frontier(low,row,s,key,dim)))
    obj=dict(unit=UNIT,column_grid=GRID,pivot_denominator=UNIT*GRID*PREC**2,measured=out,analytic_tail=analytic)
    data=(json.dumps(obj,sort_keys=True,separators=(',',':'))+'\n').encode()
    put(HERE/'weil23_frontier.json',data,replay)
    print('weil23_frontier.json',sha256(data).hexdigest(),flush=True)

if __name__=='__main__':run('--replay' in sys.argv)
