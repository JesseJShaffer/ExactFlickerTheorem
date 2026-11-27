"""Discriminant-independent point-to-ray test for propagating ordinary even orders."""
from core18 import *
from boundary18 import tables,UNIT
from balls16 import *
def run(cap=10**7,h=1024):
    t=tables(h);N=8*h
    def gap_at(D0):
        x=2*iv.pi/iv.sqrt(I(D0));a,b=ends(iv.ln(x)*h)
        l=N+math.floor(a);r=N+math.ceil(b)
        return [int(4*t[2][0][r]-t[4][1][l]),int(4*t[2][1][l]-t[4][0][r])]
    a=gap_at(cap);counter=gap_at(300_000_000)
    assert a[0]>0 and counter[1]<0
    y=iv.ln(2*iv.pi/iv.sqrt(I(cap)));lo=N+math.floor(ends(y*h)[0]);stop=N+math.ceil(ends(-iv.ln(I(2))*h)[1])
    all_lower=4*t[2][0][lo+1:stop+1]-t[4][1][lo:stop]
    assert int(all_lower.min())>0
    # Independently bracket the unique crossover on the grid (MPFR endpoint enclosures).
    pos=np.flatnonzero(4*t[2][0][:stop]-t[4][1][:stop]>0)
    neg=np.flatnonzero(4*t[2][1][:stop]-t[4][0][:stop]<0)
    jl=int(neg[-1])-N;ju=int(pos[0])-N;assert jl<ju
    ceiling=4*iv.pi**2*iv.exp(-2*hull(Q(jl,h),Q(ju,h)))
    return dict(scale=UNIT,cap=cap,at_cap=a,counter=[300000000,counter],grid_min=int(all_lower.min()),
             grid_cells=len(all_lower),log_x_critical=[str(Q(jl,h)),str(Q(ju,h))],D_critical=outer(ceiling,1))
if __name__=='__main__':
    import time
    from b18_batch import cpu
    mode=sys.argv[1]
    assert mode in ('first','replay')
    start=time.time();pc=cpu()
    value=enc(run());path=D/'t3_propagation.json'
    if mode=='first':path.write_bytes(value)
    else:assert path.read_bytes()==value
    end=time.time()
    (D/f't3_propagation_{mode}.json').write_bytes(enc(dict(sha256=sha(value),start=start,end=end,wall=end-start,cpu=cpu()-pc)))
