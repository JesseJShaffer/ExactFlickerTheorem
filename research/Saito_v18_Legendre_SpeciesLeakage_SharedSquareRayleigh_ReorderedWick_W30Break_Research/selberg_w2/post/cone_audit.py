"""Audit the exact finite-cut primal against the entire PSD inequality."""
from endpoint import *

def test(n,b,v,gs,spd):
    j=Joint(n,b)
    for c in gs['cuts']:
        j.add_square(c)
    xi,den=recover(j,gs)
    use=matrix_sum(j,xi,[1]*len(xi))
    def cone(num,scale):
        return spd.check([[scale*den*z-num*t for z,t in zip(a,k)]for a,k in zip(j.M,use)],True)
    k=1<<48
    ok=cone(1,1)
    if ok:scaled=k
    else:
        mat=np.array([[z/den for z in row]for row in use])
        maxval=eigh(mat,np.asarray(j.M,dtype=float),eigvals_only=True)[-1]
        scaled=max(0,min(k-1,int(k/maxval)-6))
        while not cone(scaled,k):
            scaled-=max(1,k>>38)
            assert scaled>=0
    amp=[sum(v[t]for t in inds)**2 for inds in j.V]
    cl=F(scaled*sum(x*a*low for x,a,(low,high)in zip(xi,amp,j.lens)),k*den*S*v[0]**2)
    _,gh=j.price(v,gs)
    assert 0<cl<=gh
    return dict(N=n,base=b,finite_primal_full_PSD=ok,full_cone_tick66=[ticks(cl),-ticks(-gh)],scale_num_2_48=scaled)

def main():
    seal();spd=Inertia();rows=[]
    try:
        for fc in json.loads((ROOT/'forecasts/F3.json').read_bytes())['rows']:
            n,b=fc['N'],fc['base']
            w=read_wit(ROOT/'selberg_w2/witness'/fc['weight_witness'])
            v=list(map(int,fc['selector_numerators']))
            pr=test(n,b,v,w['g'],spd)
            phy=read_wit(WIT/f'case_{n}_{b}.dat')
            po=test(n,b,phy['v'],phy['g'],spd)
            rows.append(dict(N=n,base=b,prospective_selector=pr,physical_selector=po))
            print(n,b,pr['finite_primal_full_PSD'],po['finite_primal_full_PSD'],flush=True)
    finally:spd.close()
    dump(ROOT/'receipts/selberg_full_cone_audit.json',dict(evidence_class='CERTIFIED_FINITE',rows=rows,convention='Separate finite retained-cut LP and full, uncut semidefinite resource. The 2^-48 proportional primal shrink is an independent outward certificate, not a full-cone optimum.'))
if __name__=='__main__':main()
