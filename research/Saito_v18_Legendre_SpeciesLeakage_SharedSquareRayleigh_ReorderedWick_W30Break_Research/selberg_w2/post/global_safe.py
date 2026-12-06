"""Global support-model converse from a rational head law and a common admissible allocation."""
from minimax import *
from collections import defaultdict

def standard_law(n,b):
    p=ROOT/'selberg_w2/primal_extra';name=f'{n}_{b}_buf1.dat'
    ids=json.loads((p/'basis_seeds'/name).read_bytes())['h']
    packed=zlib.decompress((p/'verified_vectors'/name).read_bytes()).decode().splitlines()
    den=int(packed[0],16);xx=[int(c,16)for c in packed[1].split()]
    assert len(ids)==len(xx) and all(c>=0 for c in xx)
    return den,{h:c for h,c in zip(ids,xx)if c}

def law_matrix(n,b,es,den,x):
    pats=defaultdict(int)
    for h,v in x.items():
        if gcd(h,b)>1:continue
        ix=tuple(i for i,e in enumerate(es)if h%e==0)
        pats[ix]+=v*(ln(n*n)[1]-ln(h)[0])
    # Ceiling on EACH PSD outer product gives a Loewner upper matrix.
    m=[[0]*len(es)for e in es]
    for ix,c in pats.items():
        z=ceildiv(c,den)
        for i in ix:
            for k in ix:m[i][k]+=z
    return m

def run():
    seal();rows=[];spd=Inertia()
    try:
        for row in json.loads((ROOT/'forecasts/F3.json').read_bytes())['rows']:
            n,b=row['N'],row['base'];j=Joint(n,b);wt=read_wit(WIT/f'case_{n}_{b}.dat')
            for v in wt['g']['cuts']:j.add_square(v)
            xd,law=standard_law(n,b);B=law_matrix(n,b,j.es,xd,law)
            cap=certify_upper(j,wt['global_x'],wt['global_den'],B,spd)
            exact=None
            if len(j.es)==1:
                g=read_wit(ROOT/'selberg_w2/witness'/row['weight_witness'])['g']
                j2=Joint(n,b)
                for c in g['cuts']:j2.add_square(c)
                gl,gh=j2.price([1],g);_,_,_,_,H=standard(j2.s,b)
                pr=json.loads((ROOT/'selberg_w2/primal_extra/bounds'/f'{n}_{b}_buf1.json').read_bytes())
                dl=F(int(pr['lower_tick66']),T)*H/j2.den**2;du=F(int(pr['upper_tick66']),T)*H/j2.den**2
                # Direct sum B_mu rounds only once per identical incidence pattern.
                cap=min(cap,F(B[0][0],S)/gl);exact=[ticks(dl/gh),-ticks(-cap)]
            assert cap is None or cap>=F(row['ratio_lower_tick66'],T)
            rows.append(dict(N=n,base=b,lower_tick66=row['ratio_lower_tick66'],upper_tick66=-ticks(-cap)if cap else None,scalar_refinement=exact))
    finally:spd.close()
    dump(ROOT/'receipts/selberg_global_safe.json',dict(evidence_class='CERTIFIED_FINITE',design='post-seal; verifies admissibility of rational head and mixed witnesses',rows=rows))
if __name__=='__main__':run()
