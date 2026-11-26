#!/usr/bin/env python3
"""v27 joint late-cell capacity. Exact CRT upper ceilings before the lower
prime/upper rough screens, and independent actual joint failures afterward."""
from fractional import *
from itertools import combinations

def evaluate(E,H,g,P):
    z=cbrt(E+10);lo=3 if H is None else max(3,E-H+1);M=E//2
    ps=[p for p in P if z<p<=math.isqrt(E-lo)];out=[]
    for u,v in combinations([u for u,b in lanes(E%12)],2):
        L=max(0,ceildiv(lo-u,12),ceildiv(lo-v,12));U=min((M-u)//12,(M-v)//12)
        if L>U:continue
        cap=0;nonzero=0
        for p in ps:
            a=(E-u)*pow(12,-1,p)%p
            for q in ps:
                if q==p:continue
                V=min(U,(E-u-p*p)//12,(E-v-q*q)//12)
                if V<L:continue
                b=(E-v)*pow(12,-1,q)%q
                r=a+p*((b-a)*pow(p,-1,q)%q);m=p*q
                n=(V-r)//m-(L-1-r)//m;cap+=n;nonzero+=int(n>0)
        i=np.arange(L,U+1,dtype=np.int64);a=12*i+u;b=12*i+v;x=E-a;y=E-b
        good=g['PA'][a]&g['PA'][b]&(g['lpf'][x]>z)&(g['lpf'][y]>z)
        bad=good&~g['PA'][x]&~g['PA'][y];assert np.all(g['lpf'][x[bad]]!=g['lpf'][y[bad]])
        assert np.all(g['Omega'][x[bad]]==2) and np.all(g['Omega'][y[bad]]==2)
        supply=int(good.sum());loss=int(bad.sum());assert loss<=cap
        out.append(dict(E=E,H=H or 0,family=f'E{E%12:02}',lower_pair=f'R{u}/R{v}',cube_cut=z,cell_count=len(i),joint_screened_donors=supply,actual_double_fail=loss,raw_CRT_cap=cap,nonempty_CRT_channels=nonzero,certified_good_cells=max(0,supply-cap),actual_good_cells=supply-loss))
    return out

def main():
    P=seed(5039);P8=promote(7,P);g=grid(40320,P8,40344);out=[]
    for E in [*range(1008,1020,2),*range(5040,5052,2),*range(7550,7562,2),*range(40320,40332,2)]:
        out+=evaluate(E,None,g,P8)
        if 720<=E<=1080:out+=evaluate(E,720,g,P8)
        if 5040<=E<=7560:out+=evaluate(E,5040,g,P8)
    write(ROOT/'joint_cell_capacity.csv',out)
    n=sum(r['certified_good_cells']>0 for r in out);print('pair records',len(out),'positive',n,'nonempty bank',sum(r['joint_screened_donors']>0 for r in out))
    print('totals (incidences across records)',{k:sum(r[k] for r in out) for k in ('joint_screened_donors','actual_double_fail','raw_CRT_cap','certified_good_cells','actual_good_cells')})
    # binding local counterexample: two distinct lower prime donors, both upper rough semiprimes.
    E=1010;aa=[61,67];bb=[E-a for a in aa]
    print('binding',E,[(a,b,g['support'][b]) for a,b in zip(aa,bb)])
    assert all(g['PA'][a] for a in aa) and all(g['Omega'][b]==2 and g['lpf'][b]>cbrt(E+10) for b in bb)
    # Newton finite difference checks: fixed source power = linear cofactor ray;
    # varying source base = degree-e polynomial, not the same operation.
    checks=0
    for A in (12,24,120,720,5040):
        for u in (1,5,7,11):
            for c in (1,5,17):
                for e in range(1,7):
                    f=[c*(A*t+u)**e for t in range(e+2)]
                    for _ in range(e):f=[y-x for x,y in zip(f,f[1:])]
                    assert f==[math.factorial(e)*c*A**e]*2;checks+=1
    # unique GPF parent attachment: independently reconstruct the RSC register
    # from the parent's support and the newly introduced prime-power source.
    attachments=0
    for n in range(2,len(g['x'])):
        p,e=g['support'][n][-1];c=n//p**e;assert g['support'][c]+[(p,e)]==g['support'][n]
        assert c*p**e==n and (c==1 or g['gpf'][c]<p)
        rho=int(e==1);ell=int(e>=3 and e%2);s=e//2-ell
        assert int(g['R'][n])==int(g['R'][c])*p**rho
        assert int(g['S'][n])==int(g['S'][c])*p**s
        assert int(g['C'][n])==int(g['C'][c])*p**ell
        attachments+=1
    (ROOT/'newton_joint_audit.json').write_text(json.dumps(dict(pair_records=len(out),positive_pair_certificates=sum(r['certified_good_cells']>0 for r in out),newton_difference_checks=checks,GPF_parent_checks=attachments),indent=2)+'\n')
if __name__=='__main__':main()
