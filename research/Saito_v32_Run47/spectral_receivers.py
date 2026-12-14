"""Exact taper and pole-cancellation receivers; not a physical MESH-204 matrix replay."""
from replay import power

def run():
    cases=0;rows=[]
    for n in (5,9,15,24,31,45,81,97):
        for name,c in [('uniform',[1]*n),('triangular',[min(i+1,n-i) for i in range(n)]),('parabolic',[(i+1)*(n-i) for i in range(n)]),('signed',[(-1)**i*(i+1) for i in range(n)])]:
            norm=sum(x*x for x in c);C=sum(c);corr=[sum(c[j]*c[j+r] for j in range(n-r)) for r in range(n)]
            assert C*C<=n*norm and norm+2*sum(corr[1:])==C*C
            # L_eff=(norm+sum^2)/(2norm), equality exactly constant tape.
            assert ((norm+C*C)==(n+1)*norm)==(len(set(c))==1)
            for N in (n,n+3):
                x=[(13*i%17)-8 for i in range(N)];w=[(3*i%7)-2 for i in range(N)]
                lhs=sum(x[i]*x[j]*corr[abs(i-j)]*w[abs(i-j)] for i in range(N) for j in range(N) if abs(i-j)<n)
                rhs=0;diag=0
                for s in range(1-n,N):
                    inds=[i for i in range(max(s,0),min(s+n,N))]
                    rhs+=sum(x[i]*x[j]*c[i-s]*c[j-s]*w[abs(i-j)] for i in inds for j in inds)
                    diag+=sum(x[i]**2*c[i-s]**2 for i in inds)
                assert lhs==rhs and diag==norm*sum(i*i for i in x);cases+=1
            rows.append({'n':n,'taper':name,'L_eff':{'num':norm+C*C,'den':2*norm},'CS_defect':n*norm-C*C})
    pole=0
    for u in range(1,30):
        for r in range(1,30):
            # integer-cleared pole cancellation (u,r integers, identity holds over rationals).
            assert ((u*u*r+r-u*r*r-u)**2)==(u-r)**2*(u*r-1)**2;pole+=1
    return {'taper_cases':len(rows),'sliding_window_checks':cases,'pole_checks':pole,'max_taper_Leff':{'num':49,'den':1},'rows':rows,'physical_MESH204_B3603600_executed':False,'physical_matrix_margin_measured':False,'scope':'Algebraic conditional receivers only. No physical Weil kernel or Archimedean pole-tail enclosure supplied by this run.'}
