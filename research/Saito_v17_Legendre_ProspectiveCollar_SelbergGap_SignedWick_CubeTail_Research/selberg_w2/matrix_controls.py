"""Exact moment identifiability experiment and universal support-safe matrix certificates."""
from spectral_post import *
from wick_price import rough_tree,cube_floor

def certify(bl,bh,gl,gh,spd):
    m,e=eigh(floattable(bl),floattable(gl),check_finite=True)
    v,d=vec(e[:,-1])
    r=F(bil(v,bl,v),bil(v,gh,v));low=ticks(r);hi=low+1
    while not spd([[hi*g-T*h for g,h in zip(x,y)] for x,y in zip(gl,bh)]):hi=low+(hi-low)*2
    return {'rho_ticks_2^-66':[str(low),str(hi)],'witness':[str(k) for k in v]}

def switch_check(spd):
    rec=json.loads((ROOT/'selberg_w2'/'identifiability.json').read_text());n=rec['N'];s=Support(n);v,_=caps(n);a,b=rec['left'],rec['right']
    spec,gl,gh=gram_cap(n,2,None,v);k=len(spec)
    pm={h:F(int(l),int(u)) for h,l,u in rec['primal']};den=1
    assert all(pm.get(d,0)<=v[d] for d in range(2,n+1))
    for p in pm.values():den=lcm(den,p.denominator)
    qs=[]
    for side in [0,1]:
        if side:pm[b]=pm.pop(a)
        bl=[[0]*k for _ in spec];bh=[[0]*k for _ in spec]
        for h,x in pm.items():
            if gcd(h,2)>1:continue
            lo=ln(s.l)[0]-ln(h)[1];hi=ln(s.l)[1]-ln(h)[0]
            mul=int(x*den)
            ix=[i for i,t in enumerate(spec) if h%t==0]
            for i in ix:
                for j in ix:
                    bl[i][j]+=mul*lo;bh[i][j]+=mul*hi
        bl=[[v//den for v in row] for row in bl];bh=[[ceildiv(v,den) for v in row] for row in bh]
        # Entrywise errors introduced by division must be paid in an isotropic ball.
        for j in range(k):bl[j][j]-=k;bh[j][j]+=k
        qs.append(certify(bl,bh,gl,gh,spd))
    assert int(qs[1]['rho_ticks_2^-66'][1])<int(qs[0]['rho_ticks_2^-66'][0])
    return {'N':n,'base':2,'source':'SYM(7/8) nonnegative head laws reproducing all actual raw visible frequencies, not physical shell arrangements',
            'same_G_cap':True,'moved_units':2,'from':a,'to':b,'B11_decrease':'2 log(19/17)','law_at_left':qs[0],'law_at_right':qs[1]}

def safe_row(n,b,v,s,laws,spd):
    es,gl,gh=gram_cap(n,b,None,v);Q=2*n;L=n*n;V=L+4*n
    z,y,ell=laws
    M=[[s.row(lcm(i,j)) for j in es] for i in es]
    # On the whole abstract BUF(1) domain the weight is zero off rail.
    # On z-rough small heads e1 is the entire incidence vector, and log h<=log n.
    # On all other heads log h<=log V; the full raw Gram upper bounds wheel-Gram.
    lo=ln(L)[0]-ln(V)[1];hi=ln(L)[1]-ln(V)[0]
    c=(ln(V)[0]-ln(n)[1])*max(0,ell)
    bl=[[r*lo for r in row] for row in M];bh=[[r*hi for r in row] for row in M]
    bl[0][0]+=c;bh[0][0]+=c
    ck=certify(bl,bh,gl,gh,spd)
    if n<=8192:
        low=L-2*n;high=V;checks=0
        # Only scalar pattern inequalities need enumeration. The resulting lower
        # bound for every vector follows from PSD outer products and G-base≤G-raw.
        for loh,hih in ((1,n),(low+1,high)):
            for h,fs in domain(n,loh,hih):
                ds=divisors(fs,Q);qsum=sum(y.get(d,0) for d in ds)
                rough0=h<=n and (not fs or fs[0]>z)
                assert qsum<=int(rough0)
                if rough0:assert gcd(h,b)==1 and all(h%e for e in es[1:])
                checks+=1
    return {'N':n,'base':b,'raw_period_max':s.max_period,'large_collar_threshold':V,'small_rough_lower':max(0,ell),
            'cube_z':z,'abstract_profiles_exhaustively_checked':checks,'target_label_queries':s.target_label_queries,**ck}

def main():
    spd=Inertia()
    try:
        other=switch_check(spd);rows=[]
        for n in [128,256,512,1024,2048,4096,8192]:
            v,s=caps(n);V=n*n+4*n;low=n*n-2*n;z=cube_floor(V);law=rough_tree(s,z)
            for p in primes(n):
                if p*n>low:law[p]=law.get(p,0)-1
            ell=sum(t*s.row(j) for j,t in law.items())
            for b in (1,2,6,30):rows.append(safe_row(n,b,v,s,(z,law,ell),spd))
        dump(ROOT/'receipts'/'selberg_safe_matrix.json',{'evidence_class':'CERTIFIED_FINITE','model':'a certified quadratic minorant of the full budget; optimization of the aggregate majorant separately depends on the selector','moment_switch':other,'rows':rows})
        print(other)
    finally:spd.close()
if __name__=='__main__':main()
