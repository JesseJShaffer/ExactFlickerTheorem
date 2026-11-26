#!/usr/bin/env python3
"""Exact multiplicative block onset and additive reflected-block routing.
No positivity premise; finite audit using the v27 source engine and v29 run words.
"""
from run_renewal import *
from marker_compile import convolution

def wave_audit():
    P=seed(5039);out=[];edges=[]
    for A in (24,120,720,5040):
        U=13*A-1;g=grid(A,P,U);audit_grid(g)
        # positive wave indices; Wave 0 supplies initial sources separately.
        c=Counter();supp=0;lp=0;powered=0;unit=0;coset=0
        for x in range(2,U+1):
            j,r=divmod(x,A)
            for p,e in g['support'][x]:
                i,u=divmod(p,A)
                if i==0 or x==p:continue
                k=x//p;assert k>=2 and j>=2*i
                assert j==k*i+(k*u)//A and k*i<=j<k*(i+1)
                assert k<=j//i
                c[i,j,'factor']+=1;supp+=1
                if p==g['lpf'][x]:
                    assert j>=i*i*A;c[i,j,'LPF']+=1;lp+=1
                if e>=2:
                    assert j>=(i*A)**e//A;c[i,j,'power']+=1;powered+=1
                if math.gcd(x,12)==1:
                    assert k>=5 and j>=5*i;c[i,j,'unit12']+=1;unit+=1
                if math.gcd(x,A)==1:
                    q=next(q for q in P if A%q!=0)
                    assert k>=q and j>=q*i;c[i,j,'factorial_coset']+=1;coset+=1
        for (i,j,kind),n in sorted(c.items()):edges.append(dict(A=A,source=i,destination=j,kind=kind,incidences=n))
        out.append(dict(A=A,physical_addresses=U-1,proper_external_factor_incidences=supp,external_LPF_incidences=lp,external_power_incidences=powered,unit12_factor_incidences=unit,factorial_coset_factor_incidences=coset,nonempty_factor_edges=sum(kind=='factor' for i,j,kind in c)))
    save('collapse_onset.csv',out);save('collapse_edges.csv',edges)
    return out

def signed_conv(A,B):
    out=Counter()
    for s in (1,-1):
        for t in (1,-1):
            a={i:s*v for i,v in A.items() if s*v>0};b={i:t*v for i,v in B.items() if t*v>0}
            for i,v in convolution(a,b).items():out[i]+=s*t*v
    return {i:v for i,v in out.items() if v}

def block_polys(S,A):
    out=defaultdict(Counter)
    for x,v in S.items():
        if v:
            i,r=divmod(x,A);out[i][r]=v
    return out

def block_convolution(F,G,A,E0,E1):
    # Only the two carry diagonals for each target quotient block.
    X=block_polys(F,A);Y=block_polys(G,A);out=Counter();calls=0;allpairs=len(X)*len(Y)
    q0=E0//A;q1=E1//A
    for i,U in X.items():
        for j in range(q0-i-1,q1-i+1):
            if j not in Y:continue
            calls+=1
            for r,v in signed_conv(U,Y[j]).items():
                q,rem=divmod(r,A);assert q in (0,1)
                E=A*(i+j+q)+rem
                if E0<=E<=E1:out[E]+=v
    return out,calls,allpairs

def derivative(F):
    M=Counter(F);M.subtract({x+6:v for x,v in F.items()});return {x:v for x,v in M.items() if v}

def marker_seams(F,A):
    X=block_polys(F,A);M=block_polys(derivative(F),A);inds=set(X)|set(M)
    for i in inds:
        Y=Counter(X.get(i,{}));Y.subtract({r+6:v for r,v in X.get(i,{}).items() if r+6<A});Y.subtract({r+6-A:v for r,v in X.get(i-1,{}).items() if r+6>=A})
        assert {r:v for r,v in Y.items() if v}==dict(M.get(i,{}))
    return len(inds)

def routing_audit():
    rs=defaultdict(lambda:defaultdict(dict));rows=defaultdict(list)
    for r in csv.DictReader((ROOT/'runs.csv').open()):
        a,n=int(r['start']),int(r['length']);rs[r['case']][r['arm']].update({a+6*j:1 for j in range(n)})
    for r in csv.DictReader((ROOT/'targets.csv').open()):rows[r['case']].append(r)
    out=[]
    for case,rr in rows.items():
        F,G=rs[case]['lower'],rs[case]['upper'];E0,E1=int(rr[0]['E']),int(rr[-1]['E']);ref={int(r['E']):int(r['ordered']) for r in rr}
        for A in (120,720):
            # fixed physical clip, all six species. A is only a coordinate width.
            W,c,allp=block_convolution(F,G,A,E0,E1)
            M,d,allm=block_convolution(derivative(F),derivative(G),A,E0,E1)
            seams=marker_seams(F,A)+marker_seams(G,A)
            assert all(W[E]==v for E,v in ref.items());nc=0
            for E,v in ref.items():
                if E-12>=E0:assert M[E]==v-2*ref[E-6]+ref[E-12];nc+=1
            out.append(dict(case=case,A=A,targets=len(rr),second_difference_checks=nc,seam_checks=seams,selected_block_products=c,all_block_products=allp,selected_marker_products=d,all_marker_products=allm))
    save('collapse_routing.csv',out);return out

if __name__=='__main__':
    w=wave_audit();r=routing_audit();print(w);print({k:sum(x[k] for x in r) for k in ('targets','second_difference_checks','seam_checks','selected_block_products','all_block_products','selected_marker_products','all_marker_products')})
