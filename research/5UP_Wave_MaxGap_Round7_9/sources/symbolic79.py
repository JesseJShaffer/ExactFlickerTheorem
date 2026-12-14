#!/usr/bin/env python3
"""Divisible anchor, #125 complete Gram and #170 exact valuation matvec controls."""
import json
from itertools import combinations
from math import prod

PS=(2,3,5,7,11,13,17)

class Prefix:
    def __init__(self):
        self.tables={}
        self.ops={'base_entries':0,'base_phase_tests':0,'affine_calls':0,'affine_clips':0,'base_rank_reads':0,'memo_hits':0,'inverse_search_tests':0,'reference_entries':0,'reference_strikes':0}
        self.cache={}
    def table(self, depth, E, bilateral):
        W=prod(PS[:depth]); key=(depth,E%W,bilateral)
        if key in self.tables:
            return self.tables[key]
        a=bytearray(b'\x01')*W
        for q in PS[:depth]:
            for r in ((0,E%q) if bilateral and E%q else (0,)):
                for x in range(r,W,q):
                    a[x]=0
                    self.ops['reference_strikes' if depth>4 else 'base_phase_tests']+=1
        pref=[0]
        for x in a:
            pref.append(pref[-1]+x)
        self.ops['reference_entries' if depth>4 else 'base_entries']+=W+1
        self.tables[key]=pref
        return pref
    def direct(self, depth, E, L, U, bilateral):
        W=prod(PS[:depth]); p=self.table(depth,E,bilateral); B=p[-1]
        def upto(x):
            t,r=divmod(x+1,W)
            return t*B+p[r]
        F=upto(U)-upto(L-1) if U>=L else 0
        return F,B,W
    def inverse(self,q,W):
        for x in range(1,W):
            self.ops['inverse_search_tests']+=1
            if q*x%W==1:
                return x
        raise AssertionError('inverse')
    def count(self,d,E,L,U,bilateral):
        self.ops['affine_calls']+=1
        W=prod(PS[:d]); key=(d,E%W,L,U,bilateral)
        if key in self.cache:
            self.ops['memo_hits']+=1
            return self.cache[key]
        n=max(0,U-L+1)
        if d==4:
            F,B,W=self.direct(d,E,L,U,bilateral)
            self.ops['base_rank_reads']+=2
            ans=(F,B,W,W*F-n*B)
        else:
            q=PS[d-1];F,B,W0,D=self.count(d-1,E,L,U,bilateral)
            phases=(0,E%q) if bilateral and E%q else (0,)
            inv=self.inverse(q,W0) if bilateral else 0
            # For unilateral a=0, multiplication by an invertible q preserves divisibility.
            T=0;Ds=0;ns=0
            for a in phases:
                self.ops['affine_clips']+=1
                lo=(L-a+q-1)//q;hi=(U-a)//q
                if lo<=hi:
                    s=a*inv%W0
                    f,b,w,delta=self.count(d-1,E*inv%W0,lo+s,hi+s,bilateral)
                    assert b==B and w==W0
                    T+=f;Ds+=delta;ns+=hi-lo+1
            Bn=B*(q-len(phases));Fn=F-T;Dn=q*(D-Ds)+B*(len(phases)*n-q*ns)
            assert Dn==W*Fn-n*Bn
            ans=(Fn,Bn,W,Dn)
        self.cache[key]=ans
        return ans

def anchor_experiment():
    p=Prefix();rows=[];cycle=[]
    for d in (4,5,6):
        W=prod(PS[:d]);q=PS[d]
        for scale in (100000,1000000,10000000):
            Nd=((scale+W-1)//W)*W
            for N in (scale,Nd):
                L=N*N+1;U=N*N+2*N
                f,b,w,D=p.count(d,0,L,U,0)
                fn,bn,wn,Dn=p.count(d+1,0,L,U,0)
                assert (f,b,w)==p.direct(d,0,L,U,0)
                assert (fn,bn,wn)==p.direct(d+1,0,L,U,0)
                if 2*N%W==0:
                    assert D==0
                rows.append({'N':N,'scale':scale,'W':W,'q':q,'W_div_N':N%W==0,'W_div_2N':2*N%W==0,'F':f,'F_promoted':fn,'Delta':D,'Delta_promoted':Dn,'abs_error_before_num':abs(D),'abs_error_before_den':W,'abs_error_after_num':abs(Dn),'abs_error_after_den':wn,'contraction_num':abs(Dn),'contraction_den':q*abs(D),'contraction_defined':D!=0,'nonincrease':abs(Dn)<=q*abs(D)})
            ds=[]
            for j in range(q):
                N=Nd+j*W;L=N*N+1;U=N*N+2*N
                fn,bn,wn,Dn=p.count(d+1,0,L,U,0)
                assert (fn,bn,wn)==p.direct(d+1,0,L,U,0)
                ds.append(Dn)
            cycle.append({'scale':scale,'W':W,'q':q,'N_first':Nd,'frames':q,'sum_delta':sum(ds),'sum_abs_delta':sum(map(abs,ds)),'signed_sum_error_num':abs(sum(ds)),'signed_sum_error_den':W*q,'separate_abs_error_num':sum(map(abs,ds)),'separate_abs_error_den':W*q,'deltas':ds})
    # Two bilateral controls from actual affine shift recurrence, separate from unilateral.
    bil=[]
    for E in (518400,10000000):
        for d in (5,6,7):
            L=252;U=E//2-1
            a=p.count(d,E,L,U,1)
            assert a[:3]==p.direct(d,E,L,U,1)
            bil.append({'E':E,'depth':d,'F':a[0],'B':a[1],'W':a[2],'Delta':a[3]})
    return {'rows':rows,'cycles':cycle,'bilateral_controls':bil,'operations':p.ops,'memo_entries':len(p.cache)}

def band(p,k,n):
    return p*int(n%(p**(k+1))==0)-int(n%(p**k)==0)

def matvec_controls():
    S=[n for n in range(1,2049) if n%5 not in (0,2)]
    rows=[]
    for p in (2,3,5,7):
        for v in (0,2,6,12):
            D=12;E=p**v*(p+1);x=[(k%5)-2 for k in range(D)]
            C=[sum(n%p**k==0 for n in S) for k in range(D)]
            dL=[sum(band(p,k,n) for n in S) for k in range(D)]
            dR=[sum(band(p,k,E-n) for n in S) for k in range(D)]
            px=[0];pr=[0]
            for k in range(D):
                px.append(px[-1]+x[k]);pr.append(pr[-1]+dR[k]*x[k])
            total=pr[-1];outer=total-pr[v+1] if v+1<=D else 0
            dot=(p-1)*px[min(D,v)]-(x[v] if v<D else 0)
            y=[]
            for k in range(D):
                if k<v:
                    y.append((p-1)*dL[k]*px[k]+((p-1)*C[k]+(p-2)*dL[k])*x[k]+(p-1)*(total-pr[k+1]))
                elif k==v:
                    y.append((p-1)*dL[v]*px[v]+(-C[v]-dL[v]-dR[v])*x[v]-outer)
                else:
                    y.append(dL[k]*dot)
            left=[[band(p,k,n) for n in S] for k in range(D)]
            right=[[band(p,k,E-n) for n in S] for k in range(D)]
            dense=[sum(x[l]*sum(a*b for a,b in zip(left[k],right[l])) for l in range(D)) for k in range(D)]
            assert y==dense
            rows.append({'p':p,'v':v,'D':D,'carrier':len(S),'matvec':y,'direct_entry_product_terms':D*D*len(S),'moment_terms':3*D*len(S),'shared_prefix_updates':2*D,'linear_output_rows':D,'no_physical_credit_spent':True})
    return rows

def jordan_controls():
    rows=[]
    for fs in ((2,3,5,7),(2,3,5,7,11)):
        ds=[(prod(fs[i] for i in range(len(fs)) if m>>i&1),m) for m in range(1<<len(fs))]
        weights=[(m%7)-3 for d,m in ds]
        direct=0
        for i,(d,m) in enumerate(ds):
            for j,(e,n) in enumerate(ds):
                common=prod(fs[k] for k in range(len(fs)) if (m&n)>>k&1)
                direct+=weights[i]*weights[j]*(common*common-1)
        diag=0;terms=0
        for f,m in ds[1:]:
            J=prod(fs[k]**2-1 for k in range(len(fs)) if m>>k&1)
            tail=sum(weights[i] for i,(d,n) in enumerate(ds) if n&m==m)
            terms+=len(ds)
            diag+=J*tail*tail
        assert direct==diag and diag>=0
        rows.append({'W':prod(fs),'divisors':len(ds),'direct_gram_energy':direct,'J2_diagonal_energy':diag,'direct_pairs':len(ds)**2,'tail_subset_tests':terms,'no_physical_credit_spent':True})
    # #125 exact full-period Gram, and clipped counter-control.
    ortho=[]
    for p,q in combinations((5,7,11,13),2):
        for L,U in ((1,p*q),(100,100+p*q-2)):
            n=U-L+1;hp=U//p-(L-1)//p;hq=U//q-(L-1)//q;hpq=U//(p*q)-(L-1)//(p*q)
            g=p*q*hpq-p*hp-q*hq+n
            assert g==sum((p*int(x%p==0)-1)*(q*int(x%q==0)-1) for x in range(L,U+1))
            if n==p*q:
                assert g==0
            ortho.append({'p':p,'q':q,'L':L,'U':U,'cross_gram':g,'Qd_mod_p':(U//q)%p,'pair_hits':hpq})
    return {'jordan':rows,'orthogonal':ortho}

if __name__=='__main__':
    print(json.dumps({'anchor':anchor_experiment(),'mirrored_matvec':matvec_controls(),'jordan_orthogonal':jordan_controls(),'jet_credit_spent':0,'target_label_queries':0},sort_keys=True))
