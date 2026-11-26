#!/usr/bin/env python3
"""Physical Burau chain, prefix shadow cocycle, and bilateral gap intersection.
The actual project's signed local action is B_t(a,b,c)=(a+b,-tb,tb+c).
Use exact PA and K/N generation; keep linear action separate from Boolean union.
"""
from deadline import *
from bisect import bisect_right

def B(v,i,t):
    a,b,c=v[i:i+3];w=list(v);w[i:i+3]=[a+b,-t*b,t*b+c];return w

def bv(v,i,t):
    w=list(v);w[i:i+3]=burau(v[i:i+3],t);return w

def main():
    P=seed(5039);L=E0-5000;U=E1+100;xs=np.arange(L,U,dtype=np.int64);Y,_=kind(xs,P);assert np.array_equal(Y,independently(L,U,P))
    checks=Counter(); out=[]; ex=[]; chain=[]; cap=[]
    # Signed cumulative shadow counts on a physical +6 stream.
    for r in (1,5):
        lo=L+(r-L)%6;xx=np.arange(lo,U,6,dtype=np.int64);yy=Y[xx-L];pos=np.flatnonzero(yy==0);pfx=np.vstack([np.zeros(3,np.int64),np.cumsum(np.eye(3,dtype=np.int64)[yy],axis=0)])
        # Edge vector counts [x,y) so concatenation is exact. Includes initial PA.
        def edge(a,b):return tuple(map(int,pfx[b]-pfx[a]))
        gaps=np.diff(pos);vec=[edge(a,b) for a,b in zip(pos,pos[1:])];stats=Counter()
        for k in range(len(pos)-3):
            x0,x1,x2,x3=map(int,pos[k:k+4]);a,b,c=x1-x0,x2-x1,x3-x2
            v=[a,b,c];v1=B(v,0,1);assert v1==[a+b,-b,b+c]
            # t=1 swaps vertices, including signed color displacement.
            assert bv(vec[k:k+3],0,1)==[edge(x0,x2),edge(x2,x1),edge(x1,x3)];checks['physical_swap_color']+=1
            # t=-1 repeated is the unipotent translation of the internal pair.
            for h in (1,2,3):
                v1=v
                for _ in range(h):v1=B(v1,0,-1)
                assert v1==[a+h*b,b,c-h*b]
                checks['negative_unit_shear']+=1
                # First extrapolation point after x2. Only test inside next gap or at boundary.
                z=x2+h*b
                if z<=x3:
                    ch=int(yy[z]);assert (ch==0)==(z==x3)
                    stats['exact_landing' if z==x3 else 'K_notch' if ch==1 else 'N_notch']+=1
                    if z<x3:
                        # Signed vector algebra at t=-1 extrapolates the preceding *color* edge;
                        # not necessarily equal to the actual next physical segment.
                        pred=tuple(h*v for v in edge(x1,x2));act=edge(x2,z)
                        checks['color_extrapolation']+=1;stats['color_agrees']+=pred==act
                        if pred!=act and len(ex)<16:ex.append(dict(rail=r,x1=int(xx[x1]),x2=int(xx[x2]),x3=int(xx[x3]),step=h,landing=int(xx[z]),landing_type='KN'[ch-1],predicted=str(pred),actual=str(act)))
        for k in range(0,len(vec)-7,7):
            v=vec[k:k+7]
            for t in (-2,-1,1,2,3):
                # braid relation for neighboring gap triples and commutation for disjoint triples.
                assert bv(bv(bv(v,0,t),1,t),0,t)==bv(bv(bv(v,1,t),0,t),1,t)
                assert bv(bv(v,0,t),3,t)==bv(bv(v,3,t),0,t)
                checks['braid_and_disjoint_commute']+=1
            # TDM carry reads along physical gap chain, includes p^e clocks.
            start=int(xx[pos[k]]);steps=[6*int(d) for d in gaps[k:k+7]]
            for m in (5,25,125,7,49,11,121,120,720,5040):
                q,s=divmod(start,m)
                for d in steps:
                    u,s=divmod(s+d,m);q+=u
                assert (q,s)==divmod(start+sum(steps),m)
                # additive translation commutes, not physical intermediate path membership.
                q,s=divmod(start,m)
                for d in reversed(steps):
                    u,s=divmod(s+d,m);q+=u
                assert (q,s)==divmod(start+sum(steps),m);checks['tdm_commuting_endpoint']+=1
        out.append(dict(rail=r,primes=len(pos),gap_count=len(gaps),max_gap_steps=int(gaps.max()),**stats))
    # Exact common-gap intersection on each v31 stress target; evaluate gap envelopes
    # from sorted upper PA coordinates, not current PA convolution. All clips fixed.
    UPA={r:xs[(Y==0)&(xs%6==r)] for r in (1,5)}
    for label,l,u in CASES:
        a=np.arange(l|1,u,2,dtype=np.int64);ka,_=kind(a,P);a=a[(ka==0)&np.isin(a%6,[1,5])]
        for e in (0,2,4):
            base=E0+(e-E0)%6;Es=np.arange(base,E1+1,6,dtype=np.int64);loarr=np.full(len(Es),-10**18,np.int64);hiarr=np.full(len(Es),10**18,np.int64);void=np.ones(len(Es),bool);lower_pa=0
            for p in a:
                r=(e-int(p))%6
                if r not in UPA:continue
                lower_pa+=1;up=UPA[r];b=Es-p;k=np.searchsorted(up,b,side='left');assert np.all((k>0)&(k<len(up)))
                hit=up[k]==b;void &= ~hit
                # strict gap interval excludes both prime boundaries.
                loarr=np.maximum(loarr,up[k-1]+p+6);hiarr=np.minimum(hiarr,up[k]+p-6)
                checks['gap_bracket_incidences']+=len(Es)
            assert np.array_equal(void,(loarr<=Es)&(Es<=hiarr));assert np.array_equal(void,np.array([not any(Y[int(E-p)-L]==0 for p in a if (int(E-p)%6) in UPA) for E in Es]))
            for f in (e,e+6):
                ii=Es%12==f;z=void&ii
                cap.append(dict(case=label,family=f'E{f:02}',targets=int(ii.sum()),eligible_donors=lower_pa,holes=int(z.sum()),max_common_gap_steps=int(((hiarr[z]-loarr[z])//6+1).max()) if z.any() else 0))
            for j in np.flatnonzero(void):chain.append(dict(case=label,E=int(Es[j]),family=f'E{Es[j]%12:02}',gap_intersection_start=int(loarr[j]),gap_intersection_end=int(hiarr[j]),gap_steps=int((hiarr[j]-loarr[j])//6+1)))
            checks['common_gap_target_checks']+=len(Es)
    write('burau_chain_species.csv',out);write('burau_extrapolation_counterexamples.csv',ex);write('common_gap_species.csv',cap);write('common_gap_binding.csv',chain);(ROOT/'burau_audit.json').write_text(json.dumps(checks,indent=2)+'\n');print(out,checks,flush=True)
if __name__=='__main__':main()
