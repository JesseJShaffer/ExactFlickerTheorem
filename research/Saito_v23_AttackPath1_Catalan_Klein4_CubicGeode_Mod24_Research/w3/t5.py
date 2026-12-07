"""Physical prime-cofactor sets, #116 local and cumulative recurrence, and exact covariance."""
from fractions import Fraction as F
from math import isqrt,prod
import numpy as np

ELLS=(5,7,11,13,17,19,23)
STUDY=(128,1024,8192,65536,524288,2097152)
NAMES=('T','C','T_interior','C_first_three','T_seam','C_last','T_shared_seed','C_shared_seed')

def bank(n):
    flags=bytearray([1])*(n+1);flags[:2]=bytes(2)
    for q in range(2,isqrt(n)+1):
        if flags[q]:flags[q*q::q]=bytes((n-q*q)//q+1)
    return np.flatnonzero(np.frombuffer(flags,dtype=np.uint8))

def det(m):
    a=[r.copy() for r in m];sgn=1;prev=1
    for k in range(len(a)-1):
        if a[k][k]==0:
            t=next((j for j in range(k+1,len(a)) if a[j][k]),None)
            if t is None:return 0
            a[k],a[t]=a[t],a[k];sgn=-sgn
        pivot=a[k][k]
        for i in range(k+1,len(a)):
            for j in range(k+1,len(a)):
                n=pivot*a[i][j]-a[i][k]*a[k][j];assert n%prev==0;a[i][j]=n//prev
        prev=pivot
    return a[-1][-1]*sgn

def gram(rows):
    data=[[r[3] for r in v[:7]] for v in rows];N=len(rows);c=[sum(v[j] for v in data) for j in range(7)];absolute=[sum(abs(v[j]) for v in data) for j in range(7)]
    G=[[sum(v[i]*v[j] for v in data) for j in range(7)] for i in range(7)]
    V=[[N*G[i][j]-c[i]*c[j] for j in range(7)] for i in range(7)]
    # Independent pair-difference covariance, includes each unordered anchor pair once.
    for i in range(7):
        for j in range(7):assert V[i][j]==sum((x[i]-y[i])*(x[j]-y[j]) for a,x in enumerate(data) for y in data[:a])
    principal=lambda M:[det([r[:k] for r in M[:k]]) for k in range(1,8)]
    dg,dv=principal(G),principal(V);assert all(d>=0 for d in dg+dv)
    # (B*C7 - A*C0) = sum_i w_i J_i. These coefficients refer to the 7 requested masks.
    w=[prod(p-1 for p in ELLS[:i])*prod(p-2 for p in ELLS[i+1:]) for i in range(7)]
    numer=[sum(b*y for b,y in zip(w,row)) for row in data]
    assert all(z==row[6][4] for z,row in zip(numer,rows))
    energy=sum(w[i]*G[i][j]*w[j] for i in range(7) for j in range(7));assert energy==sum(x*x for x in numer)
    total=sum(numer);box=sum(x*a for x,a in zip(w,absolute));sq=N*energy;assert total*total<=sq and abs(total)<=box
    return dict(anchor_n=N,ell=list(ELLS),column_net=c,column_l1=absolute,cancellation=[str(1-F(abs(x),a)) if a else None for x,a in zip(c,absolute)],
       gram=G,centered_gram_numerator=V,centered_population_variance=[str(F(V[i][i],N*N)) for i in range(7)],leading_minors=dg,centered_leading_minors=dv,
       positive_definite=all(i>0 for i in dg),centered_positive_definite=all(i>0 for i in dv),weights=w,B=prod(p-1 for p in ELLS),
       coupled_net=total,uncoupled_l1=box,squared_Cauchy_bound=sq,beats_l1_squared=sq<box*box,
       upper_integer_sqrt=isqrt(sq)+(isqrt(sq)**2!=sq),per_anchor_energy=energy,
       total_centered_energy_numerator=N*energy-total*total,centered_population_variance_cumulative=str(F(N*energy-total*total,N*N)))

def pricing(active,lower,gap,earlier,q,P,depth=None):
    C0=int(active.sum());C=C0;A=B=1;E=0;out=[]
    opposite=2*lower+gap-q*P if depth is not None else None
    for ell in earlier:
        # p,q > ell. Only the opposite arm of q*p may be struck. Both mod-3 orientations are retained.
        rejected=((lower%ell==0)|((lower+gap)%ell==0))&active
        M=int(rejected.sum());j=C-(ell-1)*M;E=(ell-2)*E+B*j;A*=ell-2;B*=ell-1
        if depth is not None and ell in ELLS:
            m=[C,M]+[int((((opposite%(ell**e))==0)&active).sum()) for e in (2,3)]
            cells=[ell*m[e]-m[e-1] for e in (1,2,3)];assert cells[0]+j==M
            depth.extend(cells)
        out.append([ell,C,M,j,E,int(M>(C+ell-2)//(ell-1))]);C-=M;assert B*C-A*C0==E
        active=active&~rejected
    return out

def measure():
    allps=bank(24*2*max(STUDY)//29+10);anchors=[int(q) for q in allps if 29<=q<=137];assert len(anchors)==24
    frames=[]
    for b in STUDY:
        L=24*b;U=48*b;raw={name:[] for name in NAMES};rot={str(s):{'T':0,'C':0} for s in (0,6,12,18)}
        depths={'T':[],'C':[]}
        for q in anchors:
            earlier=[int(ell) for ell in allps[:34] if 5<=ell<q];ii=int(np.searchsorted(allps,max(q+1,(L-4)//q)));jj=int(np.searchsorted(allps,(U+4)//q,side='right'))
            P=allps[ii:jj];n=q*P;lt=n-np.where(n%6==1,2,0);lc=n-np.where(n%6==5,4,0)
            t=(L<=lt)&(lt<U);c=(L<=lc)&(lc<U);st=lt%24==23;sc=lc%24==19
            specs=((t,lt,2),(c,lc,4),(t&~st,lt,2),(c&~sc,lc,4),(t&st,lt,2),(c&sc,lc,4),(t&c,lt,2),(t&c,lc,4))
            for name,(use,lo,h) in zip(NAMES,specs):
                dv=[] if name in depths else None
                steps=pricing(use,lo,h,earlier,q,P,dv);raw[name].append(steps)
                if dv is not None:assert len(dv)==21;depths[name].append(dv)
                if name in ('T','C') and b in (128,1024):
                    # Entire independent cofactor mask from an actual scalar set and both physical arms.
                    scalar={int(p) for p,yes in zip(P,use) if yes}
                    for ell,before,M,j,E,flag in steps:
                        strikes=set()
                        for p in scalar:
                            m=q*p
                            if name=='T':other=m+2 if m%3==2 else m-2
                            else:other=m+4 if m%3==1 else m-4
                            if other%ell==0:strikes.add(p)
                        assert len(scalar)==before and len(strikes)==M;scalar-=strikes
            for origin in (0,6,12,18):
                for name,use,lo,h,slot in [('T',t,lt,2,23),('C',c,lc,4,19)]:
                    # Matched three-of-four lane control, with excluded phase cycled among all four pairs.
                    select=use&((lo-origin)%24!=slot)
                    steps=pricing(select,lo,h,earlier,q,P)
                    rot[str(origin)][name]+=sum(s[5] for s in steps)
        assert all(sum(len(x) for x in rows)==444 for rows in raw.values())
        summary={key:dict(r3=sum(s[5] for row in rows for s in row),tests=444,
                seven_r3=sum(s[5] for row in rows for s in row[:7]),seven_tests=168,gram=gram(rows)) for key,rows in raw.items()}
        # Save all arithmetic inputs; the deterministic cumulative E trace compresses to per-step integers.
        deep={}
        for key,X in depths.items():
            n=len(X);y=[row[6][4] for row in raw[key]];c=[sum(r[i] for r in X) for i in range(21)]
            G=[[sum(r[i]*r[j] for r in X) for j in range(21)] for i in range(21)]
            centered=[[n*G[i][j]-c[i]*c[j] for j in range(21)] for i in range(21)]
            d=[det([row[:k] for row in G[:k]]) for k in range(1,22)];dc=[det([row[:k] for row in centered[:k]]) for k in range(1,22)]
            assert all(v>=0 for v in d+dc)
            # Fixed nonadaptive one-channel predictor. Select the first 12 q in increasing order for training;
            # fit the centered covariance of each depth-two source against the seven-mask cumulative discrepancy.
            # Each coefficient uses only training observations. Score the remaining 12 anchors as a separate check.
            err=[];train=12;my=F(sum(y[:train]),train);baseline=sum((a-my)**2 for a in y[train:])
            for i in range(1,21,3):
                mx=F(sum(r[i] for r in X[:train]),train);var=sum((r[i]-mx)**2 for r in X[:train]);cov=sum((r[i]-mx)*(a-my) for r,a in zip(X[:train],y[:train]));b0=cov/var if var else F(0)
                mse=sum((a-my-b0*(r[i]-mx))**2 for r,a in zip(X[train:],y[train:]))
                err.append(dict(ell=ELLS[i//3],slope=str(b0),test_SSE=str(mse),strict_test_improvement=mse<baseline))
            deep[key]=dict(channels=[[e,d] for e in ELLS for d in (1,2,3)],physical_opposite_arm_before_ell=True,per_anchor_X=X,gram=G,centered_numerators=centered,leading_minors=d,centered_leading_minors=dc,positive_definite=all(v>0 for v in d),centered_positive_definite=all(v>0 for v in dc),test_mean_SSE=str(baseline),train_q=anchors[:train],test_q=anchors[train:],held_out_depth2_model=err)
        frames.append(dict(depth_band=deep,window=[L,U],first_wave=b,wave_count=b,summary=summary,rotated_three_lane_r3=rot,steps=raw))
    return dict(evidence_class='POST_OPENING_EXACT_PRIME_COFACTOR_SETS',anchors=anchors,step_fields=['ell','C_before','M','J','E','R3'],
         orientation='Fixed physical lower-arm window [L,U). Prime p>q. T: lower m-2 if m=1 mod3, else m. C: lower m-4 if m=2 mod3, else m.',frames=frames)
