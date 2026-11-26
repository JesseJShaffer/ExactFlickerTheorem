"""Lift the modular veto while holding the Batch 11 eight-block envelopes fixed."""
from b13_common import *
from b8_t1 import primes,setup
from math import factorial
from collections import defaultdict
SCALE=1<<40
def severity(B,R,F,v):
    P,D=B.numerator,B.denominator
    return Fraction(max(0,(D-P)*F-R*D)**2*SCALE, P*D*F*F*v)
def chart(parent,old,M,mode,cap,base,ps,miss):
    A=old['A'];n=parent['targets'];B0=Fraction(parent['Bmax']);R=parent['resonance_cap']
    oldlane={(c['block'],c['lane']):c for c in parent['results']}
    physical=4*M
    cells=[];metadata=[]
    for b in range(8):
        left=b*n//8;end=(b+1)*n//8
        for lane in range(0,physical,2):
            j=left+((lane-A)//2-left)%(2*M)
            if j>=end:continue
            parent_cell=oldlane[b,lane%420];F=parent_cell['Fmin'];u=parent_cell['Umax']
            cells.append([lane%M,F,u]);metadata.append((b,lane,1+(end-1-j)//(2*M),parent_cell))
    cells=np.asarray(cells,np.int64);nums=np.zeros(len(cells),np.int64)
    fn=native('b13_slide').solve_cells;fn.argtypes=[U,i64,I,U,I,i64,I];fn.restype=None
    fn(ps,len(ps),miss,cap,cells,len(cells),nums)
    assert int(nums.min())>0
    bounds={};classes={};threshold={}
    rows=defaultdict(lambda:[0,0,0,{}]);aggregate=0
    total_head=cap.sum(axis=1,dtype=np.int64);basehead=base.sum(axis=1,dtype=np.int64)
    assert np.all(total_head<=np.resize(basehead,M))
    for i,(block,lane,number,c) in enumerate(metadata):
        e=lane%M;F=c['Fmin'];v=int(nums[i]);oldnum=bounds.get(c['V_coupled'])
        if oldnum is None:
            oldnum=Fraction(c['V_coupled'])*SCALE;assert oldnum.denominator==1
            bounds[c['V_coupled']]=oldnum=oldnum.numerator
        assert v<=oldnum
        if F not in threshold:
            P,D=B0.numerator,B0.denominator
            threshold[F]=(max(0,(D-P)*F-R*D)**2*SCALE-1)//(P*D*F*F)
        reduction=int(basehead[e%105]-total_head[e]);aggregate+=number*reduction
        status=('11R' if e%11==0 else '11N')+('' if M==1155 else ('_13R' if e%13==0 else '_13N'))
        for key in ('all',status,str(lane%12)+'/'+status):
            group=rows[key];group[0]+=number;group[1]+=number*int(v<=threshold[F]);group[2]+=number*reduction
            if F not in group[3] or v>group[3][F][0]:group[3][F]=(v,block,lane)
    for key,(total,passes,red,worst) in rows.items():
        sf,F,v,block,lane=min((severity(B0,R,F,h[0]),F,*h) for F,h in worst.items())
        # Store a compact exact expression reference to Bmax and the binding F,V.
        classes[key]=dict(lags=total,passes=passes,delta_cap_lag_weighted=red,F=F,Vnum=v,block=block,lane=lane)
    assert classes['all']['lags']==n
    worst=classes['all'];mini=severity(B0,R,worst['F'],worst['Vnum'])
    return dict(N=old['N'],modulus=physical,odd_period=M,even_lanes=2*M,targets=n,
        Bmax=str(B0),resonance_cap=R,scale=SCALE,baseline_safety=parent['coupled_min'],safety=str(mini),
        residual=str(1-mini),sum_caps_one_period=int(total_head.sum()),sum_parent_equal_period=(M//105)*int(basehead.sum()),
        lag_weighted_reduction=aggregate,classes=classes,ownership_capacity_sha=sig(memoryview(cap)),
        cell_columns=['block-major, ascending physical even lane, skip vacant cells','Vnum'],cells=blob(nums))
def parent_envelopes(parent,old,mode,src,ps,positions,ordered,audit_ledger):
    """Construct F and the joint debit from lower donors and disjoint product rays."""
    from b10_t3 import product
    A=old['A'];width=old['width'];lo=A-width+1;count=parent['targets']
    donor=np.zeros(width,np.uint8)
    lower=primes(2*width-1,mode,setup())
    donor[(lower[lower>2]-1)//2]=1
    rough=np.zeros(width//2,np.uint8);rough[positions]=1
    semiprime=np.zeros_like(rough)
    if mode=='native':
        for owner in ps:
            p=int(owner)
            j,k=src.searchsorted([max(p,(lo+p-1)//p), (A-1)//p+1])
            addresses=(src[j:k].astype(np.int64)*p-lo)//2
            assert not semiprime[addresses].any()
            semiprime[addresses]=1
    else:semiprime[(ordered-lo)//2]=1
    F=product(donor,rough,count);debit=product(donor,semiprime,count)
    assert sig(F.astype('<i4').tobytes())==old['all_even_sha'][3]
    assert np.all(debit<=F)
    if audit_ledger is not None:
        assert mode=='audit'
        upper=rough-semiprime
        plus=donor.copy();plus[1::2]=0
        positive=product(plus,upper,count)
        witness=F-debit
        chi=2*positive.astype(np.int32)-witness.astype(np.int32)
        half=width//2
        prefix=np.r_[np.uint32(0),donor.cumsum(dtype=np.uint32)]
        lower=prefix[half:half+count]-prefix[:count]
        assert [sig(x.astype('<i4').tobytes()) for x in (lower,witness,chi,F)]==old['all_even_sha']
        up=int(upper.sum())
        for j in range(6):
            w=witness[j::6];lags=len(w);l=int(lower[j::6].sum())
            total=half*lags;u=up*lags;Wsum=int(w.sum());signed=int(chi[j::6].sum())
            audit_ledger.append(dict(N=old['N'],lags=lags,min_W=int(w.min()),signed_sum=signed,
                omc=[total,l,u,l-Wsum,total-l-u+Wsum,Wsum,signed],**rail((A+2*j)%12)))
    fmin=int(F.min());results=[]
    for c in parent['results']:
        j=c['delta_first']//2;end=c['delta_end_exclusive']//2
        u=debit[j:end:210];f=F[j:end:210]
        cf=int(f.min()) if j%6==0 else fmin
        cu=int(u.max())
        assert (cf,cu,int(u.sum(dtype=np.int64)))==(c['Fmin'],c['Umax'],c['sumU'])
        results.append(dict(c,Fmin=cf,Umax=cu))
    return dict(parent,results=results)
def compute(mode,audit_ledger=None):
    fr=sealed(B11,'t3');prev=sealed(B10,'t3');result=[]
    for par,old in zip(fr['coupled'],prev['slides'],strict=True):
        A=old['A'];z=old['z'];w=old['width'];lo=A-w+1
        src=primes(A//(z+1),mode,setup());ps=src[(src>z)&(src<=isqrt(A))]
        if mode=='native':
            rough=np.ones(w//2,np.uint8);f=native('b12_veto').rough_bank
            f.argtypes=[U,i64,i64,i64,i64,B];f.restype=None
            f(src,len(src),lo,len(rough),z,rough)
            positions=np.flatnonzero(rough);ordered=np.zeros(1,np.uint32);offset=np.zeros(1,np.int64)
        else:
            lp,gp,raw,truth=owners(lo,A-1,'audit')
            pos=np.flatnonzero(lp>z);x=(lo+2*pos).astype(np.uint32)
            assert np.all(lp[pos].astype(np.int64)*gp[pos]==x)
            assert np.all(lp[pos]<=gp[pos]) and np.array_equal(truth,lp==0)
            order=np.argsort(lp[pos],kind='stable');ordered=x[order]
            offset=np.searchsorted(lp[pos][order],np.r_[ps,int(ps[-1])+1]).astype(np.int64)
            positions=np.flatnonzero((lp==0)|(lp>z))
        par=parent_envelopes(par,old,mode,src,ps,positions,ordered,audit_ledger)
        miss=positions.searchsorted((ps.astype(np.int64)**2-lo+1)//2).astype(np.int64)
        f=native('b13_slide').slide_caps;f.argtypes=[U,i64,U,i64,i64,i64,i64,U,i64,I,U,U];f.restype=None
        for M in ([1155,15015] if old['N']<=11 else [1155]):
            cap=np.zeros((M,len(ps)),np.uint32);base=np.zeros((105,len(ps)),np.uint32)
            f(ps,len(ps),src,len(src),lo,A-1,M,ordered,int(mode=='audit'),offset,cap,base)
            if M==1155:assert np.all(cap[::11]==base[np.arange(0,M,11)%105])
            else:assert np.all(cap[::13]==cap11[np.arange(0,M,13)%1155])
            result.append(chart(par,old,M,mode,cap,base,ps,miss))
            if M==1155:cap11=cap
    return dict(slides=result,cubic=fr['cubic'])
def build():return compute('native')
def audit(frozen):
    from b11_slide import anchor
    audit_ledger=[]
    assert compute('audit',audit_ledger)==frozen
    exact=sealed(B10,'t3')['slides'];checked=0
    for r in frozen['slides']:
        old=next(x for x in exact if x['N']==r['N'])
        B0=Fraction(r['Bmax']);mod=r['modulus']
        for pt in old['exact_samples']:
            e=old['A']+pt['delta']
            key=('11R' if e%11==0 else '11N')+('' if mod==4620 else ('_13R' if e%13==0 else '_13N'))
            v=r['classes'][str(e%12)+'/'+key]
            assert severity(B0,r['resonance_cap'],v['F'],v['Vnum'])<=Fraction(pt['energy']['safety'])
            checked+=1
    for c in frozen['cubic']:
        assert anchor(c['N'],c['E'],'audit')==c and c['F']==c['W']+c['U']
        n,l,u,mis,cc,w,chi=c['omc'];assert l-w==mis and w==l+u-n+cc and abs(chi)<=w
    return dict(soundness_violations=0,full_slide_OMC_by_rail=audit_ledger,independent_exact_energy_samples=checked,cubic_fixtures=len(frozen['cubic']),target_lags=sum(c['targets'] for c in frozen['slides'] if c['odd_period']==1155),
                lifted_cells=sum(c['cells']['shape'][0] for c in frozen['slides']),
                method='independent physical LPF/GPF + divisor inclusion-exclusion, segmented cubic PA-PA masks')
