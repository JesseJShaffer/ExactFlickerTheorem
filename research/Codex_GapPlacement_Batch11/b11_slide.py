"""Cubic-carrier/ambient bridge and v39 common-clip max-step fixtures."""
from b11_common import *
from b8_t1 import primes,setup
from b10_t3 import omc,field,product
from math import factorial
def pair_field(E,a,b,mode):
    # Odd lower endpoints are inclusive. The reflected upper chart is reversed.
    lp,lg,lr,truth=owners(a,b,mode)
    up,ug,ur,peer=owners(E-b,E-a,mode)
    L=lp==0 if mode=='native' else truth.astype(bool)
    U=up[::-1]==0 if mode=='native' else peer[::-1].astype(bool)
    points=a+2*np.flatnonzero(L&U)
    chi=2*int((points%4==1).sum())-len(points)
    return lp,up[::-1],ug[::-1],L,U,points,omc(len(L),L.sum(),U.sum(),len(points),chi),[sig(memoryview(x)) for x in (lp,lg,lr,up,ug,ur)]
def ambient(start,end,z,p):
    v=p[(p>z)&(p<=isqrt(end))].astype(np.int64)
    low=np.maximum(v,(start+v-1)//v);high=end//v
    n=np.maximum(0,p.searchsorted(high,'right')-p.searchsorted(low,'left'))
    return int(n.sum()),sig(np.column_stack([v,n]).astype('<i8').tobytes())
def anchor(N,E,mode):
    A=factorial(N) if N>=10 else E
    z=root(A,3);w=(A//12)//2*2
    last=E-A+w-1;first=max(3,E-A+1)
    highs=E-first;lows=E-last
    src=primes(max(isqrt(E),E//(z+1)+1),mode,setup())
    C,ds=ambient(lows,highs,z,src);Ca,da=ambient(E//2+1,E-1,z,src)
    # The clipped bank can omit the unit donor without changing PA or cubic F.
    stable=E-A
    totals=[0]*7;U=F=0;owners_hash=[]
    for a in range(first,last+1,4_000_000):
        b=min(last,a+3_999_998)
        _,lp,gp,pa,pr,x,t,d=pair_field(E,a,b,mode)
        rough=(lp==0)|(lp>z);q=(lp>z)&pa
        coords=E-a-2*np.arange(len(lp),dtype=np.int64)
        assert np.all(coords[q]//lp[q]==gp[q])
        assert np.all(coords[q]==lp[q].astype(np.int64)*gp[q]) and np.all(lp[q]<=gp[q])
        U+=int(q.sum());F+=int((pa&rough).sum())
        owners_hash.append(d);totals=[v+w for v,w in zip(totals,t)]
    W=totals[5]
    assert W+U==F and U<=C<=Ca and (z+1)**3>A
    if stable==0:
        # The upper odd slot with lower a=1 participates in the OMC carrier.
        l,g,r,truth=owners(A-1,A-1,mode)
        q=int(l[0]==0)
        totals[0]+=1;totals[2]+=q;totals[4]+=1-q
    return dict(N=N,E=E,A=A,z=z,width=w,lower=[stable+1,stable+w-1],
                upper=[A-w+1,A-1],F=F,W=W,U=U,slack=F-W-U,
                ambient_clip=C,ambient_half=Ca,ambient_excess=C-U,ratio_clip=ratio(U,C),ratio_half=ratio(U,Ca),
                omc=totals,owners=owners_hash,ambient_digests=[ds,da],**rail(E%12))
def seams(N,E,mode):
    D=120
    # A reflected prior sliver [a,b] is retained inside the next chart. Both
    # seams move inward by Delta, with all measurements made on the same E.
    prior=max(9,((E//20)//2)*2+1);end=prior+min(36000,E//24//2*2)-2
    result=[]
    for shift in range(0,12,2):
        target=E+shift
        _,_,_,_,_,points,_,_=pair_field(target,prior,end,mode)
        G=int(np.diff(points).max()) if len(points)>=2 else None
        gl=gr=D
        a,b=prior+gl,end-gr
        i=int(points.searchsorted(a,'right'));j=int(points.searchsorted(b))
        bracket=bool(i>0 and j<len(points))
        attained=bracket and G is not None and gl+gr+G<end-prior
        assert not attained or i<j
        _,_,_,_,_,_,t,sh=pair_field(target,a,b,mode)
        result.append(dict(N=N,E=target,prior=[prior,end],clip=[a,b],g_L=gl,g_R=gr,G=G,span=b-a,
                           bracket=bracket,exact_gate=attained,symmetric_gate=bool(bracket and G is not None and gl<=2*G and 5*G<end-prior),
                           interior_hits=j-i if i<=j else 0,first_hit=int(points[i]) if i<j else None,
                           omc=t,owners=sh,**rail(target%12)))
    return result
def siblings(mode):
    P=primes(5000,mode,setup())
    out=[]
    for N in (5,6,10,11,12):
        A=factorial(N);used=0;maxhit=0
        for pp in P[P>N][:48]:
            p=int(pp)
            for e in (1,2,3):
                q=p**e
                for r in (0,2,6,12,24,120):
                    for a in (3,5,7,11,13,17,19):
                        hits=sum((t*A+r-a)%q==0 for t in range(1,N+1))
                        maxhit=max(maxhit,hits);used+=1;assert hits<=1
        out.append(dict(N=N,checks=used,max_sibling_hits=maxhit))
    return out
def coupled_slide(prior,mode):
    N=prior['N'];A=prior['A'];w=prior['width'];z=prior['z']
    lo=A-w+1
    lp,_,upper_hash=field(lo,A-1,mode);_,pa,lower_hash=field(1,2*w-1,mode)
    assert [lower_hash,upper_hash]==prior['owners']
    n=w//2+1;U=product(pa,lp>z,n)
    stride12=unblob(prior['stride12'])
    assert np.array_equal(U[::6],stride12[3]-stride12[1])
    # Batch 10 independently verified this all-even donor minimum on these
    # identical owner fields. Its materialized stride-12 counts sharpen it.
    Fglobal=prior['fmin']
    n12=stride12[3]
    ps=conductors(isqrt(A),mode);ps=ps[ps>z]
    ownercount=np.bincount(lp,minlength=int(ps[-1])+1)[ps].astype(np.int64)
    rough=np.flatnonzero((lp==0)|(lp>z))
    misses=rough.searchsorted((ps.astype(np.int64)**2-lo+1)//2).astype(np.int64)
    integer=array(np.int64);uint=array(np.uint32)
    lib=native('b11_slide_cap');cap=lib.residue_caps
    cap.argtypes=[i64,i64,uint,uint,i64,integer];cap.restype=None
    m=np.zeros((210,len(ps)),np.int64)
    cap(lo,len(lp),lp,ps,len(ps),m)
    cells=[];starts=[]
    for block in range(8):
        left=block*n//8;right=(block+1)*n//8
        for lane in range(210):
            j=left+(lane-A//2-left)%210
            if j>=right:continue
            u=U[j:right:210]
            Fcell=int(n12[j//6:(right+5)//6:35].min()) if j%6==0 else Fglobal
            cells.append([lane,Fcell,int(u.max()),int(u.sum(dtype=np.int64))])
            starts.append([block,j,right,len(u)])
    v=np.zeros((len(cells),2),np.int64);c=np.asarray(cells,np.int64)
    f=lib.coupled;f.argtypes=[uint,i64,integer,integer,integer,integer,i64,integer];f.restype=None
    f(ps,len(ps),ownercount,misses,m,c,len(c),v)
    B=Fraction(prior['Bmax']);R=prior['resonance_cap'];scale=1<<40
    D=B.denominator;P=B.numerator;common=D*P
    result=[];wins=0;best=[None,None]
    for (lane,F0,U0,sumU),(block,j,right,length),(num0,num) in zip(cells,starts,v.tolist(),strict=True):
        assert 0<num<=num0
        gn=max(0,(D-P)*F0-R*D);top=gn*gn*scale
        den0=F0*F0*num0;den=F0*F0*num
        wins+=length*int(top>common*den)
        for q,vv in enumerate((den0,den)):
            if best[q] is None or top*best[q][1]<vv*best[q][0]:best[q]=(top,vv)
        result.append(dict(block=block,lane=2*lane,delta_first=2*j,delta_end_exclusive=2*right,
            number=length,Fmin=F0,Umax=U0,sumU=sumU,
            V_independent=ratio(num0,scale),V_coupled=ratio(num,scale)))
    assert sum(r['number'] for r in result)==n
    return dict(N=N,targets=n,passes=wins,phase_cap_min=ratio(best[0][0],common*best[0][1]),
                coupled_min=ratio(best[1][0],common*best[1][1]),prior_min=prior['global_safety_lower'],
                Bmax=str(B),resonance_cap=R,results=result)

def run(mode):
    cases=[(0,60060),(6,factorial(6)**2)]+[(N,factorial(N)) for N in (10,11,12)]
    rows=[];clips=[]
    for N,E in cases:
        rows.append(anchor(N,E,mode))
        clips+=seams(N,E,mode)
        if N>=10:rows.append(anchor(N,E+E//12,mode))
    # The prior Batch 10 certificate remains available for every even lag.
    earlier=verified_prior(B10,'t3')
    for r in rows:
        if r['N']>=10:
            slide=earlier['slides'][[10,11,12].index(r['N'])]
            entry=slide['entry'] if r['A']==r['E'] else slide['endpoint']
            assert (r['omc'],r['F'])==(entry['omc'],entry['F'])
    return dict(cubic=rows,seams=clips,siblings=siblings(mode),
                coupled=[coupled_slide(r,mode) for r in earlier['slides']])
def build():return run('native')
def audit(rows):
    assert run('audit')==rows
    prior=verified_prior(B10,'t3');checked=0
    for q,s in zip(rows['coupled'],prior['slides'],strict=True):
        B=Fraction(q['Bmax']);R=q['resonance_cap']
        for witness in s['exact_samples']:
            delta=witness['delta'];lane=(s['A']+delta)%420
            cell=next(r for r in q['results'] if r['lane']==lane and r['delta_first']<=delta<r['delta_end_exclusive'])
            g=max(Fraction(),1-B-Fraction(R,cell['Fmin']))
            assert g*g/(B*Fraction(cell['V_coupled']))<=Fraction(witness['energy']['safety'])
            checked+=1
    return dict(soundness_violations=0,cubic_targets=len(rows['cubic']),seams=len(rows['seams']),
                sibling_checks=sum(r['checks'] for r in rows['siblings']),
                coupled_targets=sum(r['targets'] for r in rows['coupled']),ordered_profile_crosschecks=checked)

