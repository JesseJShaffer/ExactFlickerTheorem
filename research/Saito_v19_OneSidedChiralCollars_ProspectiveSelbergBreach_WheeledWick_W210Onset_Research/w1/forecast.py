"""Seal independent complete primal/dual repricing. All local sources are target-blind."""
from solver import *
from carriers import check as carriers, independent_support
import gzip,re
from collections import defaultdict
HERE=Path(__file__).resolve().parent
def readw(p):
    return tuple({j:F(z) for j,z in arr} for arr in json.loads(gzip.decompress(p.read_bytes())))
@cache
def primes(z):
    bs=bytearray(b'\1')*(z+1);bs[:2]=b'\0\0'
    for i in range(2,isqrt(z)+1):
        if bs[i]:bs[i*i::i]=bytes((z-i*i)//i+1)
    return {i for i in range(2,z+1) if bs[i]}
def sums(case,data,values):
    n,w,grid,l,side,k,mode=case
    _,_,c,keys,rr,_,meta=data;top,_,_,_=meta
    out=defaultdict(lambda:[0,0,0,0,0])
    # Lift to the highest mission modulus. Mixed residue is uniformly split
    # across still-free lifts. Each smooth atom carries its unique physical residue.
    final=16 if w==2 else 72;pg=primes(n)
    lifts={r:[u for u in range(final)if gcd0(u,final)==1 and u%top==r]for r in range(top)}
    def paired_smooth(s):
        if s>n*n:return False
        return any(p in pg and s%p==0 and s//p in pg for p in range(max(2,(s+n-1)//n),isqrt(s)+1))
    common=lcm(*(v.denominator for v in values.values()))
    nlifts=next(len(rr) for rr in lifts.values() if rr)
    assert nlifts>0 and all(len(rr)==nlifts for rr in lifts.values() if rr)
    unit=common*nlifts;expected=0
    for j,v in values.items():
        mass=v.numerator*(common//v.denominator)
        expected+=mass*nlifts
        key,r=int(keys[j]),int(rr[j])
        if key>0:
            vals=out[key%final];vals[2]+=mass*nlifts
            if paired_smooth(key):vals[3]+=mass*nlifts
        else:
            field=0 if key==-1 else 1 if -key in pg else 4
            for t in lifts[r]:out[t][field]+=mass
    assert sum(v[0]+v[1]+v[2]+v[4] for v in out.values())==expected
    return {str(r):[str(F(v,unit)) for v in vals] for r,vals in sorted(out.items())}
gcd0=math.gcd
@cache
def log_ticks(n):
    # Guard precision absorbs the 80 directed series truncations; report 192 bits.
    scale=1<<240
    def scaled(a,b):
        if a==b:return 0,0
        u,v=a-b,a+b
        L=scale*u//v;H=-(-scale*u//v)
        low=high=0
        for j in range(80):
            low+=2*L//(2*j+1);high+=-(-2*H//(2*j+1))
            L=L*u*u//(v*v);H=-(-H*u*u//(v*v))
        return low,high+-(-2*H*v*v//(161*(v*v-u*u)))
    i=n.bit_length()-1;l,h=scaled(n,1<<i);a,b=scaled(2,1)
    den=1<<48
    lower=(l+i*a)//den;upper=-(-(h+i*b)//den)
    assert upper-lower<=2
    return lower,upper

def single_law(n,w,data,x):
    # The algebraic certificate applies simultaneously to all real selectors;
    # these directed examples compute signed sums without an eigenvalue fit.
    lo,hi=log_ticks(n*n);weights=[(0,1),(2,3),(-5,4)]
    out=[]
    p=3 if w==2 else 5
    for a,d in weights:
        lower=upper=F()
        for j,v in x.items():
            s=int(data[3][j])
            if s<=0:continue
            assert s>n*n
            sl,sh=log_ticks(s);assert sl>hi
            weight=F((d+a*(s%p==0))**2,d*d)
            lower+=v*weight*(lo-sh);upper+=v*weight*(hi-sl)
        assert lower<=upper<=0
        out.append([a,d,str(lower/(1<<192)),str(upper/(1<<192))])
    return {'head_prime':p,'selector_coefficients_and_interval':out}

def gridkeys():
    for n in (128,256,512,1024,2048,4096,8192,16384,32768):
        for w in (2,6):
            for l in range(4):
                for o in (0,1):
                    for k in (range(2,6) if o else range(1,5)):yield (n,w,0,l,o,k,0)
                    if n<=4096:
                        for k in ((2,3,4) if o else (1,2,4)):yield (n,w,1,l,o,k,0)
def required_files():
    files={}
    for p in (HERE/'certificates').glob('*_0.gz'):
        c=tuple(map(int,p.stem.split('_')));files[c]=p
    keep={c for c in gridkeys() if c in files};pairs=defaultdict(dict)
    # A nested first-zero proof requires the adjacent positive predecessor and
    # feasible zero endpoint. Intermediate bisection probes are not replay inputs.
    for c,p in files.items():
        n,w,g,l,o,k,_=c
        if g or n<512 or l not in (0,3):continue
        top=([1,4,8,16] if w==2 else [1,12,36,72])[l]
        count=sum(gcd0(r,top)==1 for r in range(top))
        # packcert emits nonzero coordinates in increasing column order.
        # Final sign claims are independently verified with the full witness.
        with gzip.open(p,'rt') as fp:
            first=re.match(r'\[\[\[(\d+),',fp.read(32))
        assert first
        has_mass=int(first.group(1))<count
        pairs[c[:5]][k]=has_mass
    for key,points in pairs.items():
        for k in (max((j for j,p in points.items() if p),default=None),
                  min((j for j,p in points.items() if not p),default=None)):
            if k is not None:keep.add((*key,k,0))
    return [files[c] for c in sorted(keep)]
def emit(dst=None):
    audits={};rows={};widths=[];all_zero_signs=[]
    for p in required_files():
        case=tuple(map(int,p.stem.split('_')));n,w,g,l,o,k,mode=case
        if mode:continue
        data=geom(case);A,b,c,keys,rs,defs,meta=data
        tag=(n,w,g,l)
        if tag not in audits:
            audits[tag]=carriers(n,w,g,b,defs)
            if n==128:
                audits[tag]['independent_multiplicative_set_and_incidence']=independent_support(n,w,g,l,o,k,data)
            if (w,g)==(6,1):
                head=min(p for p in primes(n) if p>n//2)
                target=np.flatnonzero(keys==-1);clone=np.flatnonzero(keys==-head)
                assert np.array_equal(rs[target],rs[clone]) and (A[:,target]!=A[:,clone]).nnz==0
                audits[tag].update(strict_target_clone_head=head,identical_rail_columns=int(len(target)))
        if int(meta[0]) not in (1,4,8,12,16,36,72):raise ValueError(meta)
        x,y=readw(p);assert check(data,x,y),(p,'witness')
        val=sum((v*int(c[j]) for j,v in x.items()),F())
        rows[case]=dict(N=n,W=w,track=('A','B')[g],level=l,collar=('BUF','BUF+')[o],k=k,min_P1=str(val),
            raw_shape=list(map(int,A.shape)),smooth_donors=meta[-1],remaining_smooth_columns=int(np.count_nonzero(keys>0)),smooth_P2=meta[1],matching_four=meta[2],witness=p.name,
            witness_sha256=hashlib.sha256(p.read_bytes()).hexdigest(), by_rail=sums(case,data,x))
        if o and 512<=n<=4096 and val==0:
            sm=[(int(keys[j]),v) for j,v in x.items() if keys[j]>0]
            total=sum((v for _,v in sm),F())
            if sm:
                first=min(t for t,v in sm);last=max(t for t,v in sm);assert first>n*n
                ll,lh=log_ticks(n*n)
                low=total*F(ll-log_ticks(last)[1],1<<192);high=total*F(lh-log_ticks(first)[0],1<<192)
                assert low<=high<0
            else:
                first=last=None;low=high=F()
            all_zero_signs.append(dict(case=list(case),constant_square_low=str(low),constant_square_high=str(high),
                positive_smooth_mass=str(total),first_active_smooth=first,last_active_smooth=last))

    signrows={}
    for p in sorted((HERE/'signs').glob('*.gz')):
        case=tuple(map(int,p.stem.split('_')))
        if case in rows:continue
        A,b,c,*_=geom(case)
        y={i:F(z) for i,z in json.loads(gzip.decompress(p.read_bytes()))}
        price,den=apply(A,y,True)
        assert np.all(price<=c.astype(object if den>=2**60 else 'i8')*den)
        value=sum((z*int(b[i]) for i,z in y.items()),F());assert value>0
        signrows[case]=dict(case=list(case),positive_lower=str(value),witness=p.name,
            witness_sha256=hashlib.sha256(p.read_bytes()).hexdigest())
    for n in (512,1024,2048,4096,8192,16384,32768):
        for w in (2,6):
            for l in (0,3):
                for o in (0,1):
                    vals={c[5]:F(v['min_P1'])for c,v in rows.items()if c[:5]==(n,w,0,l,o)}
                    zero=min((k for k,v in vals.items() if v==0),default=None)
                    endpoint_signs=[c[5] for c in signrows if c[:5]==(n,w,0,l,o)]
                    pos=max([k for k,v in vals.items() if v>0]+endpoint_signs,default=None)
                    assert zero is None or pos is None or pos<zero
                    widths.append(dict(N=n,W=w,level=l,collar=('BUF','BUF+')[o],last_certified_positive=pos,first_certified_zero=zero,
                                exact_first_zero=zero if zero is not None and (zero==(2 if o else 1)or pos==zero-1) else None))
    demos=[]
    for width in widths:
        n,w,l,o=width['N'],width['W'],width['level'],width['collar']
        k=width['first_certified_zero']
        if n>4096 or k is None or o!='BUF+':continue
        c=(n,w,0,l,1,k,0);p=HERE/'certificates'/rows[c]['witness']
        x,_=readw(p);demos.append(dict(N=n,W=w,k=k,level=l,**single_law(n,w,geom(c),x)))
    gaps=[];monotone=0
    for c,row in sorted(rows.items()):
        n,w,g,l,o,k,_=c;v=F(row['min_P1'])
        pred=(n,w,g,l-1,o,k,0)
        if pred in rows:assert v>=F(rows[pred]['min_P1']);monotone+=1
        if g:
            alt=(n,w,0,l,o,k,0)
            if alt not in rows:continue
            d=F(rows[alt]['min_P1'])-v;assert d>=0
            gaps.append(dict(N=n,W=w,level=l,collar=row['collar'],k=k,conditioned_minus_strict=str(d)))
    missing=[list(c) for c in gridkeys() if c not in rows]
    result=dict(evidence_class='PROSPECTIVE_SEALED',forecast='F1',target_label_queries=0,structure='Grid A conditioned base only; Grid B every period <=2N; both phase extras assert d*M<=2N.',
        rail_counts_order=['P1','P2_mix','smooth_total','P2_smooth','mixed_ge3'],rail_lift='Uniform over compatible still-free lifts of each mixed atom on modulus 16 (W2) or 72 (W6); smooths retain their actual residue.',
        grid_A=[v for c,v in sorted(rows.items()) if c[2]==0],grid_B=[v for c,v in sorted(rows.items()) if c[2]==1],
        audits=[dict(N=n,W=w,track=('A','B')[g],level=l,**d)for (n,w,g,l),d in sorted(audits.items())], first_zeros=widths,
        conditioned_strict_differences=gaps,identical_track_optima=sum(g["conditioned_minus_strict"]=="0" for g in gaps),checked_phase_orderings=monotone,positive_lower_only=list(signrows.values()),all_eligible_one_sided_zero_law_signs=all_zero_signs,single_law_examples=demos,uncertified_grid_cases=missing,grid_case_count=len(list(gridkeys())),witness_count=len(rows))
    f=dst or HERE.parent/'forecasts/F1.json';f.parent.mkdir(exist_ok=True,parents=True)
    f.write_text(json.dumps(result,sort_keys=True,separators=(',',':'))+'\n')
if __name__=='__main__':emit(Path(sys.argv[1]) if len(sys.argv)>1 else None)
