"""Independent post-open audit. No mission worker imports.
Sets of physical addresses reconstructed from native clipped prime-source shadows.
"""
import json,pathlib,ast,hashlib,itertools
ROOT=pathlib.Path(__file__).resolve().parent

def read(n):return json.loads((ROOT/n).read_text())
def write(n,x):(ROOT/n).write_text(json.dumps(x,indent=2,sort_keys=True)+'\n')
def primes_to(B):
    # Source bank grows from proved earlier prime sources; no fixed table.
    primes=[]
    for n in range(2,B+1):
        for p in primes:
            if p*p>n:break
            if n%p==0:break
        else:
            primes.append(n);continue
        if p*p>n:primes.append(n)
    return primes

def root(n):
    lo,hi=0,n+1
    while hi-lo>1:
        m=(lo+hi)//2
        if m*m<=n:lo=m
        else:hi=m
    return lo

def interval_multiples(a,b,p,r=0):return range(a+(r-a)%p,b+1,p)
def classify(E,a,b,head,ps):
    S=set(range(a,b+1))
    for p in ps:
        if p>head:break
        S.difference_update(interval_multiples(a,b,p));S.difference_update(interval_multiples(a,b,p,E%p))
    own=[];marks=[]
    for arm in (0,1):
        owner={};source={}
        for p in ps:
            if p<=head:continue
            if p*p>(b if arm==0 else E-a):break
            if arm==0:hit=S.intersection(interval_multiples(max(a,p*p),b,p))
            else:hit=S.intersection(interval_multiples(a,min(b,E-p*p),p,E%p))
            if hit:
                source[p]=hit
                for x in hit:owner.setdefault(x,p)
        own.append(owner);marks.append(source)
    return S,own,marks

def rank_bounds(q0,U,ps):
    pp=[p for p in ps if p>=q0];prod=1;d=0
    for p in pp:
        if prod*p>U:break
        prod*=p;d+=1
    om=0;a=1
    while a*q0<=U:a*=q0;om+=1
    # Least n with k distinct square-active primes: product of k smallest,
    # raised to the minimum permitted remaining multiplier.
    prod=1;sq=0;births=[]
    for p in pp:
        prod*=p
        if prod>=p*p:birth=prod
        elif len(births)==0:birth=p*p
        else:birth=prod*q0
        births.append(birth)
        if birth>U:break
        sq+=1
    return {'distinct':d,'Omega_upper':om,'square_active':sq,'first_failed_birth':births[-1]}

def run():
    prospect=read('W3_PROSPECTIVE.json');live=read('W3_LIVE_CREDIT.json');post=read('W3_POST_OPEN.json');hist=read('W3_HISTORICAL_ANCHOR.json')
    ps=primes_to(root(max(d['E']-d['clip'][0] for d in prospect)))
    outputs=[]
    for i,d in enumerate(prospect):
        E=d['E'];a,b=d['clip'];S,(L,U),marks=classify(E,a,b,17,ps)
        PA=S-set(L)-set(U);assert len(S)==d['R'] and len(PA)==post['post'][i]['PA_PA']
        rows=[]
        for g in d['grid']:
            cL,cU=g['cL'],g['cU'];F=S-{x for x,p in L.items() if p<=cL}-{x for x,p in U.items() if p<=cU}
            l=F&set(L);u=F&set(U)
            assert (len(F),len(l),len(u))==(g['F'],g['L_tail'],g['U_tail']);assert len(F)-len(l)-len(u)==g['floor']
        base=live[i]['base'];c=base['cL'];F=S-{x for x,p in L.items() if p<=c}-{x for x,p in U.items() if p<=c}
        for r in live[i]['extensions']:
            dcut=r['d'];credit=sum(x in L and x in U and U[x]<=dcut for x in F)
            assert credit==r['credit'] and r['floor']==base['floor']+credit
        # Validate greedy selected row-local promotions against independent owners.
        cuts=[r['d'] for r in live[i]['extensions']]
        sel={r['q']:cuts[ix] for r,ix in zip(live[i]['rows'],live[i]['row_local']['selected_indices'])}
        got=sum(x in L and x in U and U[x]<=sel.get(L[x],c) for x in F)
        assert got==live[i]['row_local']['gain']
        rr=[rank_bounds(19,b,ps),rank_bounds(19,E-a,ps)]
        for arm,src in enumerate(marks):
            counts={}
            for hit in src.values():
                for x in hit:counts[x]=counts.get(x,0)+1
            assert max(counts.values(),default=0)<=rr[arm]['square_active']
        outputs.append({'E':E,'R':len(S),'PA_PA':len(PA),'grid_matches':len(d['grid']),'row_credit_matches':len(live[i]['extensions']),'greedy_credit':got,'rank_bounds':rr})
    # Historical independent physical supply and strict-witness counts.
    E=hist['E'];M=E//2
    # Proper shadow sets for upper odd endpoints (M,E-3].
    P=set(range(M+2,E-2,2))
    for p in ps:
        if p==2:continue
        if p*p>E-3:break
        start=max(M+2,p*p);start+=(p-start%p)%p
        if start%2==0:start+=p
        P.difference_update(range(start,E-2,2*p))
    assert len(P)==hist['archive_supply'],(len(P),hist['archive_supply'])
    # Reconstruct marked faces with two independent incidence sums (binomial and explicit sets).
    H=[]
    for r in post['historical_graphs']:
        E=r['E'];a,b=r['clip'];S,owners,marks=classify(E,a,b,r['head'],ps);masks=[(arm,p,hit) for arm,src in enumerate(marks) for p,hit in sorted(src.items())];inc={x:[] for x in S}
        for arm,p,hit in masks:
            for x in hit:inc[x].append((arm,p))
        moms={};face_sets={}
        for x,lab in inc.items():
            lab.sort()
            for k in range(1,len(lab)+1):
                for f in itertools.combinations(lab,k):face_sets.setdefault(f,set()).add(x)
        for f,s in face_sets.items():moms[len(f)]=moms.get(len(f),0)+len(s)
        assert {str(k):v for k,v in moms.items()}==r['moments']
        assert sum(not lab for lab in inc.values())==r['PA_PA']
        H.append({'E':E,'R':len(S),'moments':moms,'PA_PA':r['PA_PA']})
    # Independently derive exact clipped phase patterns and sharpness.
    cos=0
    for N in range(2,12):
        h=[p for p in ps if p<=N];W=1
        for p in h:W*=p
        U=set(range(W))
        for p in h:U.difference_update(range(0,W,p))
        for a in U:
            for j in (1,2,-1,10**24+1):assert ((a+j*W)**2-a*a)%(4*W)==0;cos+=1
        assert 4*((1+W)**2-1)-((1+2*W)**2-1)==4*W
    return {'scope':'Post-open standalone sets; source bank grown to physical horizon. Selected tracks only, not full W_SET.','live':outputs,'historical_upper_prime_supply':len(P),'historical_faces':H,'coset_checks':cos,'discrepancies':0,'forbidden_runtime_gcd_calls':0}
if __name__=='__main__':write('INDEPENDENT_SET_RECONSTRUCTION.json',run())
