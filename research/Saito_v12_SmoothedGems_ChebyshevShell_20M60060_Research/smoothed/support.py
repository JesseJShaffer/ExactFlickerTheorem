"""Universal supported minors and a rational LP with explicit primal/dual checks."""
from fractions import Fraction as F
from functools import lru_cache
from math import comb,isqrt,prod
from upper import enclosure,cube_refinement
from joint_law import certify as joint_law
import tree,frontier,json
from pathlib import Path
from hashlib import sha256
from windows import FACES, fracstr, primes_to, progression, window

THETAS=((1,2),(2,3),(3,4),(1,1))

def iroot(x,r):
    # Exact integer exponent grid, using Newton and a final endpoint check.
    a=1<<((x.bit_length()+r-1)//r)
    while True:
        b=((r-1)*a+x//a**(r-1))//r
        if b>=a:break
        a=b
    assert a**r<=x<(a+1)**r
    return a

def supported(head,Q):
    stack=[(1,(),0)]
    while stack:
        d,fs,start=stack.pop();yield d,fs
        for i in range(start,len(head)):
            p=head[i]
            if d*p>Q:break
            stack.append((d*p,fs+(p,),i+1))

def rosser_term(fs,Q):
    used=1
    for k,p in enumerate(reversed(fs),1):
        used*=p
        if k%2==0 and used*p>Q:return 0
    return (-1)**len(fs)

def budgets(n,Q,name):
    blocks,w=window(n,name);mass=sum(w);P=primes_to(min(n,Q));den=prod(P)
    stats={}
    for d,fs in supported(P,Q):
        discrepancy=abs(d*progression(blocks,d,-n*n)-mass)
        # The unscaled integer error bound; sharp rational bound is retained separately.
        whole_bound=(discrepancy+d-1)//d
        signed=d*progression(blocks,d,-n*n)-mass
        stats[d]=(den//d*mass,den*whole_bound,den//d*discrepancy,den//d*signed)
    return P,stats,den*mass

def score(weights,stats):
    main=sum(v*stats[d][0] for d,v in weights.items());l1=sum(abs(v)*stats[d][1] for d,v in weights.items())
    sharp=sum(abs(v)*stats[d][2] for d,v in weights.items())
    return main,l1,sharp,sum(v*stats[d][3] for d,v in weights.items())

def record_at(best,p,weights,den,stats,totals,used):
    increments=score(weights,stats)
    for i,t in enumerate(increments): totals[i]+=t
    a,b,c,signed=totals
    for kind,loss in [('integer_ceiling',b),('exact_EM',c)]:
        dst=best[kind]
        dst['probes'].append((p,a>loss))
        if a>loss or 'last_prime' not in dst:
            dst.update(last_prime=p,margin=(a-loss,den),main=(a,den),budget=(loss,den),
                 actual_signed_error=(signed,den),actual_L1=(c,den),large_D_error=0,
                 support_count=used[0],max_D=used[1],positive=a>loss)

@lru_cache(None)
def increments(n,Q):
    head=primes_to(min(n,Q));sets=list(supported(head,Q)); additions={p:[] for p in head}
    for d,fs in sets:
        if fs:additions[fs[-1]].append((d,fs))
    result=[]
    for p in head:
        news=additions[p];small=[q for q in head if q<p and q<=Q//p];masks={q:1<<i for i,q in enumerate(small)}
        chunk={'Rosser':{d:v for d,fs in news if (v:=rosser_term(fs,Q))}}
        for f,cc in FACES.items():
            more={d:cc[len(fs)] for d,fs in news if len(fs)<len(cc)}
            if not any(v>0 for v in more.values()):repair=0
            else:
                core=[q for q in small if q*q<=Q//p]
                core_bit={q:1<<i for i,q in enumerate(core)}
                width=1<<len(core)
                pieces={}
                for d,fs in news:
                    if d not in more:continue
                    large=[q for q in fs[:-1] if q not in core_bit]
                    assert len(large)<=1
                    group=large[0] if large else 0
                    vals=pieces.setdefault(group,[0]*width)
                    vals[sum(core_bit[q] for q in fs[:-1] if q in core_bit)]=more[d]
                for vals in pieces.values():
                    for i in range(len(core)):
                        bit=1<<i
                        for start in range(bit,width,2*bit):
                            for t in range(start,start+bit):vals[t]+=vals[t-bit]
                # Two free noncore factors already exceed Q/p. Maximize the
                # separate affine terms by retaining precisely positive increments.
                repair=max(0,max(pieces[0][i]+sum(max(0,v[i]) for j,v in pieces.items() if j)
                                 for i in range(width)))
            if repair:more[p]-=repair
            chunk[f]=more
        result.append((p,chunk))
    return result

def scan(n,Q,name):
    head,stats,den=budgets(n,Q,name);all_terms=increments(n,Q)
    initial={'Rosser':1,**{f:cc[0] for f,cc in FACES.items()}}
    totals={f:list(score({1:v},stats)) for f,v in initial.items()};used={f:[1,1] for f in initial}
    result={f:{k:{'probes':[]} for k in ('integer_ceiling','exact_EM')} for f in initial};nxt_primes=primes_to(n+max(100,isqrt(n)))
    for p,chunk in all_terms:
        for f,more in chunk.items():
            used[f][0]+=len(more);used[f][1]=max(used[f][1],max(more,default=1))
            record_at(result[f],p,more,den*initial[f],stats,totals[f],used[f])
    for family in result.values():
        for best in family.values():
            for field in ('margin','main','budget','actual_signed_error','actual_L1'):best[field]=fracstr(*best[field])
            p=best['last_prime']; nxt=next(q for q in nxt_primes if q>p)
            best['largest_integer_z']=min(n,nxt-1) if best['positive'] else 1
            visits=best.pop('probes');best['all_primes_tested']=len(visits);best['head_limit']=min(n,Q)
            best['positive_prime_prefixes']=[p for p,ok in visits if ok]
    return result

def simplex(initial, rhs, objective):
    """Primal slack basis, Bland pivots, exact dual validation. Inputs integral."""
    m=len(rhs);n=len(objective);rows=[]
    basis=[n+i for i in range(m)];rhs=list(map(F,rhs))
    # Sparse maps avoid filling diagonal slack columns and keep all operations rational.
    for i,row in enumerate(initial):
        v={k:F(x) for k,x in row.items() if x};v[n+i]=F(1);rows.append(v)
    reduced={k:F(x) for k,x in enumerate(objective) if x}; value=F(0);pivots=0
    while any(x>0 for x in reduced.values()):
        j=min(k for k,x in reduced.items() if x>0)
        eligible=[(rhs[i]/r[j],basis[i],i) for i,r in enumerate(rows) if r.get(j,0)>0]
        assert eligible
        _,_,i=min(eligible);c=rows[i][j];row={k:v/c for k,v in rows[i].items()};b=rhs[i]/c
        def add(row0,t):
            for k,a in row.items():
                new=row0.get(k,0)-t*a
                if new:row0[k]=new
                elif k in row0:del row0[k]
        for h,other in enumerate(rows):
            if i!=h and j in other:
                t=other[j];rhs[h]-=t*b;add(other,t)
        gain=reduced[j];value+=gain*b;add(reduced,gain)
        rows[i]=row;rhs[i]=b;basis[i]=j;pivots+=1
    primal=[F(0)]*n
    for k,b in zip(basis,rhs):
        if k<n:primal[k]=b
    dual=[-reduced.get(n+i,0) for i in range(m)]
    assert min(primal,default=0)>=0 and min(dual,default=0)>=0
    assert all(sum(dual[i]*initial[i].get(j,0) for i in range(m))>=c for j,c in enumerate(objective))
    assert value==sum(a*b for a,b in zip(primal,objective))
    return value,primal,dual,pivots

def optimize(n,Q,name,z,model):
    head0,stats,den=budgets(n,Q,name);head=[p for p in head0 if p<=z];assert z<=Q
    src=list(supported(head,Q));mult=sorted((d,fs) for d,fs in src if len(fs)>1)
    cols=[(p,-1) for p in head]+[(d,s) for d,fs in mult for s in (1,-1)]
    bi=1 if model=='integer_ceiling' else 2
    cost=[s*stats[d][0]-stats[d][bi] for d,s in cols]
    m=len(head); masks={p:1<<i for i,p in enumerate(head)}
    for d,fs in mult:masks[d]=sum(masks[p] for p in fs)
    A=[];rhs=[];pattern=[]
    for code in range(1,1<<m):
        bits=code.bit_count()
        if bits<2:continue
        row={i:s for i,(d,s) in enumerate(cols) if masks[d]&code==masks[d]}
        # Rows containing no potentially positive multi-term are redundant.
        if all(v<=0 for v in row.values()):continue
        A.append(row);rhs.append(bits-1);pattern.append(code)
    gain,x,y,pivots=simplex(A,rhs,cost)
    assert gain==sum(Y*b for Y,b in zip(y,rhs));assert all(sum(x[j]*s for j,s in r.items())<=b for r,b in zip(A,rhs))
    weights={1:F(1),**{p:F(-1) for p in head}}
    for val,(d,s) in zip(x,cols):weights[d]=weights.get(d,0)+val*s
    for code in range(1,1<<m): assert 1+sum(v for d,v in weights.items() if d>1 and code&masks[d]==masks[d])<=0
    a,b,c,signed=score(weights,stats);base=den-sum(stats[p][0]+stats[p][bi] for p in head)
    loss=b if bi==1 else c
    assert a-loss==gain+base
    return {'evidence_class':'CERTIFIED_FINITE','z':z,'head':head,'patterns':(1<<m)-1,'constraint_rows':len(rhs),
        'objective':fracstr(a-loss,den),'bound_kind':model,'signed_error':fracstr(signed,den),'actual_L1':fracstr(c,den),'pivots':pivots,'weights':{str(d):str(v) for d,v in weights.items() if v},
        'dual':{str(pattern[i]):str(Y/den) for i,Y in enumerate(y) if Y}}

def run():
    rows={};lps={};ceilings={};frontiers={};trees={};ablations=('W0','W1','FT1:1/3','FT2:1/4')
    for n in (100,250,500,1000,2000,5000):
        for a,b in THETAS:
            Q=iroot((2*n)**a,b)
            qp=f'{n}/{a}_{b}'
            ceilings[qp]=cube_refinement(n,Q,enclosure(n,Q))
            threshold=ceilings[qp]['cutoff'];assert threshold is not None
            for name in ablations:
                rows[f'{n}/{a}_{b}/{name}']=scan(n,Q,name)
                ph,st,H=budgets(n,Q,name)
                for idx,label in ((1,'integer_ceiling'),(2,'exact_EM')):
                    trees[f'{qp}/{name}/{label}']=tree.optimize_tree(n,Q,ph,st,H,idx)
                if n<=500:
                    for model in ('integer_ceiling','exact_EM'):
                        ids=[]
                        for z in (2,3,5,7,11,13,17,19,23):
                            if z<=Q:
                                key=f'{qp}/{name}/{model}/{z}';lps[key]=optimize(n,Q,name,z,model);ids.append((z,F(lps[key]['objective'])))
                        remaining=[p for p in primes_to(min(n,Q)) if ids[-1][0]<p<threshold]
                        winners=[p for p,v in ids if v>0];winner=max(winners,default=1)
                        nxt=next(p for p in primes_to(n+100) if p>winner)
                        frontiers[f'{qp}/{name}/{model}']={'unrestricted_optimality_proved_at_heads':[p for p,v in ids],
                             'largest_integer_z_on_solved_heads':min(n,nxt-1),'all_prefixes_decided':not remaining,
                             'additional_heads_below_dual_ceiling':remaining,'exclusion_begins_at':threshold}

    result={'evidence_class':'CERTIFIED_FINITE','theta_grid':['1/2','2/3','3/4','1'],
        'joint_200_law':joint_law(ceilings['100/1_1']),'optimal_Rosser_subtree_prunings':trees,'universal_upper_certificates':ceilings,'LP_head_frontiers':frontiers,'reference_ramps':list(ablations),'supported_cutoff_results':rows,'full_LP_at_sampled_heads':lps}

    raw=(Path(__file__).resolve().parent/'frontier_witnesses.txt').read_bytes()
    supplemental=frontier.verify(json.loads(raw),result)
    result['supplemental_witnesses_sha256']=sha256(raw).hexdigest()
    result['verified_large_head_witnesses']=supplemental
    final={}
    for key,initial in frontiers.items():
        n=int(key.split('/')[0]);candidate=trees[key];eligible=primes_to(n+100)
        z=max(initial['largest_integer_z_on_solved_heads'],next(p for p in eligible if p>candidate['prime'])-1)
        ceiling=initial['exclusion_begins_at'];additional=supplemental.get(key,{})
        z=max(z,additional.get('largest_positive_integer_z_at_least',1));ceiling=min(ceiling,additional.get('universal_exclusion_from_prime',n+1))
        if initial['all_prefixes_decided']:
            ceiling=min(ceiling,initial['largest_integer_z_on_solved_heads']+1)
        assert z<ceiling
        final[key]={'evidence_class':'CERTIFIED_FINITE','largest_proved_z':z,'first_proved_excluded_z':ceiling,
                    'exact_optimal_integer_z':z if z+1==ceiling else None}
    result['final_unrestricted_head_frontiers']=final
    return result
