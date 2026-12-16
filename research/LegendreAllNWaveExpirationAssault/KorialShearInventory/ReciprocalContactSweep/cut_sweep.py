"""Measure source and surface on identical #171 boards at integer power cuts."""
from joint_scale import HERE, X, D, Q, MODES, Counter, get, ppm, json
from tensor_probe import Stage, board, labels, prod, combinations, isqrt
from math import lcm
from functools import lru_cache

def root(v,n):
    l,h=0,v+1
    for _ in range(h.bit_length()+1):
        if h-l==1:
            break
        m=(l+h)//2
        if m**n<=v:
            l=m
        else:
            h=m
    assert l**n<=v<(l+1)**n
    return l

@lru_cache(5)
def support(s,c):
    D0,G,w,L,_=labels(s,c)
    g=lcm(*(a.denominator for a in w.values()))
    # Every m is squarefree with prime factors in the bank. Clear all the
    # denominators of lambda(m)/m with one integer on this support.
    T=g*g*prod(p for p in s.bank if p<=c)
    def scaled(a,H):
        assert H%a.denominator==0
        return a.numerator*(H//a.denominator)
    return G,g,{d:scaled(a,g) for d,a in w.items()},T,{m:scaled(v/m,T) for m,v in L.items()}

def summarize(s,tiles,c,mode,trial,contacts):
    G,g,w,T,L=support(s,c)
    Q0=2*s.phi/G
    F=Counter()
    A=Counter()
    dark=Counter()
    X0=Z=P=N=0
    for (tag,h,f,j),cnt in tiles.items():
        cnt*=1 if mode=='physical' else int(j!=1) if mode=='delete' else 2*int(j%2==0)
        N+=cnt
        P+=cnt*int(j==1)
        tag=tuple(a for a in tag if a<=c)
        divisors=[prod(R) for i in range(len(tag)+1) for R in combinations(tag,i)]
        ampl=sum(w[d] for d in divisors if d in w)
        mass=cnt*ampl**2
        X0+=mass*max(0,h-1-f)
        if h==0 and j>1:
            Z+=mass
            dark[j]+=mass
        for m in divisors:
            A[m]+=cnt*(h-1)
            F[m]+=cnt*f
    A0=A[1]
    C=F[1]
    assert N==contacts['N'] and A0+N==contacts['inner']+contacts['outer']
    assert P==trial['P'] and (mode!='physical' or N==2*s.phi)
    signed=joint=excess=error=0
    for m,l in L.items():
        if m==1:
            continue
        a=m*A[m]-A0
        b=m*F[m]-C
        v=l*(a-2*b*int(l*b<0))
        height=2*isqrt(s.W)*isqrt(m)
        signed+=v
        joint+=max(0,v)
        excess+=max(0,v-abs(l)*height)
        error+=abs(l*b)
    X0,Z=Q(X0,g*g),Q(Z,g*g)
    dark={i:Q(dark[i],g*g) for i in (2,3)}
    signed,joint,excess,error=(Q(v,T) for v in (signed,joint,excess,error))
    mean=C/G
    exact=P-mean-error
    bare=P-2*mean
    rhs=-A0/G+X0-Z
    assert rhs-signed==exact
    assert 0<=excess<=joint and signed<=joint
    if mode!='physical':
        assert max(exact,bare)<=0
    metrics=dict(Z=Z,Z2=dark[2],Z3=dark[3],X=X0,E=excess,H=joint-excess,price=error,
                 inner=contacts['inner']/G,outer=contacts['outer']/G,raw=P,mean=mean,
                 doubled=bare,grouped=exact,cost=Z+excess-X0,net=rhs-joint)
    return dict(ppm={k:ppm(v/Q0) for k,v in metrics.items()},
                tests=dict(doubled=bare>0,grouped=exact>0,positive=rhs>joint,minimum=max(bare,exact)>0),
                surface=C,moduli=len(L)-1)

def run():
    rows=get(X.parent/'SharedWavePrice','receipt_cost.json','trials')
    contacts=get(X,'receipt_contacts.json','rows')
    results=[]
    stats=Counter()
    for n in (3,4,5,6):
        s=Stage(n)
        for trial,counts in zip(rows,contacts,strict=True):
            if trial['n']!=n:
                continue
            t=trial['t']
            assert counts['n']==n and t==counts['t'] and s.fresh(t)
            tiles,ex=board(s,t)
            # For every mark, b>=a and d<=a*b/2 imply 2*x<=b^4.
            cmax=root(2*t*s.W,8)
            assert max(root(s.W,4),root(s.W**6,25))<=cmax<=s.y
            for tag,c in [('6/25',root(s.W**6,25)),('1/4',root(s.W,4)),
                          ('local',cmax),('full',s.y)]:
                row=dict(n=n,t=t,cut=c,label=tag)
                for name in MODES:
                    a=summarize(s,tiles,c,name,trial[name],counts[name])
                    row[name]=a
                    for k,flag in a['tests'].items():
                        stats[tag,name,k]+=flag
                assert row['physical']['surface']==trial['mark_count']
                results.append(row)
                if n==6:
                    print(n,t,tag,c,row['physical']['ppm'])
    for tag in ('6/25','1/4','local','full'):
        print(tag,{k:[stats[tag,m,k] for m in MODES] for k in ('doubled','grouped','positive','minimum')})
    assert stats['full','physical','positive']==132
    out=dict(rows=results,all_checks_ok=True,native_operator_receipts=dict(
             source_tensor=len(results)*3,phase_pairs=sum(x['physical']['moduli'] for x in results)))
    (HERE/'receipt_cut_sweep.json').write_text(json.dumps(out,sort_keys=True,indent=2)+'\n')

if __name__=='__main__':
    assert __debug__
    run()
