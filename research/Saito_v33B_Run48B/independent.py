"""Standalone post-open set reconstruction; imports no research producer."""
from collections import Counter

def source_set(n):
    alive=set(range(3,n+1,2));p=[2]
    for q in range(3,n+1,2):
        if q not in alive:continue
        p.append(q)
        if q*q<=n:alive.difference_update(range(q*q,n+1,2*q))
    return p,set(p)

def shadows(a,b,P):
    o={}
    for q in P:
        if q*q>b:break
        l=max(q*q,((a+q-1)//q)*q)
        for x in range(l,b+1,q):o.setdefault(x,q)
    return o

def gb(rows,P):
    out=[]
    for r in rows:
        E=r['E'];a,b=r['clip'];head=r['head'];cL=r['cL'];cU=r['cU'];sch=dict(r['schedule'])
        L=shadows(a,b,P);U=shadows(E-b,E-a,P)
        R={x for x in range(a,b+1) if all(x%p and (E-x)%p for p in head)}
        F={x for x in R if not(0<L.get(x,0)<=cL or 0<U.get(E-x,0)<=cU)}
        l={x for x in F if x in L};u={x for x in F if E-x in U};C=l&u;credit={x for x in C if U[E-x]<=sch[L[x]]};actual=R-set(L)-{E-x for x in U}
        counts=Counter((L[x],U[E-x]) for x in C)
        for q,p,n in r['symbolic_positive_pairs']:assert n<=counts[q,p]
        assert (len(R),len(F),len(l),len(u),len(credit))==(r['R'],r['F'],r['L_tail'],r['U_tail'],r['schedule_credit'])
        assert r['symbolic_credit']<=len(credit)<=len(C) and r['floor']<=len(actual)
        out.append({'E':E,'actual_PA_PA':len(actual),'actual_tail_overlap':len(C),'schedule_credit':len(credit),'symbolic_gap':len(C)-r['symbolic_credit'],'source_discrepancies':0})
    return out

def shells(rows,P):
    out=[]
    for r in rows:
        a,b=r['window'];head=[q for q in P if q<=r['head_max']];S=set(range(a+(1-a%2),b+1,2))
        for q in head:
            if q>2:S.difference_update(range(((a+q-1)//q)*q,b+1,q))
        # Direct proper source set on each physical shell, independent of block evaluator.
        O={};M=0;raw={m:Counter() for m in r['mods']};owned={m:Counter() for m in r['mods']}
        for q in P:
            if q*q>b:break
            if q<=r['head_max']:continue
            l=max(q*q,((a+q-1)//q)*q)
            if l%2==0:l+=q
            for x in range(l,b+1,2*q):
                if x not in S:continue
                M+=1
                for m in r['mods']:raw[m][x%m]+=1
                if x not in O:
                    O[x]=q
                    for m in r['mods']:owned[m][x%m]+=1
        assert S==set(r['head_support']) and M==r['raw'] and len(O)==r['owned'] and M==len(O)+r['multiplicity']
        assert r['floor']<=len(S)-len(O)
        for x,z in r['leaf_certificate']:assert z==int(x in O)
        out.append({'N':r['N'],'kind':r['kind'],'actual_prime_count':len(S)-len(O),'raw_source_count':M,'unique_owner_count':len(O),'multiplicity':M-len(O),'discrepancies':0})
    return out

def waves(rows,prime):
    res=[]
    for r in rows:
        A=r['A'];d=r['delta'];n=0;least=A
        for b in r['bands']:
            assert b['hi']>b['lo'] and b['margin']>0
            for j in range(b['lo'],b['hi']+1):
                p=sum(x in prime for x in range(j*A+d,(j+1)*A+d))
                assert p>=b['margin'];n+=1;least=min(least,p)
        assert n==r['L']-1
        res.append({'A':A,'delta':d,'L':r['L'],'frames_post_open':n,'min_actual_primes':least,'discrepancies':0})
    return res

def bilateral(rows,prime):
    for r in rows:
        A,d,E=r['A'],r['delta'],r['E'];live=[sum(x in prime and E-x in prime for x in range(j*A+d,(j+1)*A+d)) for j in range(r['j0'],r['j1']+1)]
        assert live==r['live_counts']
    return {'rows':len(rows),'discrepancies':0}

def run(g,s,w,bi,limit):
    P,prime=source_set(limit)
    return {'independent_source_bank_limit':limit,'independent_source_count':len(P),'goldbach':gb(g,P),'shells':shells(s,P),'wave_bands':waves(w,prime),'bilateral':bilateral(bi,prime),'scope':'Standalone independent set generation and physical reconstruction of executed discrete carriers; Gram uses independent direct band outer product in gram.py; analytic certificates separately verified, not a second full physical Weil run.'}
