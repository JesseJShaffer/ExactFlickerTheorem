#!/usr/bin/env python3
"""Two-axis head budgets, #163 quotient digits, signed #171 first owners."""
from bisect import bisect_right
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod, isqrt
import json
from verify_unlifted_pair_wave import (SHELLS, source_bank, prefix_waves, proper_flicker_rows,
    factorial_ruler, grid, pulse, profile, profile_from_flicker, exact_species, root_floor,
    power_cutoff, log_ratio, margin, SCALE, slide, HERE)


R = 500
TICK = 1_000_000_000_000_000
BINS = 3000


def ceildiv(a,b):
    return -(-a//b)


def envelope(cnt):
    # G(s) is s times a relative error. Directed integers only.
    hi = 10*R
    U = [0]*(hi+1)
    L = [0]*(hi+1)
    U[hi] = L[hi] = TICK//1000000
    for step in range(512):
        old = (list(U),list(L))
        for j in reversed(range(R,hi)):
            if j >= 2*R:
                L[j] = L[j+1] + ceildiv(U[j-R],j-R)
            u = ceildiv(TICK,R) if j<3*R else ceildiv(L[j-R],j-R)
            if j==3*R-1:
                u = max(u,ceildiv(L[2*R],2*R))
            U[j] = U[j+1]+u
        if (U,L)==old:
            break
    else:
        raise ArithmeticError("no finite majorant")
    # A separate certificate check uses only inequalities, no iteration count.
    for j in range(R,hi):
        assert U[j]>=U[j+1]>0
        if j<3*R:
            assert R*(U[j]-U[j+1])>=TICK
        if j>=3*R-1:
            i=max(j-R,2*R)
            assert i*(U[j]-U[j+1])>=L[i]
        if j>=2*R:
            assert L[j]>=L[j+1]>0
            assert (j-R)*(L[j]-L[j+1])>=U[j-R]
        cnt['directed_cells']+=1
    for G in (U,L):
        assert G[hi]==TICK//1000000
        assert G[9*R]*1331<=1800*G[hi]
    assert 2*1000>=1331
    return U,L,step


def analytic_receipt(cnt):
    U,L,step=envelope(cnt)
    # Signed weights on the original cubic and promoted 9/20 future cuts.
    assert log_ratio(2,1)[1]<694*SCALE//1000
    assert margin(19200)['full']>=1987010537
    prices=[]
    for a,r in ((1000,16),(1000,17),(1000,51),(1140,10),(1200,9),
                (1350,7),(1350,8),(1350,9),(1350,12),(1350,16),(1350,17),
                (1350,10),(1200,10),(1140,11),(1140,12)):
        top=min(10*R,74*r*R//100)
        plus=ceildiv(L[top]*R*SCALE,TICK*top)
        minus=pairs=0
        upper=SCALE-log_ratio(BINS,a)[0]+ceildiv(U[top]*R*SCALE,TICK*top)+1
        low=1987010537 if a==1000 else SCALE-log_ratio(BINS,a)[1]
        for i in range(a+1,BINS+1):
            j=min(10*R,(r*R*(3*BINS-2*i)-1)//(4*BINS))
            assert j>=R and 4*BINS*j<r*R*(3*BINS-2*i)
            minus+=ceildiv(SCALE*R*U[j],TICK*j*(i-1))
            upper+=ceildiv(SCALE*R*L[j],TICK*j*(i-1)) if j>=2*R else ceildiv(SCALE,i-1)
            if a==1000 and i>2500:
                assert j>=2*R
                pairs+=ceildiv(694*SCALE*R*L[j],TICK*j*1000*BINS)
            cnt['column_bins']+=1
        # delta=10^-15. Both late axes use the same smaller mask.
        late=ceildiv(101*6*50000*50000*SCALE,100*r*TICK)
        total=low-plus-minus-pairs-late-1
        prices.append(dict(alpha=[a,BINS],root=r,raw_lower=low,supply_loss=plus,
            singleton_loss=minus,edge_loss=pairs,late_loss=late,lower=total,
            bare_upper=upper))
    assert prices[0]['lower']>SCALE//20000 and prices[1]['lower']>SCALE//1000
    assert prices[5]['lower']<0<prices[6]['lower']-45*SCALE//1000
    ladder=[]
    byroot={e['root']:e for e in prices if e['alpha'][0]==1350}
    for a,b in ((16,12),(12,10),(10,9),(9,8),(16,8)):
        saved=SCALE*b*byroot[b]['lower']//(a*byroot[a]['bare_upper'])
        assert saved>SCALE//10
        ladder.append([a,b,saved])
    # Include all directed endpoints so a reader can check the inequalities
    # without trusting or rerunning the iteration.
    return dict(scale=SCALE,bins=BINS,estimates=prices,grid=R,unit=TICK,passes=step+1,
                upper_G=U[R:],lower_G=L[2*R:],surviving_fraction=ladder)


def mask_terms(primes, s, upper, cnt):
    # Express the ruler in units of the current density. Both outgoing
    # transitions first undo the Euler factor. The inclusion costs one.
    def rec(n,t,guard):
        assert t >= (1 if guard else 2)
        if n==0:
            return [(1,1)]
        p=primes[n-1]
        t1=t*p/(p-1)
        terms=rec(n-1,t1,guard)
        if guard and t1<=3:
            cnt['stops']+=1
        else:
            terms.extend((p*d,-w) for d,w in rec(n-1,t1-1,not guard))
        return terms
    terms=rec(len(primes),s,upper)
    assert len(dict(terms))==len(terms)
    return terms


def curve(G,s):
    j=int(s*R)
    if j>=10*R:
        return Q(1,10000)/(s*s)
    f=s*R-j
    return ((1-f)*G[j]+f*G[j+1])/TICK


def synthetic(bank,cnt,data):
    U=[0]*R+data['upper_G']
    L=[0]*(2*R)+data['lower_G']
    ps=bank[bisect_right(bank,3*R):][:13]
    assert len(ps)==13
    costs=[]
    rho=Q(1)
    for p in ps:
        costs.append(1/rho)
        rho*=Q(p-1,p)
    for s in (Q(2),Q(2999,1000),Q(3),Q(3001,1000),Q(77,20),Q(5),Q(9),Q(13)):
        for up in (True,False):
            ts=mask_terms(ps,s,up,cnt)
            val=sum(Q(w,d) for d,w in ts)
            err=(val-rho if up else rho-val)
            assert 0<=err*s<=rho*curve(U if up else L,s)
            for d,w in ts:
                assert sum(v for p,v in zip(ps,costs) if pulse(p,d))<=s/rho
                cnt['cost_checks']+=1
    # All subsets of a smaller label list. Control via product expansion.
    ps=ps[:8]
    for s in (Q(2),Q(59,20),Q(3),Q(7,2),Q(5)):
        lo,hi=(mask_terms(ps,s,u,cnt) for u in (False,True))
        for bits in product((0,1),repeat=len(ps)):
            x=prod(p for p,b in zip(ps,bits) if b)
            assert sum(w*pulse(d,x) for d,w in lo)<=int(x==1)<=sum(w*pulse(d,x) for d,w in hi)
            cnt['all_subsets']+=1


def lag_check(cnt):
    # The two products in h*d' - h'*d are independent after transposition.
    out=[]
    for V,D in ((1,1),(2,5),(3,8),(8,16),(21,10),(31,17)):
        cells=list(product(range(V,2*V),range(D,2*D)))
        bins=Counter(h*d for h,d in cells)
        diff=Counter(abs(h*b-k*d) for h,d in cells for k,b in cells)
        direct=Counter()
        for a,u in bins.items():
            for b,v in bins.items():
                direct[abs(a-b)]+=u*v
        assert diff==direct and diff[0]==sum(c*c for c in bins.values())
        assert sum(diff.values())==V*D*V*D
        assert all(diff[i]<=2*diff[0] for i in diff if i)
        weighted=sum(Q(c,isqrt(i)) for i,c in diff.items() if i)
        assert weighted<=6*diff[0]*isqrt(4*D*V)
        cnt['lag_checks']+=sum(diff.values())
        out.append([V,D,len(bins),diff[0],max((diff[i] for i in diff if i),default=0)])
    return out


def column_control(n,y,z,bank,expected,cnt):
    # Small finite analogue, including nontrivial stop branches and signed masks.
    # The arithmetic cut s below is a stress value, not the limiting exponent.
    head=bank[:bisect_right(bank,y)]
    lo=mask_terms(head,Q(3),False,cnt)
    hi=mask_terms(head,Q(3),True,cnt)
    col=[(1,lo,1)]+[(p,hi,-1) for p in bank[bisect_right(bank,z):bisect_right(bank,n)]]
    L=n*n
    U=L+2*n
    price=ideal=0
    for m,mask,sign in col:
        v=sum(w*(U//(m*d)-L//(m*d)) for d,w in mask)
        exact=sum(all(not pulse(p,u) for p in head) for u in range(L//m+1,U//m+1))
        assert sign*v<=sign*exact
        price+=sign*v
        ideal+=sign*exact
        for d,_ in mask:
            for X in (L,U):
                assert X//(m*d)==(X//m)//d
                assert X%(m*d)==X%m+m*((X//m)%d)
        cnt['joint_products']+=len(mask)
    assert price<=ideal==expected,(price,ideal,expected)
    return [price,ideal,len(lo),len(hi)]


def frame(n,bank,stages,cnt):
    W=max(w for w in stages if w<=n)
    L=n*n
    U=L+2*n
    z=power_cutoff(n,9,20)
    q=bank[bisect_right(bank,z)]
    y=root_floor(n,8)
    ys=min(17,z-1)
    assert (y+1)*q*q>n and prod([q]*5)>U
    heads=sorted(set([root_floor(n,r) for r in (8,9,10,12,16,17)]+[ys,z,1]))
    rows=proper_flicker_rows(n,bank)
    # Primes have no proper-source rows and are restored once in every score.
    levels={h:[2*n-len(rows)]*3 for h in heads}
    counts=Counter()
    owners=Counter()
    promoted=Counter()
    cases={}
    controls=[1]*(2*n)
    final=[1]*(2*n)
    for x,S in rows.items():
        p=S[0]
        T=S[bisect_right(S,z):]
        h=len(T)
        assert h<=4
        edges=[(a,b) for a,b in combinations(T,2) if a*b<=n and a*b*a*b*q>U]
        crosses=[(a,b) for a,b in edges if a*a<=n<b*b]
        base=1-h
        cval=base+len(crosses)
        old=base+len(edges)
        controls[x-L-1]=int(p>y)*base
        final[x-L-1]=int(p>z)*old
        promoted[p]+=base
        for h0 in heads:
            if p>h0:
                levels[h0][0]+=base
                levels[h0][1]+=cval
                levels[h0][2]+=old
        if p>z:
            assert old<=0
            counts['paid_full']+=len(edges)
            if h==4:
                counts['full_four']+=1
        if not y<p<=z:
            continue
        v=x//p
        assert T==[a for a in S if z<a and pulse(a,v)]
        assert all(t>=p for t in S) and x==p*v and q>p
        assert h==0 or cval<=0
        assert all(a==c or b==d for (a,b),(c,d) in combinations(crosses,2))
        assert (cval>0)==(h==0)
        assert base==int(h==0)-max(h-1,0)
        assert (h-1 if h else 0)==sum((1-2*(i%2))*len(list(combinations(T,i))) for i in range(2,h+1))
        if h==4:
            assert v==prod(T)
        full=profile_from_flicker(x,S)
        assert sum(e for a,e in full)<=15
        assert sum(a>n for a,e in full)<=1
        w=prod(a for a,e in full if a<=z for _ in range(e))
        v0=x//w
        assert w>1 and v0*w==x
        late=[a for a,e in full if a>z for _ in range(e)]
        assert prod(late)==v0 and len(late)<=4
        if w*q*q*q>U:
            assert len(late)<=2
            if w<=n:
                assert v0>n
                price=1 if len(late)==1 else (0 if late[0]==late[1] else -1)
                assert price==base
                counts['two_factor_'+str(price)]+=1
        else:
            assert sum(e for a,e in full if a<=z)<=5
        if full[-1][0]>n:
            big=full[-1][0]
            m=x//big
            assert m<=n and m>1 and h<=1 and full[-1][1]==1
            assert profile_from_flicker(m,S)==full[:-1]
            assert sum(e for a,e in full[:-1])<=7
            assert (m==w)==(h==0)
            if h==1:
                assert m==w*T[0]
            cnt['outer_factor_checks']+=1
        if h>=2:
            assert full[-1][0]<=n
            cnt['interior_credit_rows']+=1
        if h==0 and full[-1][0]<=n:
            assert v0==1 and len([a for a,e in full for _ in range(e)])>=5
        if h==0:
            counts['outer_prime' if full[-1][0]>n else 'smooth']+=1
        counts['rank_'+str(h)]+=1
        counts['missing_charge']+=max(h-1,0)
        counts['partial_pairs']+=len(edges)
        counts['crosses']+=len(crosses)
        owners[p]+=base
        label='rank_'+str(h)
        if old>0 and h:
            counts['extra_positive']+=1
            label='extra_positive'
        if h==2 and T[0]*T[1]==v:
            assert base==cval==old==-1
            counts['pure_triprime']+=1
            label='pure_triprime'
        if label not in cases:
            assert full==profile(x,bank)
            assert all(not pulse(a,v) for a in bank[:bisect_right(bank,p-1)])
            cases[label]=dict(x=x,p=p,wave=W,grid=grid(x,W,p),future=T,full=full,
                              species=exact_species(full),edge=edges,cross=crosses,prices=[base,cval,old])
        cnt['first_owners']+=1
    debit=counts['rank_0']-counts['missing_charge']
    assert debit==sum(owners.values())==levels[y][0]-levels[z][0]
    assert levels[z][2]==levels[y][0]-debit+counts['paid_full']
    assert levels[y][2]-levels[z][2]==debit+counts['partial_pairs']
    assert levels[y][1]-levels[z][1]==debit+counts['crosses']
    assert sum(controls)==levels[y][0] and sum(final)==levels[z][2]
    assert counts['smooth']+counts['outer_prime']==counts['rank_0']
    assert counts['two_factor_1']+counts['two_factor_-1']<=counts['rank_0']+counts['rank_2']
    for a,b in combinations(heads,2):
        assert levels[a][0]-levels[b][0]==sum(v for p,v in promoted.items() if a<p<=b)
        cnt['signed_steps']+=1
    # Compare the full-score steps on exactly the same addresses. Reprice
    # with both the new head and its own future list at every step.
    cuts=[bank[bisect_right(bank,root_floor(n,3))],power_cutoff(n,19,50),
          power_cutoff(n,2,5),z]
    physical=[]
    for c in cuts:
        future=bank[bisect_right(bank,c)]
        value=2*n-len(rows)
        for S in rows.values():
            if S[0]>c:
                term=1-len(S)+sum(a*b<=n and a*b*a*b*future>U for a,b in combinations(S,2))
                assert term<=0
                value+=term
        for c0,v0 in physical:
            assert (value-v0)*(c-c0)>=0 and (c!=c0 or value==v0)
        physical.append([c,value])
    assert physical[-1][1]==levels[z][2]
    # Independent reconstruction of the positive debit and repeated credits
    # by quotient traversal, using the physical pulse at p and every extension.
    back=Counter()
    for p in bank[bisect_right(bank,y):bisect_right(bank,z)]:
        prior=bank[:bisect_right(bank,p-1)]
        for v in range(1+L//p,U//p+1):
            if any(pulse(a,v) for a in prior):
                continue
            x=p*v
            assert grid(x,W,p)==[x//W,x%W,v,0] and rows[x][0]==p
            rem=v
            for a in rows[x]:
                while pulse(a,rem):
                    rem//=a
            assert rem==1 or rem>n
            back[p]+=1-sum(a>z and pulse(a,v) for a in rows[x])
            cnt['back_checks']+=1
    assert sorted(back.items())==sorted(owners.items())
    H=W*(n//W)
    assert 2*H>=n
    cnt['proper_profiles']+=len(rows)
    cnt['contained_shifts']+=2*n-H+1
    return dict(N=n,W=W,y=y,z=z,q=q,factorial_ruler=factorial_ruler(n),prices=levels,
        debit=debit,owners=sorted(owners.items()),breakdown=counts,cases=cases,
        H=H,base_min=slide(controls,H),final_min=slide(final,H),full_promotions=physical,
        finite_columns=dict(head=ys,s=3,price=column_control(n,ys,z,bank,levels[ys][0],cnt)))


def constructed_four(bank,cnt):
    p=13
    T=bank[bisect_right(bank,10000):][:4]
    x=p*prod(T)
    n=isqrt(x)
    z=power_cutoff(n,9,20)
    y=root_floor(n,8)
    q=bank[bisect_right(bank,z)]
    assert n*n<x<=n*(n+2) and y<p<=z<min(T) and (y+1)*q*q>n
    assert profile(x,bank)==[(v,1) for v in [p]+T]
    assert all(t*t<=n for t in T)
    assert all(a*b*a*b*q>n*(n+2) for a,b in combinations(T,2))
    assert all(pulse(a,x//p) for a in T)
    cnt['rank_four_constructed']+=1
    return dict(n=n,x=x,y=y,z=z,q=q,owner=p,T=T,prices=[-3,-3,3],
                W=510510,grid=grid(x,510510,p))


def main():
    cnt=Counter()
    data=analytic_receipt(cnt)
    bank=source_bank(max(SHELLS))
    stages=prefix_waves()
    synthetic(bank,cnt,data)
    lag=lag_check(cnt)
    frames=[]
    for n in sorted(set(SHELLS+(538,))):
        f=frame(n,bank,stages,cnt)
        frames.append(f)
        print(n,f['y'],f['z'],f['prices'][f['y']],f['debit'],f['prices'][f['z']],flush=True)
    assert frames[1]['N']==538
    assert frames[1]['cases']['extra_positive']['prices'][2]==1
    out=dict(all_checks_ok=True,native_operator_receipts=cnt,frames=frames,curves=data,lag=lag,
        rank_four=constructed_four(bank,cnt),
        columns=['no_pair','cross','all'],stress_only='finite_columns and synthetic subset controls')
    (HERE/'euler_head_receipt.json').write_text(json.dumps(out,sort_keys=True,indent=1)+'\n')


if __name__=='__main__':
    main()
