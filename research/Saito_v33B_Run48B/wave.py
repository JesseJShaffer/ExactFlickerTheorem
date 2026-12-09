"""Symbolic frame-band certificates: no frame-index masks or singleton bands.
All positive source masks below are OFFSET sets, never frame sets.
"""
from collections import defaultdict
from bisect import bisect_right
from common import root,ceildiv,count_ap,crt,prod

def carrier(A,d,P):
    head=[p for p in P if p<=A and A%p==0]
    return [a for a in range(A) if all((a+d)%p for p in head)],head

def band(A,d,j0,j1,S,head,P):
    assert j1>j0
    U=(j1+1)*A+d-1;rows={};visits=0;zero_singleton_bands=0;single_source_APs=0
    for q in P:
        if q*q>U:break
        if q in head:continue
        inv=pow(A%q,q-2,q);g=defaultdict(list)
        for a in S:
            r=-(a+d)*inv%q;l=max(j0,ceildiv(q*q-a-d,A))
            n=count_ap(l,j1,q,r);visits+=1
            if not n:continue
            single_source_APs+=int(n==1)
            # A source progression may have zero or one hit; it is not a macro cell.
            # Exact cofactor phase exclusion: a smaller prime covering the entire
            # source progression certifies that q cannot be first owner in this band.
            j=l+(r-l)%q;u=(j*A+d+a)//q;h=(j1-j)//q
            possible=True
            for p in P:
                if p>=q or p*p>U//q:break
                if p in head:continue
                visits+=1
                # A smaller prime can cover the whole cofactor progression.
                # Count the congruence, including clipped one-hit source APs.
                if A%p==0:
                    hit=h+1 if u%p==0 else 0
                else:hit=count_ap(0,h,p,-u*pow(A%p,p-2,p)%p)
                if hit==h+1:possible=False;break
            if possible:g[r].append(a)
        if g:rows[q]={r:frozenset(v) for r,v in g.items()}
    order=sorted(rows,key=lambda q:(-max(map(len,rows[q].values())),q));cap=0;raw=0;joins=0;union=set()
    for q in order:
        raw+=max(map(len,rows[q].values()))
        for ss in rows[q].values():union.update(ss)
    for i in range(0,len(order),2):
        q=order[i];g=rows[q];best=max(map(len,g.values()))
        if i+1<len(order):
            p=order[i+1];hh=rows[p];best=max(best,max(map(len,hh.values())));iv=pow(q%p,p-2,p)
            for a,s in g.items():
                for b,t in hh.items():
                    r=a+q*((b-a)*iv%p);joins+=1
                    if count_ap(j0,j1,p*q,r):best=max(best,len(s|t))
        cap+=best
    # Source-to-offset cut with post-cubic prime-index packing. Each tail
    # owner is distinct in a frame, its cofactor is prime and antitone.
    tail=[q for q in order if 2*q>=A and q*q*q>U]
    tail_union=set();tail_rank=0
    if tail:
        from bisect import bisect_left
        t=min(tail);k=bisect_left(P,t)
        for q in tail:
            for ss in rows[q].values():tail_union.update(ss)
        for n in range(1,len(tail)+1):
            if k+2*n-2>=len(P):raise ArithmeticError("packing source horizon incomplete")
            if all(P[k+i]*P[k+2*n-i-2]<=U for i in range(n)):tail_rank=n
            else:break
        tail_rank=min(tail_rank,len(tail_union))
    packed=sum(max(map(len,rows[q].values())) for q in order if q not in tail)+tail_rank
    cap=min(cap,len(union),len(S),packed)
    # Disjoint offset subsets: each subset has its own conservative pair cap.
    # Only refine when the full carrier is saturated; no target labels used.
    deficiencies=[]
    if cap==len(S) and len(S)>=4:
        parts=[set(S[i::4]) for i in range(4)]
        for part in parts:
            z=0
            for i in range(0,len(order),2):
                q=order[i];g=rows[q];best=max(len(v&part) for v in g.values())
                if i+1<len(order):
                    p=order[i+1];hh=rows[p];best=max(best,max(len(v&part) for v in hh.values()));iv=pow(q%p,p-2,p)
                    for r,s in g.items():
                        for t,u in hh.items():
                            joins+=1
                            if count_ap(j0,j1,p*q,r+q*((t-r)*iv%p)):best=max(best,len((s|u)&part))
                z+=best
            deficiencies.append(max(0,len(part)-z))
        cap=min(cap,len(S)-sum(deficiencies))
    return {'lo':j0,'hi':j1,'cap':cap,'supply':len(S),'raw_additive':raw,'pair_joins':joins,'phase_checks':visits,'margin':len(S)-cap,'source_count':len(rows),'singleton_macro_populations':zero_singleton_bands,'single_hit_source_progressions':single_source_APs,'post_cubic_tail_owner_count':len(tail),'post_cubic_tail_rank_cap':tail_rank,'packed_cut_cap':packed,'disjoint_subset_deficiencies':deficiencies}

def macro(A,d,P,limit=None):
    S,head=carrier(A,d,P);j=1;out=[];attempts=0;maxend=4*A if limit is None else limit
    # Predetermined bands of width at most 16; binary refinement if necessary.
    # No single-frame population evaluation; minimum band width two.
    while j<=maxend:
        width=16
        while width>=2:
            b=band(A,d,j,j+width-1,S,head,P);attempts+=1
            if b['margin']>0:out.append(b);j+=width;break
            width//=2
        else:break
    return {'A':A,'delta':d,'W_head':prod(head),'slots':len(S),'L':j,'bands':out,'attempts':attempts,'singleton_macro_populations':0,'forecast_label_queries':0,'finite_search_end':maxend,'certified_live_through':j*A+d-1}

def audit(row,P):
    A=row['A'];d=row['delta'];S,_=carrier(A,d,P);checks=0;min_live=len(S)
    for b in row['bands']:
        for j in range(b['lo'],b['hi']+1):
            c=0
            for a in S:
                x=j*A+d+a
                if not any(x%p==0 for p in P[:bisect_right(P,root(x))]):c+=1
            assert c>=b['margin'],(A,d,j,c,b)
            checks+=1;min_live=min(min_live,c)
    return {'A':A,'delta':d,'frames_checked':checks,'min_actual_live':min_live,'all_caps_sound':True}
