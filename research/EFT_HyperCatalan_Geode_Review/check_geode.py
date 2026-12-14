#!/usr/bin/env python3
"""Focused integer controls for marked-terminal Geodes, forests and unary absorption.
No external libraries or destination prime labels. Finite checks, not Lean compilation.
"""
from functools import lru_cache
from itertools import product
from collections import Counter
import json


def factorial(n):
    a=1
    for j in range(2,n+1): a*=j
    return a

def ipow(x,n):
    a=1
    for _ in range(n): a*=x
    return a

def choose(n,k):
    if not 0<=k<=n: return 0
    a=1
    for i in range(1,k+1): a=a*(n-i+1)//i
    return a

def exactdiv(a,b):
    q,r=divmod(a,b)
    assert r==0
    return q

@lru_cache(None)
def comps(n,k):
    if k==0:return ((),) if n==0 else ()
    return tuple((i,)+c for i in range(n+1) for c in comps(n-i,k-1))

def profiles(K,F):
    for n in range(F+1):yield from comps(n,K)

def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def inc(m,i,d=1):return m[:i]+(m[i]+d,)+m[i+1:]

def degree(m,ks):return sum(k*j for k,j in zip(ks,m))

def forest(m,ks,r):
    # coefficient of S^r, including S^0 and empty profile
    F=sum(m); A=degree(m,ks)
    if F==0:return 1
    if r==0:return 0
    L=r+A-F
    den=factorial(L)
    for j in m:den*=factorial(j)
    return exactdiv(r*factorial(A+r-1),den)

@lru_cache(None)
def geode_signed(m,ks):
    i=max(range(len(m)), key=lambda j:m[j])
    parent=inc(m,i)
    return forest(parent,ks,1)-sum(geode_signed(inc(parent,j,-1),ks) for j in range(len(m)) if j!=i and m[j])

@lru_cache(None)
def geode_positive(m,ks):
    # G=1+H G, H=sum_k t_k sum_{r<k} S^r
    if not sum(m):return 1
    total=0
    for i,k in enumerate(ks):
        if not m[i]:continue
        v=inc(m,i,-1)
        for a in product(*(range(x+1) for x in v)):
            b=sub(v,a)
            h=sum(forest(a,ks,r) for r in range(k))
            if h:total+=h*geode_positive(b,ks)
    return total

@lru_cache(None)
def trees(ks,F):
    if F==0:return ((),)
    out=[]
    for k in ks:
        for fc in comps(F-1,k):
            out.extend(product(*(trees(ks,n) for n in fc)))
    return tuple(out)

def tree_profile(t,ks):
    m=(0,)*len(ks)
    if not t:return m
    m=inc(m,ks.index(len(t)))
    for ch in t:m=add(m,tree_profile(ch,ks))
    return m

def eligible(t):
    # paths to leaves with only leaf siblings to the left at each ancestor
    if not t:yield ();return
    for i,ch in enumerate(t):
        for r in eligible(ch):yield (i,)+r
        if ch:break

def replace(t,path,v):
    if not path:return v
    i=path[0];return t[:i]+(replace(t[i],path[1:],v),)+t[i+1:]

def cut(t):
    assert t
    path=();u=t
    while any(u):
        i=next(j for j,ch in enumerate(u) if ch)
        path+=(i,);u=u[i]
    return replace(t,path,()),path,len(u)


def conv(a,b,limit):
    out=Counter()
    for x,c in a.items():
        for y,d in b.items():
            if sum(x)+sum(y)<=limit:out[add(x,y)]+=c*d
    return dict(out)


def main():
    report={}
    for ks,lim in [((2,3,4,5),4),((1,2,3,4,5),3)]:
        cnt=Counter();marks=Counter();n=0;marked=0;inv=0
        for F in range(lim+1):
            for t in trees(ks,F):
                m=tree_profile(t,ks);cnt[m]+=1;n+=1
                paths=tuple(eligible(t));marks[m]+=len(paths);marked+=len(paths)
                if t:
                    s,path,k=cut(t)
                    assert path in tuple(eligible(s))
                    assert tree_profile(s,ks)==inc(m,ks.index(k),-1)
                    assert replace(s,path,((),)*k)==t;inv+=1
                if F<lim:
                    for path in paths:
                        for k in ks:
                            x=replace(t,path,((),)*k)
                            assert cut(x)==(t,path,k);inv+=1
        for m in profiles(len(ks),lim):
            assert cnt[m]==forest(m,ks,1)
            assert marks[m]==geode_signed(m,ks)==geode_positive(m,ks)
        report['tree_'+str(ks[0])]={'trees':n,'marked_leaves':marked,'cut_insert_checks':inv,'profiles':len(tuple(profiles(len(ks),lim)))}
    ks=(2,3,4,5);F=10;rows=0;positive=0
    for m in profiles(len(ks),F):
        g=geode_positive(m,ks);assert g==geode_signed(m,ks)
        c=forest(m,ks,1);L=1+degree(m,ks)-sum(m)
        assert c<=g<=min([L*c]+[forest(inc(m,i),ks,1) for i in range(len(ks))]);positive+=1
        if sum(m):assert sum(geode_positive(inc(m,i,-1),ks) for i in range(len(ks)) if m[i])==c
        rows+=1
    report['geode_coefficients']={'profiles':rows,'max_faces':F,'positive_bounds':positive,'G_1100':geode_positive((1,1,0,0),ks),'G_1010':geode_positive((1,0,1,0),ks),'G_1110':geode_positive((1,1,1,0),ks),'G_2220':geode_positive((2,2,2,0),ks)}
    # Independent polynomial convolution for generalized powers S^r.
    z=(0,)*4;F=6;S={m:forest(m,ks,1) for m in profiles(4,F)};power={z:1};checks=0
    for r in range(9):
        for m in profiles(4,F):assert power.get(m,0)==forest(m,ks,r);checks+=1
        power=conv(power,S,F)
    report['forest_power_coefficients']={'checks':checks,'max_faces':F,'r_max':8}
    # Tutrank insertion identity, including leaf skeleton and arbitrary forest count.
    checks=0
    for m in profiles(4,8):
        A=degree(m,ks)
        for r in range(1,5):
            for u in range(13):
                assert forest((u,)+m,(1,)+ks,r)==forest(m,ks,r)*choose(A+r+u-1,u);checks+=1
    report['unary_absorption']={'checks':checks,'max_unary':12,'max_branch_faces':8,'max_forest_roots':4}
    # Alternating hyper-Catalan and Geode projections: exact integer tests.
    checks=0
    for ks in [(2,3),(2,3,4,5),(1,2,3,4),(2,3,5,8)]:
        signs=(-1,1,-1,1)[:len(ks)]
        c=sum(k*s for k,s in zip(ks,signs));assert sum(signs)==0
        for F in range(9):
            val=sum(geode_signed(m,ks)*prod_signed(m,signs) for m in comps(F,len(ks)))
            assert val==ipow(c,F);checks+=1
    report['balanced_geode_projection']={'checks':checks}
    print(json.dumps(report,indent=2,sort_keys=True))

def prod_signed(m,signs):
    v=1
    for j,s in zip(m,signs):v*=ipow(s,j)
    return v

if __name__=='__main__':main()
