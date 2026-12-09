"""Marked Newtonian regularization; not a replacement Geode inverse."""
from itertools import combinations
from collections import Counter
from native48 import proper_pairs,ipow

def coeff(k,j):
    if j>k:return 0
    v=1
    for i in range(1,j+1):v=v*(k-i+1)//i
    return v

def jet(marks):
    return [(1 if j==1 else 0)-sum(s*coeff(k,j) for n,k,s in marks) for j in range(max(k for n,k,s in marks)+1)]

def run():
    pos=[];neg=[]
    for n in range(384,480):
        if n%2==0 or n%3==0:continue
        k=len(proper_pairs(n))
        if k:(pos if n%4==1 else neg).append((n,k,1 if n%4==1 else -1))
    hist=Counter();checks=0;poles=0;err=0
    for sz in (1,2,3):
        for p in combinations(pos,sz):
            for q in combinations(neg,sz):
                marks=p+q;c=jet(marks)
                if c[0]!=0:err+=1
                idx=next((i for i,v in enumerate(c) if v),None)
                if idx is None:err+=1;continue
                hist[idx]+=1;poles+=int(c[1]==0)
                for h in (-2,-1,0,1,2):
                    F=h-sum(s*ipow(1+h,k) for n,k,s in marks)
                    if F!=sum(v*ipow(h,i) for i,v in enumerate(c)):err+=1
                    checks+=1
    pole=((475,2,-1),(385,3,1));c=jet(pole)
    return {'tile':[384,480],'positive_marks':[list(x) for x in pos],'negative_marks':[list(x) for x in neg],'balanced_mark_sets':sum(hist.values()),'exact_expansion_checks':checks,'violations':err,'multiplicity_histogram':dict(hist),'singular_derivative_sets':poles,'pole_mark_records':[list(x) for x in pole],'pole_jet':c,'pole_regularized_leading_coefficient':c[2],'original_G8_verdict':'SEAL_PERMANENT_NARROW_G8','scope':'Every finite positive-grade balanced mark polynomial has F(1)=0 and F(0)=-1; a finite first nonzero jet exists. This does not make the original reciprocal G finite or prove a full mark-retaining inverse.'}
