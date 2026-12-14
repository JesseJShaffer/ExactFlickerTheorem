"""Sparse exact elimination for a proposed feasible support; equations are never dropped silently."""
from fractions import Fraction as F
from heapq import heappop,heappush

def solve_sparse(rows,rhs,nvars):
    a=[{j:F(v) for j,v in row.items() if v} for row in rows]
    b=[F(x) for x in rhs]
    neighbors=[set() for _ in range(nvars)]
    heap=[]
    for i,row in enumerate(a):
        for v in row:neighbors[v].add(i)
        if row:heappush(heap,(len(row),i))
        elif b[i]:return
    piv=[]
    while heap:
        count,i=heappop(heap); row=a[i]
        if len(row)!=count:continue
        v=min(row,key=lambda k:(len(neighbors[k]),k))
        t=row.pop(v);neighbors[v].remove(i)
        b[i]/=t
        for j in row:row[j]/=t;neighbors[j].remove(i)
        for k in tuple(neighbors[v]):
            other=a[k];mul=other.pop(v)
            for j,val in row.items():
                x=other.get(j,0)-mul*val
                if x:
                    other[j]=x;neighbors[j].add(k)
                elif j in other:
                    del other[j];neighbors[j].discard(k)
            b[k]-=mul*b[i]
            if other:heappush(heap,(len(other),k))
            elif b[k]:return
        neighbors[v].clear()
        piv.append((v,row,b[i]));a[i]={}
    if len(piv)!=nvars:return
    result=[0]*nvars
    for v,row,offset in reversed(piv):result[v]=offset-sum(term*result[j] for j,term in row.items())
    return result
