"""Exact continuous laminar allocation; every capacity is rational."""
from fractions import Fraction as Q

def take(segments, amount):
    out=[]; cost=Q(0)
    for value,cap in segments:
        used=min(amount,cap);amount-=used;cost+=value*used
        if cap>used:out.append((value,cap-used))
    assert amount==0
    return cost,out

def trim(segments, amount):
    out=[]
    for value,cap in segments:
        kept=min(cap,amount);amount-=kept
        if kept:out.append((value,kept))
    return out

def laminar_rational(groups, bounds, negative=False):
    current={k:(Q(0),Q(0),sorted(((-v if negative else v),Q(n)) for v,n in values.items())) for k,values in groups.items()}
    while current:
        parents={}
        for key,(base,cost,segments) in current.items():
            lo,hi=bounds[key]
            needed=max(Q(0),lo-base);limit=min(hi-base,sum((n for _,n in segments),Q(0)))
            if needed>limit:raise ArithmeticError(('infeasible',key,lo,hi,base))
            added,segments=take(segments,needed);base+=needed;cost+=added
            segments=trim(segments,limit-needed)
            if not key:
                result=cost+sum((v*n for v,n in segments if v<0),Q(0))
                return -result if negative else result
            parent=parents.setdefault(key[:-1],[Q(0),Q(0),[]])
            parent[0]+=base;parent[1]+=cost;parent[2].extend(segments)
        for data in parents.values():
            merged={}
            for v,n in data[2]:merged[v]=merged.get(v,Q(0))+n
            data[2]=sorted(merged.items())
        current=parents
    return Q(0)

def critical(evaluate):
    f0=evaluate(Q(0));f1=evaluate(Q(1))
    if f0<=0:return {'status':'nonpositive_at_center','delta_crit':'0','D0':str(f0),'D1':str(f1)}
    if f1>0:return {'status':'positive_under_all_box_perturbations','delta_crit':None,'D0':str(f0),'D1':str(f1)}
    lo,hi=Q(0),Q(1);a,b=f0,f1
    for step in range(100):
        mid=(lo+hi)/2;v=evaluate(mid)
        if v>0:lo,a=mid,v
        else:hi,b=mid,v
        if step>=12 and a!=b:
            root=lo+a*(hi-lo)/(a-b)
            if lo<=root<=hi and evaluate(root)==0:
                left=(lo+root)/2;right=(root+hi)/2
                if evaluate(left)>0 and (right==root or evaluate(right)<0):
                    return {'status':'exact_crossing','delta_crit':str(root),'D0':str(f0),'D1':str(f1),'left_witness':[str(left),str(evaluate(left))],'right_witness':[str(right),str(evaluate(right))]}
    raise ArithmeticError('Unresolved rational crossing')
