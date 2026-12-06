"""Dynamic programming over admissible positive-subtree prunings."""
from fractions import Fraction as F

def optimize_tree(n,Q,ps,stats,den,loss_index):
    weights={1:1};total=den;results=[]
    def odd(d,j):
        # A retained negative node forces its signed base coefficient. Each
        # positive child is optional, with a nonnegative independent optimum.
        value=-stats[d][0]-stats[d][loss_index];terms={d:-1}
        for k,p in enumerate(ps[:j]):
            m=d*p
            if m>Q:break
            if k and m*ps[k-1]>Q:break
            v,t=even(m,k)
            if v>0:value+=v;terms.update(t)
        return value,terms
    def even(d,j):
        # All immediate negative children are mandatory if this subtree is kept.
        value=stats[d][0]-stats[d][loss_index];terms={d:1}
        for k,p in enumerate(ps[:j]):
            v,t=odd(d*p,k);value+=v;terms.update(t)
        return value,terms
    best=(1,den,{1:1})
    for j,p in enumerate(ps):
        val,terms=odd(p,j);assert val<=0
        total+=val;weights.update(terms);results.append([p,str(F(total,den))])
        if total>0:best=(p,total,dict(weights))
    p,v,coeff=best
    return {'evidence_class':'CERTIFIED_FINITE','prime':p,'margin':str(F(v,den)),
            'weights':coeff,'first_nonpositive':next((t for t,v in results if F(v)<=0),None)}
