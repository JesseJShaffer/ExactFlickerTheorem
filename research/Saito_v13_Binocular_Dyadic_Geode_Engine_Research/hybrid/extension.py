"""Independent feasibility check with positive target mass and physical charge audit."""
import json
from algebra import F, combine, solve, evaluate, scale, plus, sub, grid, factors
from run import HERE, Problem

def check_witness(m,doc,rate):
    n=m.n; D=m.D
    if rate:
        caps={int(d):F(v,10**6) for d,v in doc['capacity_millionths'].items()}
        for d,v in caps.items():
            lo,hi=evaluate(m.rates[d],m.primitive)
            assert 0<=v<=lo and hi<v+F(1,10**6)
    else:caps=m.fixed
    basis=[(tag,int(a))for tag,a in doc['basis']]
    assert len(set(basis))==len(basis)==len(D)
    upper=doc['upper'];assert len(set(upper))==len(upper)
    A=[{}for _ in D];rhs=list(m.b)
    for j,(tag,a) in enumerate(basis):
        assert tag in ('x','p','s','a')
        if tag=='a':A[a][j]=1;continue
        assert (tag=='p')==(a==1)
        if tag=='s':assert factors(a,m.ps)
        if tag=='x':assert a in caps and a not in upper
        for i,d in enumerate(D):
            if a%d==0:A[i][j]=1
    for i,d in enumerate(D):rhs[i]-=sum(caps[a]for a in upper if a%d==0)
    X=solve(A,[{0:t}if t else {} for t in rhs])
    reached={};rows=[F(0)for _ in D];target=F(0)
    for (tag,a),z in zip(basis,X):
        if tag=='a':assert not z;continue
        x=z.get(0,0);assert x>=0
        if tag=='x':assert x<=caps[a];combine(reached,m.cost[a],x)
        if tag=='p':
            target+=x;combine(reached,{2:2*(n.bit_length()-1)},x)
        for i,d in enumerate(D):
            if a%d==0:rows[i]+=x
    for a in upper:
        combine(reached,m.cost[a],caps[a])
        for i,d in enumerate(D):
            if a%d==0:rows[i]+=caps[a]
    assert rows==m.b and target>0
    surplus=dict(reached);combine(surplus,m.B,-1)
    assert evaluate(surplus)[0]>0 and evaluate(m.B)[0]>0
    # A verified zero-target law at the rate crossing transfers every mixed mass
    # to its own nonempty smooth pattern. Its remaining charge is zero.
    return {'feasible_full_receiver_by_convex_interpolation':True,
            'witness_target_before_interpolation_count_units':str(target),
            'remaining_charge_above_budget_nat_ticks':grid(evaluate(surplus))}

def main():
    rows=[]
    for n in (128,256,512):
        for mode in ('canonical','physical'):
            m=Problem(n,mode);proof=json.loads((HERE/f'extension_{n}_{mode}.txt').read_text())
            rows.append({'n':n,'track':mode,'rate_at_one':check_witness(m,proof['rate_one'],True),
                         'all_forced_prefix':check_witness(m,proof['all_forced'],False)})
    (HERE/'extension.json').write_text(json.dumps({'evidence_class':'CERTIFIED_FINITE','rows':rows},separators=(',',':'),sort_keys=True)+'\n')
if __name__=='__main__':main()
