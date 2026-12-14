"""Price the six archived v13 pointwise breakpoint primal bases in physical count units."""
import argparse
import json
from fractions import Fraction as F
from hashlib import sha256
from math import prod
from pathlib import Path
from algebra import combine,solve,factors,evaluate,plus,times,scale,sub,divide,grid,log_bounds,TICK,ZERO
from model import Model,powers

HERE=Path(__file__).resolve().parent

def snap(pair):
    scale=1<<160
    a,b=pair
    return F(a.numerator*scale//a.denominator,scale),F(-(-b.numerator*scale//b.denominator),scale)

def run(saved):
    n=saved['N'];mode=saved['mode'];nn=2*n;L=n*n;U=L+nn;k=n.bit_length()-1
    model=Model(n,mode,'T0','PW')
    basis=[(a,int(b)) for a,b in saved['basis']];upper=saved['capped']
    assert len(basis)==len(model.D) and len(set(basis))==len(basis)
    # Symbolic basis for all occurrences of 1/log(L/d), identifying rational multiples.
    ps=model.ps;classes={};inverse={};rate={};ell={}
    for d in range(2,n+1):
        z={2:2*k};combine(z,factors(d,ps),-1)
        keyprime=min(z);norm=z[keyprime]
        primitive=tuple((p,F(v,norm)) for p,v in sorted(z.items()))
        if primitive not in classes:
            classes[primitive]=d
            inverse[d]=snap(divide((F(1),F(1)),evaluate(z)))
        rep=classes[primitive]; repr_norm=ell[rep][keyprime] if rep in ell else norm
        ell[d]=z
        rate[d]={rep:F(nn*repr_norm,d*norm)}
    # A constant plus C times a linear combination of reciprocal log prices.
    A=[{} for _ in model.D]; rhs=[{0:b} for b in model.b]
    for i,d in enumerate(model.D):
        for j,(kind,p) in enumerate(basis):
            if kind=='a':
                if p==i:A[i][j]=1
            elif p%d==0:A[i][j]=1
        for a in upper:
            if a%d==0:combine(rhs[i],rate[a],-1)
    entries=solve(A,rhs)
    mixed={};smo=[];total={}
    for (tag,d),exp in zip(basis,entries):
        if tag=='a':
            assert not exp;continue
        if tag=='x':
            assert d not in upper;mixed[d]=exp
        else:
            assert tag=='s' and d>1
            rad=prod(factors(d,ps))
            smo.append((d,rad,exp))
        combine(total,exp)
    for d in upper:
        assert d not in mixed
        mixed[d]=rate[d];combine(total,rate[d])
    assert total=={0:nn}
    # Directly impose the true charge equation using the reconstructed mixed masses.
    # The new threshold enclosure has no input from v13's dual or archived breakpoint.
    budget={2:nn*2*k}
    for p in ps:
        exponent=F(nn,p-1) if mode=='canonical' else sum(U//q-L//q for q in powers(p,U))
        combine(budget,{p:1},-exponent)
    denom=ZERO
    def at(exp):
        return evaluate({p:v for p,v in exp.items() if p},inverse.__getitem__)
    for d,exp in mixed.items():
        combine(budget,ell[d],-exp.get(0,0))
        denom=plus(denom,times(evaluate(ell[d]),at(exp)))
    C=snap(divide(evaluate(budget),denom))
    old_lo,old_hi=[F(v,TICK) for v in saved['source_breakpoint_grid66']]
    assert old_lo<=C[1] and C[0]<=old_hi
    assert list(grid(C))==saved['source_breakpoint_grid66']
    def actual(exp):
        b=exp.get(0,0)
        return plus((b,b),times(C,at(exp)))
    for d,w in mixed.items():
        assert actual(w)[0]>=0
        free=dict(rate[d]);combine(free,w,-1)
        assert actual(free)[0]>=0
    for row,b in zip(model.D,model.b):
        lhs={}
        for _,r,v in smo:
            if r%row==0:combine(lhs,v)
        for d,v in mixed.items():
            if d%row==0:combine(lhs,v)
        assert lhs=={0:b}
    pos=[];zero=[]
    for raw,rad,e in smo:
        if not e:zero.append((raw,rad));continue
        a=actual(e);assert a[0]>0,('indeterminate support',n,mode,raw,grid(a));pos.append((raw,rad,e))
    bad=[(raw,rad,e) for raw,rad,e in pos if rad>U]
    good=[(raw,rad,e) for raw,rad,e in pos if rad<=U]
    def mass(rows):
        z={}
        for _,__,e in rows:combine(z,e)
        return actual(z)
    sw=mass(pos);pw=mass(bad);pb=F(len(bad),len(pos))
    def maximum(rows,ix):
        val=max(t[ix] for t in rows)
        return {'integer':str(val),'digits':len(str(val))}
    largest_rad=max(rad for _,rad,_ in pos)
    maxmass=mass([item for item in pos if item[1]==largest_rad])
    groups={}
    for d in range(2,n+1):
        r=prod(factors(d,ps))
        groups.setdefault(r,[]).append(d)
    wide=max(groups,key=lambda r:len(groups[r]))
    powers_profile={'mixed_columns':n-1,'distinct_squarefree_columns':len(groups),
            'distinct_full_divisor_columns':n-1,'largest_collision_radical':wide,
            'largest_collision_width':len(groups[wide]),'all_twopowers_in_one_squarefree_column':groups[2]}
    all_s=[(r,d) for r,d,_ in smo]
    profiles_by_rad={}
    for raw,rad,e in smo:profiles_by_rad.setdefault(rad,[]).append(raw)
    assert len(profiles_by_rad)==len(smo)
    return {'evidence_class':'CERTIFIED_FINITE','N':n,'mode':mode,'physical_upper':U,
            'basis_rows':len(entries),'smooth_basic_rows':len(smo),'positive_smooth_rows':len(pos),
            'zero_basic_smooth_rows':len(zero),'zero_basic_oversized_rows':sum(r>U for _,r in zero),
            'positive_oversized_rows':len(bad),'oversized_fraction_of_positive_smooth_support':str(pb),
            'raw_nonsquarefree_basis_smooth_rows':sum(a!=r for a,r in all_s),
            'oversized_fraction_of_basis_smooth_support':str(F(len(bad)+sum(r>U for _,r in zero),len(smo))),
            'positive_smooth_count_units':grid(sw),'oversized_smooth_count_units':grid(pw),
            'oversized_fraction_of_all_addresses':grid(scale(pw,F(1,nn))),
            'oversized_fraction_of_all_smooth_mass':grid(divide(pw,sw)),
            'largest_positive_raw':maximum(pos,0),'largest_basic_raw':maximum(all_s,0),
            'largest_positive_radical':maximum(pos,1),'largest_basic_radical':maximum(all_s,1),
            'largest_positive_radical_count_units':grid(maxmass),'mixed_prime_power_profiles':powers_profile,
            'remaining_physical_radicals':len(good),'C_by_primal_only':grid(C),
            'v13_breakpoint':saved['source_breakpoint_grid66']}

def main():
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');p.add_argument('--check',action='store_true')
    args=p.parse_args()
    path=HERE/'legacy'/'phantom_bases.json';saved=json.loads(path.read_bytes())
    rows=[run(r) for r in saved['rows']]
    data={'evidence_class':'CERTIFIED_FINITE','target_label_queries':0,'dyadic_denominator':TICK,
          'source_v13_sha256':saved['v13_prospective_sha256'],'extracted_bases_sha256':sha256(path.read_bytes()).hexdigest(),'rows':rows}
    dst=HERE/'phantom.json';s=(json.dumps(data,separators=(',',':'),sort_keys=True)+'\n').encode()
    if args.write:dst.write_bytes(s)
    else:assert dst.read_bytes()==s
if __name__=='__main__':main()
