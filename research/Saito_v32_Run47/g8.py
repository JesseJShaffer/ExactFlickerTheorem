"""Five-term inverse chart, cancellation-centered W fixed-point enclosure.
Compare with direct 16-term interval bisection, not an optimized inverse.
"""
from directed import I,Q,OPS,COST,charge,ZERO,ONE,isum,choose

def chart(u):return (ONE+u)/(ONE-u)
def atanh_box(u,n):
    s=ZERO;v=u;u2=u*u
    for j in range(n):
        charge(2);s=s+v.scale(1,2*j+1);v=v*u2
    charge(2);tail=(v.scale(1,2*n+1))/(ONE-u2)
    return I(s.l,s.h+tail.h)

def center(A):
    OPS.clear(); COST.clear(); charge(1); z=I.rat(1,2*A)
    ts={k:-z.pow(k-1).scale(1,k) for k in (3,5,7,9)}
    T=isum(ts.values());M={j:isum(t.scale(choose(k,j)) for k,t in ts.items()) for j in range(1,10)}
    d=ONE-M[1];assert d.l>0 and T.h<0
    Td=T/d
    coeff={j:M[j]*T.pow(j-1)/d.pow(j) for j in range(2,10)}
    def mapping(w):
        # Horner form; no recomputation of powers at each step.
        y=coeff[9]
        for j in range(8,1,-1): y=coeff[j]+w*y
        return ONE+w*w*y
    w=I(0,2*Q);fw=mapping(w)
    lip=isum(c.mag().scale(j*2**(j-1)) for j,c in coeff.items())
    assert fw.l>=w.l and fw.h<=w.h and lip.h<Q
    # Explicit contraction in complete real interval, outward-rounded iterates.
    for n in range(1,12):
        charge(3);fw=mapping(w);w=I(max(w.l,fw.l),min(w.h,fw.h))
        u=z*(ONE+Td*w)
        tail=z.pow(11).scale(1,11)/(ONE-z*z)
        assert 0<u.l<=u.h<=z.h
        out=chart(I(max(0,u.l-tail.h),u.h))
        if out.width()*10**18<=Q:break
    assert out.width()*10**18<=Q
    cost=dict(OPS);c=sum(cost.values());int_cost=COST["integer_arithmetic"]
    OPS.clear();COST.clear();lo=0;hi=z.h;iterations=0
    while True:
        out2=chart(I(lo,hi))
        if out2.width()*10**18<=Q:break
        charge(2);mid=(lo+hi)//2;v=atanh_box(I(mid,mid),16)
        if v.h<z.l:lo=mid
        elif v.l>z.h:hi=mid
        else:
            # derivative atanh >=1, any uncertainty can be propagated in u
            charge(4);lo=max(lo,mid-max(0,v.h-z.l));hi=min(hi,mid+max(0,z.h-v.l))
        charge(2);iterations+=1;assert iterations<160
    assert max(out.l,out2.l)<=min(out.h,out2.h)
    dc=dict(OPS);dcost=sum(dc.values());base_int=COST["integer_arithmetic"]
    return {'A':A,'centered_ratio_ticks':out.pair(),'baseline_ratio_ticks':out2.pair(),'width_ticks':out.width(),'width_le_1e18':True,'d_ticks':d.pair(),'T_ticks':T.pair(),'contraction_upper_ticks':lip.h,'fixed_point_steps':n,'centered_ops':cost,'centered_iv_ops':c,'centered_counted_integer_arithmetic':int_cost,'baseline_counted_integer_arithmetic':base_int,'fewer_counted_integer_arithmetic':int_cost<base_int,'atanh16_ops':dc,'atanh16_iv_ops':dcost,'atanh16_bisections':iterations,'fewer_interval_primitives':c<dcost,'overlap':True}

def run():
    rows=[center(A) for A in (24,120,720,2310,30030,510510)]
    return {'tick_den':Q,'rows':rows,'all_six':all(r['width_le_1e18'] for r in rows),'beats_atanh16_primitives':all(r['fewer_interval_primitives'] and r['fewer_counted_integer_arithmetic'] for r in rows),'live_physical_fixed_point_proved':False,'full_promotion_ready':False,'verdict':'NARROW_G8_ONLY','cost_scope':'Unit-cost arithmetic model: counted interval primitives and integer +,-,*,//,% and absolute-value operations inside interval functions, coefficient binomials, and principal inverse loops. No CPU, bit complexity, allocations or control comparisons. Same target width; not a best-in-class inverse comparison.','branch_guard':'T<0, d>0, [0,2] self-map, Lipschitz<1; positive inverse truncated root, full-series tail via derivative >=1.'}
if __name__=='__main__':
    from replay import dump
    d=run();dump('SKILL_G8_FULL_GATE.json',d);print([(r['A'],r['width_ticks'],r['centered_iv_ops'],r['atanh16_iv_ops']) for r in d['rows']])
