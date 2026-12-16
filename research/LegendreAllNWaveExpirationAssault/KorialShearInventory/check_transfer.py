"""Pool the ordered pair charge against all mixed credits on the same upper prime."""
from check_inventory import second, Counter, ppm, pulse, frozen
from math import isqrt


def pool(n,data,D,H,trans,table,A,sector,tally):
    b,s,z,T,cols,early,h,twin,bank,by_owner,by_slot,credit=data
    raw=5*sum(p*second(M) for p,(M,J,Z,B) in table.items())
    edges=sum(J for M,J,Z,B in table.values())
    refund=5*sum(p*second(J-M+1) for p,(M,J,Z,B) in table.items())
    ell={p:5*p*(2*M-J-1) for p,(M,J,Z,B) in table.items()}
    total=Counter()
    scale=(3,4,5,6,8)
    L=n*n
    U=L+2*n
    small=frozen(z)
    # Keep the occupancy of the upper column, the distinct mixed cells, and the
    # number of composite cofactors separate. A single address may use two cells.
    for q in H:
        pts=by_owner.get(q,())
        m=len(pts)
        tight=set()
        short=[]
        bare=0
        wall=isqrt(U//q)
        assert wall<=z<q
        for i in pts:
            v=(L+i)//q
            assert v>n and q*v==L+i
            ps=[p for p in by_slot[i] if p<=z]
            short.extend(ps)
            test=None
            for a in small:
                if a>wall:
                    break
                if pulse(a,v):
                    test=a
                    break
            assert test==min(ps,default=None)
            if ps:
                tight.add(i)
                assert min(ps)<=wall and pulse(min(ps),v)
            else:
                assert by_slot[i]==[q]
                bare+=1
        assert tight=={p*q*((U//q//p)-int((U//q//p)%2==0))-L
                       for p in trans.get(q,()) if p<=wall}
        tally["cofactor_square_horizon_first_owner_iff"]+=m
        assert sorted(short)==sorted(trans.get(q,()))
        d=len(short)
        assert m-bare<=d
        high=3*q*second(m)
        orphan=3*q*second(bare)
        assert high-orphan==3*q*(m-bare)*(m+bare-1)
        relief=sum(ell[p] for p in short)
        total.update(high=high,bare_pairs=orphan,covered=high-orphan,
                     mixed=relief,edges=d,composite=m-bare,exterior=bare,
                     excess=max(0,high-orphan-relief))
        for t in scale:
            shift=t*A
            residual=shift*d-relief
            total['joint'+str(t)]+=max(0,high+residual)
            total['split'+str(t)]+=high+max(0,residual)
            total['separate'+str(t)]+=high+sum(max(0,shift-ell[p]) for p in short)
            total['prime'+str(t)]+=orphan+max(0,3*q*(m+bare-1)*d+residual)
    assert total['edges']==edges
    P=raw+total['high']-total['mixed']-refund
    assert P==sector['terminal']['charge']
    caps={}
    for t in scale:
        out={k:raw-t*A*edges+total[k+str(t)] for k in ('joint','split','separate','prime')}
        assert P+refund<=out['joint']<=out['split']<=out['separate']
        assert out['joint']<=out['prime']
        caps[t]=out
    tally.update(shear_price_identity=len(D),upper_composite_cover=len(H),
                 upper_lag_price=1,pooled_upper_debit=len(scale))
    assert total['exterior']+total['composite']==sum(h)
    return dict(raw=raw,refund=refund,exact=P,exterior=total['exterior'],edges=edges,
        composite=total['composite'],bare_pairs=total['bare_pairs'],paid_by_mixed=total['mixed'],
        mixed_shortfall=total['excess'],caps=caps,
        ratio_ppm={t:{k:ppm(x,3*A*A) for k,x in v.items()} for t,v in caps.items()})


def terminal_controls(n,data,src,orig,checks,tally):
    _,_,z,T,_,_,h,twin,_,by_owner,_,credit=data
    layers=[checks['exact'],checks['caps'][4]['joint'],checks['caps'][4]['prime']]
    unit=1<<60
    clone=0
    even=0
    for p,hits in by_owner.items():
        a=sum(twin[i]*(1 if p>z else 1-h[i]) for i in hits)
        assert a%2==0
        w=p*(3 if p>z else 5)
        clone+=w*second(a)
        even+=w*second(a//2)
    assert even==orig["even"]["exposure"] and clone==src['twin']['terminal']['charge']
    def ceiling(row,charge):
        assert row['rate_denominator']==unit
        root=isqrt(row['rate_numerator']*(4*charge+row['weight'])//unit)
        return (row['centered']+root)//2-row['credit']
    prices=[ceiling(orig["on"],x) for x in layers]
    assert orig["on"]["credit"]==credit["real"]
    assert orig["on"]["exposure"]==layers[0] and prices[0]==orig['on']['cost']
    cut=T['b_rows']-T['P']
    assert cut<=min(prices)
    assert ceiling(orig["even"],even)>=orig["even"]["A"]
    tally.update(centered_pair_bound=len(layers)+1,synthetic_zero_prime=3)
    return dict(even_price=ceiling(orig["even"],even),deleted_size=cut,prices=prices,
                safe_on_deleted=all(x>=cut for x in prices),
                floors=[orig["with_refund"]-x for x in prices])
