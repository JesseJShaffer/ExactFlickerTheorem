"""Source-only quotient windows. No shell primality or target factor bank is imported."""
from bisect import bisect_left,bisect_right
from collections import defaultdict
from fractions import Fraction
from math import isqrt,prod
from arithmetic import (LAYERS,REF,SCALE,DENSITY_SCALE,ceil_div,eft_price,first_after,geode,log_interval,natural_partition,primes_to,rational_string,windows)


def aggregate(n):
    L=n*n; U=L+2*n; C=isqrt(n); bank=primes_to(C); P=first_after(C,bank)
    win=windows(n); names=list(win); ws=[win[key] for key in names]
    rho=prod((Fraction(p-1,p) for p in bank),start=Fraction(1))
    # Below P squared, survivor factors are proved prime by the C source mask.
    cap=min(P*P-1,(U//2)//P); mask=bytearray(cap+1)
    for p in bank:mask[p::p]=b'\1'*(cap//p)
    forced=[p for p in range(P,cap+1) if not mask[p]]
    # Generate only the ordered interval counts of proven products. These counts
    # never identify an individual cofactor to a weighted allocation routine.
    products=sorted(p*q for i,p in enumerate(forced) for q in forced[i:] if p*q<min(P**3,U//2+1))
    assert len(products)==len(set(products))
    totals=[[0]*8 for _ in names];phase_predictions={};per_band={}; scount=rough=paircount=0
    # columns: U2/U4/U6 numerator, definitely removable lower price, EFT low/high,
    # saturated upper on all C-clear slots, per-window floor of scale 1 prediction.
    for d in range(2,n+1):
        a=L//d+1;b=U//d
        assert a>n
        rank=bytearray(b-a+1);head=bytearray(b-a+1)
        for p in bank:
            start=max(p*p,ceil_div(a,p)*p)
            for q in range(start,b+1,p):
                if p<=5:head[q-a]=1
                else:rank[q-a]+=1
        end=min(b,P**3-1)
        known=bisect_right(products,end)-bisect_left(products,a) if end>=a else 0
        paircount+=known
        removable=[[] for _ in names];sublow=[0]*len(names);subhi=[0]*len(names);cube_upper=[0]*len(names)
        for j,r in enumerate(rank):
            if head[j]:continue
            q=a+j;u=d*q-L;assert 1<=u<=2*n
            scount+=1;gg=[geode(k,r) for k in (2,4,6)];price=log_interval(q)
            eft=eft_price(q,C,P,rho) if not r and q>=P**3 else (0,0)
            if not r:rough+=1
            for i,w in enumerate(ws):
                weight=w[u];row=totals[i];v=weight*price[1]
                for k in range(3):row[k]+=gg[k]*v
                if not r:
                    row[6]+=v
                    if q<=end:
                        removable[i].append(weight*price[0]);cube_upper[i]+=v
                    else:
                        sublow[i]+=weight*price[0]*eft[0];subhi[i]+=v*eft[1]
        for i,row in enumerate(totals):
            items=sorted(removable[i]);assert 0<=known<=len(items)
            penalty=sum(items[:known]);row[3]+=penalty
            # Opposite allocations bound the exact small-cube aggregate when
            # only its count, rather than the actual physical positions, is used.
            sublow[i]+=(sum(items)-sum(items[len(items)-known:]) if known else sum(items))*DENSITY_SCALE
            subhi[i]+=(cube_upper[i]-penalty)*DENSITY_SCALE
            row[4]+=sublow[i];row[5]+=subhi[i]
            key=natural_partition(n,d)+"/"+str(d%6)
            pair=phase_predictions.setdefault(key,{}).setdefault(names[i],[0,0]);pair[0]+=sublow[i];pair[1]+=subhi[i]
        if d<=10:per_band[str(d)]={'slots':b-a+1,'forced_pair_count':known,'cofactor_bounds':[a,b]}
    nl,nh=log_interval(n);layers={}
    harmonic=sum((Fraction(1,d) for d in range(2,n+1)),Fraction(0)); hgrid=1<<42;hdn=(harmonic*hgrid).__floor__()
    for name,row in zip(names,totals):
        weight=sum(win[name]);bounds={}
        for k,t,x in zip((2,4,6),(3,10,21),row):
            upper=Fraction(x,t)-row[3]
            bounds[str(k)]={'upper_ln_ticks':str(upper),'C_upper_over_WlogN':str(upper/(weight*nl)),
                'C_upper_over_harmonic_exposure':str(upper*hgrid/(SCALE*weight*hdn)),
                'below_two':upper<2*weight*nl,'below_target':upper<weight*(nl+SCALE)}
        layers[name]={'evidence_class':'CERTIFIED_FINITE','weight':weight,'geode_after_forced_bank':bounds,
             'square_cube_removed_lower_ln_ticks':row[3], 'head_clear_saturated_upper_ln_ticks':row[6],
             'eft_forecast':{'evidence_class':'EMPIRICAL_BISECTION','ln_ticks_times_density_scale':[row[4],row[5]],
                    'C_over_WlogN':[rational_string(row[4],DENSITY_SCALE*weight*nh),rational_string(row[5],DENSITY_SCALE*weight*nl)]}}
    return {'evidence_class':'CERTIFIED_FINITE','n':n,'C':C,'P':P,'exact_bank_cube_limit_exclusive':P**3,'forced_factor_ceiling':cap,'head_surviving_quotient_slots':scount,
            'C_rough_slots':rough,'known_pairs_across_quotient_windows':paircount,'first_windows':per_band,'phase_forecast_intervals':phase_predictions,'layers':layers,
            'ln_N_ticks':[nl,nh],'H_N_minus_one_dyadic42':[hdn,hdn+1],'late_prime_oracle_calls':0,'reference_layers':list(REF)}


def cube_cover(n):
    """Second declared source budget, phase-anchored wheel blocks and exact count boxes."""
    L=n*n;h=(L+2*n)//2
    c=1<<(h.bit_length()//3+1)
    while True:
        b=(2*c+h//(c*c))//3
        if b>=c:break
        c=b
    assert c**3<=h<(c+1)**3
    bank=primes_to(c);P=first_after(c,bank);assert h<P**3
    limit=h//P;assert limit<P*P
    marked=bytearray(limit+1)
    for p in bank:marked[p::p]=b'\1'*(limit//p)
    forced=[p for p in range(P,limit+1) if not marked[p]]
    ws=windows(n);names=list(ws);prices=list(ws.values());D=(2,4,6);T=(3,10,21); totals=[[0,0,0,0,0] for name in names]
    by_phase={}; blind_slots=exact_count=pairtotal=0; coord=0
    # Quotient cells are pulled back from the fixed physical subdivision of I_N.
    period=30*max(1,(2*n)//240);blocks,sliver=divmod(2*n,period)
    cuts=[i*period for i in range(blocks+1)]
    if sliver:cuts.append(2*n)
    assert cuts[0]==0 and cuts[-1]==2*n and all(x<y for x,y in zip(cuts,cuts[1:]))
    for d in range(2,n+1):
        a=L//d+1;b=(L+2*n)//d
        rank=bytearray(b-a+1);head=bytearray(b-a+1)
        for p in bank:
            start=max(p*p,ceil_div(a,p)*p)
            for q in range(start,b+1,p):
                if p<=5:head[q-a]=1
                else:rank[q-a]+=1
        for i in range(len(cuts)-1):
            lo=(L+cuts[i])//d+1;hi=(L+cuts[i+1])//d
            if hi<lo:continue
            composite=0
            for p in forced[:bisect_right(forced,isqrt(hi))]:
                lower=max(p,ceil_div(lo,p));upper=hi//p
                if upper>=lower:composite+=bisect_right(forced,upper)-bisect_left(forced,lower)
            values=[[] for name in names];slot=0
            for q in range(lo,hi+1):
                j=q-a
                if head[j]:continue
                u=d*q-L;assert cuts[i]<u<=cuts[i+1]
                rank_here=rank[j];g=[geode(k,rank_here) for k in D];lp,hp=log_interval(q)
                for l,W in enumerate(prices):
                    w=W[u];row=totals[l]
                    for k in range(3):row[k]+=g[k]*w*hp
                    if not rank_here:values[l].append((w*lp,w*hp))
                slot+=rank_here==0
            assert 0<=composite<=slot
            blind_slots+=slot;pairtotal+=composite;exact_count+=slot-composite;coord+=1
            for l,value in enumerate(values):
                val=sorted(x for x,y in value);upperval=sorted(y for x,y in value)
                penalty=sum(val[:composite]); totals[l][3]+=penalty
                totals[l][4]+=sum(upperval[composite:]);key=natural_partition(n,d)+'/'+str(d%6)
                cell=by_phase.setdefault(key,{}).setdefault(names[l],[0,0]);cell[0]+=sum(val[:slot-composite]);cell[1]+=sum(upperval[composite:])
    nl,nh=log_interval(n);rows={}
    for nm,row in zip(names,totals):
        w=sum(ws[nm]);bounds={}
        for degree,t,v in zip(D,T,row):
            upper=Fraction(v,t)-row[3]
            bounds[str(degree)]={'upper_ln_ticks':str(upper),'C_upper_over_WlogN':str(upper/(w*nl)),
                        'below_two':upper<2*w*nl,'below_target':upper<w*(nl+SCALE)}
        rows[nm]={'geode_after_forced_bank':bounds,'exact_aggregate_allocation_upper_ticks':row[4],
                  'aggregate_C_upper_over_WlogN':rational_string(row[4],w*nl),'aggregate_below_target':row[4]<w*(nl+SCALE)}
    return {'evidence_class':'CERTIFIED_FINITE','C':c,'P':P,'P_cubed':P**3,'max_cofactor':h,'P_squared':P*P,'forced_factor_ceiling':limit,
        'physical_anchor':L+1,'phase_period':period,'phase_anchor_residue':(L+1)%period,'complete_periods':blocks,'residual_width':sliver,'phase_boundaries_offsets':cuts,'known_rough_slots':blind_slots,'forced_product_counts':pairtotal,'exact_unseen_prime_slots':exact_count,
        'quotient_cell_count':coord,'individual_target_truth_queries':0,'layers':rows,'projected_phase_interval_ticks':by_phase}


def target_budget(n,shallow,deep):
    """Open valuations from the input bank; never label the shell addresses."""
    from arithmetic import LN2,coarse_price,fine_price
    L=n*n;U=L+2*n;C=shallow['C'];small=primes_to(C);P=shallow['P'];assert n<P*P
    flags=bytearray(n+1)
    for p in small:flags[p*p::p]=b'\1'*((n-p*p)//p+1)
    # Every unmarked integer through N is prime by the P^2 onset.
    known=[p for p in range(2,n+1) if not flags[p]]
    cuts=[]
    for p in known:
        power=p
        while power<=U:
            first=(L//power+1)*power-L
            if first<=2*n:cuts.append((p,power,first))
            power*=p
    windows_by_name=windows(n);rows={};lv,hv=log_interval(U)
    for name,weights in windows_by_name.items():
        total=sum(weights[u]*log_interval(L+u)[0] for u in range(1,2*n+1));cheap=sum(weights[u]*coarse_price(L+u)[0] for u in range(1,2*n+1))
        known_upper=fine=0
        for p,modulus,first in cuts:
            val=sum(weights[first::modulus]);known_upper+=val*log_interval(p)[1];fine+=val*fine_price(p,5)[1]
        caps={}
        for policy,upper in [('shallow_U6',shallow['layers'][name]['geode_after_forced_bank']['6']['upper_ln_ticks']),
                             ('deep_U6',deep['layers'][name]['geode_after_forced_bank']['6']['upper_ln_ticks']),
                             ('deep_count_allocation',deep['layers'][name]['exact_aggregate_allocation_upper_ticks'])]:
            u=Fraction(upper);lower=total-known_upper-u
            native_lo=Fraction(cheap-fine,32)-u/LN2[0]
            min_count=max(0,ceil_div(lower.numerator,lower.denominator*max(weights)*hv))
            caps[policy]={'lower_ln_ticks':str(lower),'lower_ln_per_weight':str(lower/(SCALE*sum(weights))),
                          'two_scale_lower_bits_per_weight':str(native_lo/sum(weights)),'two_scale_positive':native_lo>0,
                          'min_prime_count':min_count,'positive':lower>0}
        rows[name]={'total_lower_ln_ticks':total,'known_upper_ln_ticks':known_upper,'prime_power_progressions':len(cuts),'bounds':caps}
    return {'evidence_class':'CERTIFIED_FINITE','known_prime_cutoff':n,'known_source_prime_count':len(known),
            'known_prime_list_derived_from_C':C,'known_small_mask_factor_horizon':C,'known_exponents':'sum of weights on physical multiples of each p power',
            'target_individual_primality_tests':0,'layers':rows}


def forecast_case(n):
    a=aggregate(n);b=cube_cover(n);a['prospective_target_budget']=target_budget(n,a,b);a['cube_covering_bank']=b;return a
