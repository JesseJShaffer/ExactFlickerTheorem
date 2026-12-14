"""Postcommit factor ledger, prime-power reconstruction, Wallis brackets and diagnostics."""
from collections import Counter,defaultdict
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from math import comb,isqrt,prod,factorial
from arithmetic import (LAYERS,REF,SCALE,DENSITY_SCALE,ceil_div,coarse_price,fine_price,first_after,
                        log_interval,natural_partition,primes_to,rational_string,windows,address)


def fingerprint(x):return {'bits':x.bit_length(),'sha256_big_endian':sha256(x.to_bytes((x.bit_length()+7)//8,'big')).hexdigest()}


def highest_power(p,n):
    v=0
    while n:
        n//=p;v+=n
    return v


def sharp_legs(n):
    c=comb(2*n,n);den=16**n;ps=primes_to(2*n);root=isqrt(2*n)
    interval=prod(p for p in ps if n<p<=2*n);square=medium=1;gap=[]
    for p in ps:
        e=highest_power(p,2*n)-2*highest_power(p,n)
        if 3*p>2*n and p<=n:assert e==0;gap.append(p)
        if p<=root:square*=p**e
        elif p<=n:medium*=p**e
    assert interval*square*medium==c
    assert c*c*(3*n+1)<=den
    def H(x,b):return Fraction(x)+Fraction(1,4)+1/(32*(x+b))
    wallis=[]
    for k in (1,4,16,32):
        assert k<=n
        a=Fraction(comb(2*k,k)**2,16**k)
        lower=a*H(k,Fraction(1,2))/H(n,Fraction(1,2));upper=a*H(k,Fraction(1,4))/H(n,Fraction(1,4))
        upper=min(upper,Fraction(1,3*n+1));measured=Fraction(c*c,den)
        assert lower<=measured<=upper
        ratio=upper/lower; gap_ticks=log_interval(ratio.numerator,ratio.denominator)
        wallis.append({'anchor':k,'bracket_C2_over_16n':[str(lower),str(upper)],'total_width_ln_C_per_n_ticks':[gap_ticks[0]//(2*n),ceil_div(gap_ticks[1],2*n)]})
    check=comb(n*n+2*n,2*n); numerator=prod(range(n*n+1,n*n+2*n+1)); assert check*factorial(2*n)==numerator
    return {'evidence_class':'CERTIFIED_FINITE','prime_interval':'(N,2N]','prime_product':fingerprint(interval),'square_cutoff_exponent_product':fingerprint(square),'midrange_product':fingerprint(medium),'gap_zero_prime_count':len(gap),'stripping_identity':True,'central_binomial':fingerprint(c),
            'central_per_n_ln_ticks':[log_interval(c)[0]//n,ceil_div(log_interval(c)[1],n)],'simple_wallis_upper_ln_per_n_ticks':ceil_div(n*log_interval(16)[1]-log_interval(3*n+1)[0],2*n),
            'higher_order_wallis':wallis,'shell_binomial':fingerprint(check),'shell_falling_product':fingerprint(numerator),'factorial_boundary':fingerprint(factorial(2*n))}


def factor_shell(n):
    L=n*n;U=L+2*n;ps=primes_to(n);end=first_after(n,ps);assert n==isqrt(U)<=end
    rest=list(range(L+1,U+1));parts=[{} for _ in rest]; checks=0
    for p in ps:
        for m in range((L//p+1)*p,U+1,p):
            off=m-L-1;_,r=address(m,p,30);assert r==0
            while rest[off]%p==0:
                rest[off]//=p;parts[off][p]=parts[off].get(p,0)+1
            checks+=1
    source={}
    for p in ps:
        pe=p
        while pe<=U:
            count=U//pe-L//pe
            if count:source[p]=source.get(p,0)+count
            pe*=p
    assert Counter(source)==sum_counters(parts)
    return parts,rest,ps,end,checks


def sum_counters(items):
    total=Counter()
    for item in items:total.update(item)
    return total


def audit(n,prospective):
    from comparison import comparison_ticks,mp_anchor
    from bisect import bisect_right
    L=n*n;U=L+2*n; ws=windows(n);parts,rest,bank,bank_end,checks=factor_shell(n)
    large=defaultdict(list); prods=[1,1,1,1];late=isqrt(isqrt(isqrt(n**9)))
    for u,q in enumerate(rest,1):
        m=L+u
        assert prod(p**e for p,e in parts[u-1].items())*q==m
        if q==1:continue
        assert q>n and (n+1)**2>U and q*q>U
        if q==m:continue
        d,mrem=address(m,q,30);assert mrem==0 and 2<=d<=n
        assert q in range(L//d+1,U//d+1)
        large[d].append((q,u));
        if q>late:
            kind=(3,0,1,2,1,0)[d%6];prods[kind]*=q
    # Independent square cutoff in each cofactor window, with known source primes.
    for d in range(2,n+1):
        a=L//d+1;b=U//d;marked=bytearray(b-a+1)
        for p in bank[:bisect_right(bank,isqrt(b))]:
            f=max(p*p,ceil_div(a,p)*p)
            if f<=b:marked[f-a::p]=b'\1'*((b-f)//p+1)
        assert [a+i for i in range(len(marked)) if not marked[i]]==[q for q,u in large[d]]
    tax=defaultdict(int);smooth=sum(r==1 for r in rest);target=sum(q==L+u for u,q in enumerate(rest,1));nknown=len(rest)-smooth-target
    for d,items in large.items():
        for q,u in items:
            m=L+u;owner=min(parts[u-1]);species='two' if sum(parts[u-1].values())==1 else 'three_plus'
            side='below' if u<n else 'above' if u>n else 'seam'
            ch='even' if m%2==0 else ('+' if m%4==1 else '-')
            tax[natural_partition(n,d),species,owner,side,ch]+=1
    assert sum(tax.values())==nknown==prospective['cube_covering_bank']['exact_unseen_prime_slots']
    P1,P2,P3,P6=prods;num=P2*P3**2;den=P1*P6**2
    res={'evidence_class':'CERTIFIED_FINITE','n':n,'physical_shell':[L+1,U],'prime_bank_coverage':n,'actual_last_source_prime_including_sentinel':bank_end,
         'three_way_address_counts':[smooth,nknown,target],'chiral_species_owner_count_cells':[[*key,v] for key,v in sorted(tax.items())],
         'pronic_half_address_counts':[n-1,1,n],'physical_coordinate_checks':checks+nknown,'phase_anchor':[L+1,(L+1)%30,2*n//30,2*n%30],
         'shell_binomial_and_legs':sharp_legs(n),'alternating_korial':{'evidence_class':'CERTIFIED_FINITE','late_cutoff':late,'products_1_2_3_6':[fingerprint(x) for x in prods],
             'ratio_at_least_2_to_n':num>=den<<n,'ratio_at_least_4_to_n':num>=den<<(2*n),'floor_binary_score_per_shell':(num//den).bit_length()-1 if num>=den else None},'layers':{}}
    for name,w in ws.items():
        weight=sum(w);exponents=Counter();target_bag=Counter();unseen_bag=Counter();allprime=Counter();species=defaultdict(lambda:[0,0,0]);phase=defaultdict(lambda:[0,0]);total_hi=total_lo=0;total_coarse=[0,0];small_ticks=defaultdict(lambda:[0,0]);qcoarse=[0,0];mid_logs=[0,0,0,0];
        byowner=defaultdict(lambda:[0,0,0]);byband=defaultdict(lambda:[0,0,0]);rawcosts={};prices={}
        def add_mass(dest,wv,p):
            l,h=log_interval(p);dest[0]+=wv;dest[1]+=wv*l;dest[2]+=wv*h
        for u,(small,q) in enumerate(zip(parts,rest),1):
            m=L+u;wv=w[u];pv=coarse_price(m);total_coarse[0]+=wv*pv[0];total_coarse[1]+=wv*pv[1]
            lo,hi=log_interval(m);total_lo+=wv*lo;total_hi+=wv*hi;mid_logs[0]+=wv*comparison_ticks(m)
            for p,e in small.items():exponents[p]+=wv*e;allprime[p]+=wv*e
            if q>1:
                allprime[q]+=wv
                if q==m:target_bag[q]+=wv;mid_logs[3]+=wv*comparison_ticks(q)
                else:
                    unseen_bag[q]+=wv;mid_logs[2]+=wv*comparison_ticks(q);d=m//q
                    pv=coarse_price(q);qcoarse[0]+=wv*pv[0];qcoarse[1]+=wv*pv[1]
                    sp='two' if sum(small.values())==1 else 'three_plus';add_mass(species[sp],wv,q);add_mass(byband[natural_partition(n,d)],wv,q)
                    own=min(small);ch='even' if m%2==0 else ('+' if m%4==1 else '-');side='below' if u<n else 'above' if u>n else 'seam';add_mass(byowner[f'{own}/{ch}/{side}'],wv,q)
                    key=natural_partition(n,d)+'/'+str(d%6); l,h=log_interval(q);phase[key][0]+=wv*l;phase[key][1]+=wv*h
        # Independent weighted valuations from all physical prime-power progressions.
        for p,val in exponents.items():
            pe=p;computed=0
            while pe<=U:
                computed+=sum(w[pe*(L//pe+1)-L::pe]);pe*=p
            assert computed==val
            mid_logs[1]+=val*comparison_ticks(p)
            for k in (2,3,4,5):
                l,h=fine_price(p,k);small_ticks[k][0]+=val*l;small_ticks[k][1]+=val*h
        assert allprime==exponents+unseen_bag+target_bag
        def logbag(bag):return [sum(wv*log_interval(q)[k] for q,wv in bag.items()) for k in (0,1)]
        unknown=logbag(unseen_bag);known=logbag(exponents);targetv=logbag(target_bag)
        assert total_lo<=known[1]+unknown[1]+targetv[1] and total_hi>=known[0]+unknown[0]+targetv[0]
        prices={};ref_scale=1<<51
        for k,(sl,sh) in sorted(small_ticks.items()):
            lower=total_coarse[0]-sh-qcoarse[1];upper=total_coarse[1]-sl-qcoarse[0];actual=mid_logs[3]
            assert (lower<<51)<=32*actual and (upper<<51)>=32*actual
            # A checked inequality for the chosen finite model does not require
            # that the coarse interval always determine a sign.
            prices[str(k)]={'unit_denominator':32,'target_bit_mass_enclosure':[lower,upper], 'positive_by_ticks':lower>0,
                'width_per_unit_weight':rational_string(upper-lower,32*weight),
                'left_gap_to_mpmath_bits_per_weight':rational_string(32*actual-(lower<<51),32*weight*ref_scale),
                'right_gap_to_mpmath_bits_per_weight':rational_string((upper<<51)-32*actual,32*weight*ref_scale)}
        pred=prospective['layers'][name]; density_prediction=pred['eft_forecast']['ln_ticks_times_density_scale'];center2=density_prediction[0]+density_prediction[1]; true2=(unknown[0]+unknown[1])*DENSITY_SCALE
        signed=(center2-true2); residual_l1=0;num_cells=0
        for key,options in prospective['phase_forecast_intervals'].items():
            pair=options[name];cell=phase[key];residual_l1+=abs(sum(pair)-sum(cell)*DENSITY_SCALE);num_cells+=1
        assert abs(signed)<=residual_l1
        # The comparisons here use exact fixed-point center diagnostics for the
        # signed/L1 table. Rigorous truth and forecast intervals are also saved.
        for bound in pred['geode_after_forced_bank'].values(): assert Fraction(bound['upper_ln_ticks'])>=unknown[0]
        deep=prospective['cube_covering_bank']['layers'][name]
        assert deep['exact_aggregate_allocation_upper_ticks']>=unknown[0]
        for bound in deep['geode_after_forced_bank'].values():assert Fraction(bound['upper_ln_ticks'])>=unknown[0]
        for key,vals in prospective['cube_covering_bank']['projected_phase_interval_ticks'].items():
            low,high=vals[name];assert low<=phase[key][1] and phase[key][0]<=high
        for bound in prospective['prospective_target_budget']['layers'][name]['bounds'].values():
            assert Fraction(bound['lower_ln_ticks'])<=targetv[1] and bound['min_prime_count']<=target
        nl,nh=log_interval(n)
        res['layers'][name]={'evidence_class':'CERTIFIED_FINITE','mass_ticks':{'total':[total_lo,total_hi],'known':known,'unseen':unknown,'target':targetv},
            'true_C_over_WlogN':[rational_string(unknown[0],weight*nh),rational_string(unknown[1],weight*nl)],
            'two_scale':prices,'mpmath_binary_sum_mid_ticks_2pow51':mid_logs,'power_exponent_vector_residual':0,
            'd_band_weight_natural_log_ticks':dict(byband),'species_weight_natural_log_ticks':dict(species),'owner_chiral_pronic_weight_natural_log_ticks':dict(byowner),
            'eft_phase_error':{'evidence_class':'EMPIRICAL_BISECTION','phase_cells':num_cells,'twice_denominator_ticks':2*DENSITY_SCALE*SCALE,'signed':signed,'l1':residual_l1}}
    res['independent_log_audit']=mp_anchor()
    return res
