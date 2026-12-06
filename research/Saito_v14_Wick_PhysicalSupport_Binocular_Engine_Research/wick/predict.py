"""Source-only physical progressions. No rank labels or target-prime census."""
from fractions import Fraction as F
from model import HERE,MEASURE,head,windows,source_slice,transform,encode,rational
from shell_source import shell

def metrics(indices,divs,Q,factors,vals,upper,den,core,W,peak):
    sums=[0,0];l1=[0,0];ss=0;safe=0
    for i in indices:
        h=int(divs[i]>Q);v=factors[i]*vals[i]
        sums[h]+=v;l1[h]+=abs(v)
        if h:ss+=v*v
        safe+=abs(factors[i])*upper[i]
    net=core-sum(l1)
    return dict(main=rational(core,den),zones_signed=[rational(v,den) for v in sums],
       zones_L1=[rational(v,den) for v in l1],V_hi=rational(ss,den*den),
       abs_S_hi=rational(abs(sums[1]),den),S_hi_squared_over_V=rational(sums[1]**2,ss) if ss else None,
       signed_value=rational(core+sum(sums),den),net_L1=rational(net,den),
       count_lower=rational(net*W,den*peak),strict_Q_net=rational(core-safe,den),
       strict_Q_count_lower=rational((core-safe)*W,den*peak))

def measure(n,track,cutoff=53):
    divs,P,coeff=head(track,cutoff);dots=source_slice(n,track,divs);slots=n if track=='A' else 2*n
    results=[]
    for window,w in windows(n,track).items():
        W=sum(w);peak=max(w);Q=2*n;L=n*n;U=L+Q
        hit=[sum(w[j::d]) if j<slots else 0 for d,j in zip(divs,dots)]
        raw=[d*a-W for d,a in zip(divs,hit)];cen=transform(raw,'sub_mobius')
        assert raw[0]==cen[0]==0
        # Withhold every physical hit observation above Q. D>U implies exact zero mass.
        known=[v if d<=Q else -W if d>U else 0 for d,v in zip(divs,raw)]
        radius=[0 if d<=Q or d>U else max(W,abs(d*peak-W)) for d in divs]
        kcen=transform(known,'sub_mobius');rcen=transform(radius,'sub_zeta')
        raw_upper=[abs(v)+r for v,r in zip(known,radius)]
        cen_upper=[abs(v)+r for v,r in zip(kcen,rcen)]
        kap=rational(slots*sum(x*x for x in w),W*W);assert F(kap)>=1 and (window!='box' or kap=='1')
        faces={}
        for fn,(c,rf,cf,idx) in coeff.items():
            den=W*P*c[0];core=W*cf[0]
            R=metrics(idx,divs,Q,rf,raw,raw_upper,den,core,W,peak)
            C=metrics(idx,divs,Q,cf,cen,cen_upper,den,core,W,peak)
            assert R['signed_value']==C['signed_value']
            for row in (R,C):assert F(row['strict_Q_net'])<=F(row['net_L1'])<=F(row['signed_value'])
            # One-hit uniform cyclic translation expectation: exact centering gives
            # E[e_D²] = c_D² ( J*s2/(slots*W²) - 2J/(slots*D) + 1/D² ).
            # J is the number of possible occupied slots before translating this window.
            # Use a shared  W² * slots * (P*c[0])² denominator throughout the sum.
            translated=0;s2=sum(j*j for j in w)
            for i in idx:
                d=divs[i]
                if d<=Q:continue
                J=int(dots[i]<slots)
                a=rf[i]**2
                translated+=a*(J*d*d*s2-2*J*d*W*W+slots*W*W)
            # Box concentration calculation in common rational units; deterministic
            # test below compares actual V with kappa*the same-scale box.
            E=F(translated,W*W*slots*(P*c[0])**2)
            assert E>=0
            faces[fn]={'raw':R,'wick':C,'raw_cyclic_mean_V_hi':str(E)}
        results.append(dict(n=n,track=track,window=window,slots=slots,mass=W,peak=peak,kappa=kap,faces=faces))
    base=results[0]
    for row in results:
        for fn,v in row['faces'].items():
            box=base['faces'][fn]['raw'];q=F(row['kappa'])*F(box['V_hi'])
            v['raw_deterministic_V_minus_kappa_box']=str(F(v['raw']['V_hi'])-q)
            v['raw_mean_V_minus_kappa_box']=str(F(v['raw_cyclic_mean_V_hi'])-q)
            assert F(v['raw_cyclic_mean_V_hi'])>=F(box['V_hi'])
            if row==base:assert F(v['raw_cyclic_mean_V_hi'])==F(box['V_hi'])
    return results

def run():
    rows=[];pr=[]
    for k in range(7,16):
        n=1<<k
        for track in ('A','B'):rows.extend(measure(n,track))
        s=shell(n);pr.append({i:s[i] for i in ('n','C','P','target_label_queries','count_interval_exact_product','binocular_count_lower','residual_product_sha256')})
    recon=[]
    for n in (256,1024):
        sample={v['window']:v['faces']['G3'] for v in measure(n,'A',31)}
        wanted=('box','W1','tri_centered','cyc_unshifted')
        ratio=F(sample['cyc_unshifted']['raw']['zones_L1'][0])/F(sample['tri_centered']['raw']['zones_L1'][0])
        recon.append({'n':n,'head_max':31,'track':'A','face':'G3','cyc_over_tri_raw_L1_lo':str(ratio),
                      'values':{k:sample[k] for k in wanted}})
    return dict(evidence_class='CERTIFIED_FINITE',target_label_queries=0,rows=rows,source_only_dyadic=pr,native_recon=recon)
if __name__=='__main__':(HERE/'prospective.json').write_bytes(encode(run()))
