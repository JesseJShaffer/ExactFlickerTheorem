"""Compulsory crossings, exact two-way covariance, and phase certificates."""
from collections import Counter
from ctypes import c_int, c_int64
from fractions import Fraction
from hashlib import sha256
from math import factorial, isqrt

import numpy as np

from b3_common import (FAMILIES, SOURCE, array_type, audit_sieve, band_geometry, bip, convolution,
                       cube_root, donors, ls, native, omc, packed, prefix, rail, run, unpack)

KS=(0,2,3,4,5,6)
RAW=('F','U','P2','P3','P2_clip_dense','W','sum_size_products','sum_size_products_rough_dense','sum_size_products_clip_dense')


def model():
    lib=native('b3_t1_kernel')
    lib.crossing.argtypes=[c_int64]*6+[array_type(np.uint32),c_int64,array_type(np.uint32),c_int64,
                                        array_type(np.int64),array_type(np.uint32),array_type(np.int64),array_type(np.uint8)]
    lib.crossing.restype=c_int
    return lib


def frame(n,d,kind):
    H=factorial(n)
    c=cube_root(H-1)
    lo,top=band_geometry(c)
    V=min(factorial(n-1)//4,H-lo)//12*12
    if kind=='v2':
        d=factorial(n-1)
        a0=(d+1)|1
        a1=((H+2)//2-1)|1
        if a1>(H+2)//2: a1-=2
    else:
        if V<=3*d:
            return None
        a0,a1=2*d+1,V-d-1
    return {'factorial':n,'H':H,'delta':d,'kind':kind,'lower_clip':[a0,a1],
            'upper_clip':[H+2-a1,H+d-a0],'W_ext':V,'H1_band':[lo,top],'H1_c':c}


def ledger(H,d,a0,a1,bank,lo,actual):
    shift=(H+2-a0-lo)//2
    size=(a1-a0)//2+1
    left=np.zeros(size,dtype=np.uint32)
    left[(bank-a0)//2]=1
    n=d//2
    chiral_left=left.copy()
    chiral_left[(1 if a0%4==1 else 0)::2]=0
    W=convolution(left,actual)[shift:shift+n].astype(np.int64)
    plus=convolution(chiral_left,actual)[shift:shift+n].astype(np.int64)
    p=prefix(actual)
    i=shift-size+1+np.arange(n)
    up=p[i+size]-p[i]
    return np.column_stack((H+2+2*np.arange(n),np.full(n,size),np.full(n,len(bank)),
                           up,len(bank)-W,size-len(bank)-up+W,W,2*plus-W))


def hexdigest(x):
    return sha256(x.tobytes()).hexdigest()


def R_cap(limit,primes):
    n=1
    for j,p in enumerate(primes):
        if n*int(p)>limit:
            return max(1,j)
        n*=int(p)
    return max(1,len(primes))


def exact_sum(num,den):
    grouped=Counter()
    for x,d in zip(num,den):
        if d:
            grouped[int(d)]+=int(x)
    return sum((Fraction(v,d) for d,v in sorted(grouped.items())),Fraction())


def group(raw,R,W,phase):
    f,u,p2,p3,p2_clip,_w,ind,ind_d,ind_c=raw.T
    linear=f-u
    scaled=R*linear+2*p2
    rcap=-((-scaled)//R)
    depth3=linear+p2-p3
    denominator=R*f
    total=2*(p2*f-ind)
    dense=2*(p2*f-ind_d)
    sparse=2*(ind_d-ind)
    window_dense=2*(p2_clip*f-ind_c)
    window_sparse=2*((p2-p2_clip)*f-ind+ind_c)
    main=linear*denominator+2*ind
    assert np.array_equal(total,dense+sparse) and np.array_equal(total,window_dense+window_sparse)
    assert np.array_equal(main+total,scaled*f)
    assert (np.maximum.reduce([linear,rcap,depth3])<=W).all()
    assert (_w==W).all()
    fine={'lin':linear,'Rcap_P2':rcap,'bonf_D3':depth3}
    n=len(f)
    report={'lags':n,'min_W':int(W.min()),'mean_scaled_Rcap':str(Fraction(sum(map(int,scaled)),R*n)),
            'mean_ceiled_Rcap':str(Fraction(sum(map(int,rcap)),n)),
            'min_F':int(f.min()),'max_F':int(f.max()),'R':R,
            'minima':{k:int(v.min()) for k,v in fine.items()},
            'positive_lags':{k:int(np.count_nonzero(v>0)) for k,v in fine.items()},
            'P2_dense_rough_total':sum(map(int,p2)),'P2_sparse_rough_total':0,
            'P2_dense_clip_total':sum(map(int,p2_clip)),'P2_sparse_clip_total':sum(map(int,p2-p2_clip)),
            'dense_rough_negative_lags':int(np.count_nonzero(dense<0)),
            'dense_rough_positive_lags':int(np.count_nonzero(dense>0)),
            'sparse_rough_negative_lags':int(np.count_nonzero(sparse<0))}
    if phase:
        report['mean_compulsory_main']=str(exact_sum(main,denominator)/n)
        den_fraction=denominator*f
        for label,val in (('total',total),('dense_rough',dense),('sparse_rough',sparse),
                          ('dense_clip',window_dense),('sparse_clip',window_sparse)):
            report['mean_cov_'+label]=str(exact_sum(val,denominator)/n)
            value=exact_sum(val,den_fraction)/n
            report['mean_cov_frac_'+label]=str(value)
            report['mean_cov_frac_'+label+'_display']=float(value)
    return report


def box_phase(raw,R,values,modulus):
    cells=[]
    for r in range(min(modulus,len(values))):
        x=values[r::modulus]
        n=len(x)
        S=sum(x); V=n*sum(t*t for t in x)-S*S
        floor=ls(x)
        assert floor<=min(x)
        out={'phase':r,'N':n,'S_lo':S,'V_hi':V,'H1_floor':floor,'exact_min':min(x)}
        if raw is not None:
            f,u,p2,_,_,w,ind,ind_d,ind_c=raw[r::modulus].T
            rhs=R*(f-u)+2*p2
            rfloor=-((-ls(list(map(int,rhs))))//R)
            assert rfloor<=min(x)
            out.update({'Rcap_Gram_floor':rfloor,'mean_Rcap':str(Fraction(sum(map(int,rhs)),n*R)),
                        'mean_ceiled_Rcap':str(Fraction(sum(map(int,-((-rhs)//R))),n)),
                        'mean_cov':str(exact_sum(2*(p2*f-ind),R*f)/n),
                        'mean_cov_dense':str(exact_sum(2*(p2*f-ind_d),R*f)/n),
                        'mean_cov_sparse':str(exact_sum(2*(ind_d-ind),R*f)/n)})
        cells.append(out)
    return {'modulus':modulus,'H1_floor':min(x['H1_floor'] for x in cells),
            'minimum':min(x['exact_min'] for x in cells),
            'Rcap_Gram_floor':min(x['Rcap_Gram_floor'] for x in cells) if raw is not None else None,
            'cells':cells}


def spot_checks(meta,T,raw,bank,owners,greatest,multiplicity,primes):
    H,a0,lo=meta['H'],meta['lower_clip'][0],meta['upper_clip'][0]
    samples=[]
    for f in FAMILIES:
        idx=np.flatnonzero(T[:,0]%12==f)
        binding=int(idx[np.argmin(T[idx,6])])
        for j in sorted({int(idx[0]),binding,int(idx[-1])}):
            E=int(T[j,0])
            pos=(E-bank-lo)//2
            lpf=owners[pos]
            gpf=greatest[pos]
            c=Counter(map(int,lpf[lpf>0]))
            D=Counter(map(int,gpf[gpf>0]))
            assert sum(c.values())==sum(D.values())==T[j,4]
            line={'E':E,'LPF_owner_count':len(c),'GPF_owner_count':len(D),
                  'LPF_load_sha256':hexdigest(np.asarray(sorted(c.items()),dtype='<i8')),
                  'GPF_load_sha256':hexdigest(np.asarray(sorted(D.items()),dtype='<i8'))}
            if raw is not None:
                # Replay explicit single-ray sets on a fixed lower donor bank.
                tail=primes[primes>7]
                m=multiplicity[pos].astype(np.int64)
                base=lpf>7
                base|=lpf==0
                for k,k0 in enumerate(KS):
                    keep=base & ((lpf==0)|(lpf>=tail[k0]))
                    if k0==0:
                        keep=base
                    assert int(keep.sum())==raw[j,k,0]
                extra=[]
                if j==int(idx[0]):
                    for k,k0 in enumerate(KS):
                        observed=int((raw[j,k,0]-raw[j,k,1])-(raw[j,0,0]-raw[j,0,1]))
                        removed=base&(lpf>0)&(lpf<tail[k0])
                        assert observed==int((m[removed]-1).sum())
                        extra.append(observed)
                line['anchor_ordered_credit']=extra
            samples.append(line)
    return samples


def case(meta,lib):
    H,d=meta['H'],meta['delta']
    n=d//2
    a0,a1=meta['lower_clip']
    lo,hi=meta['upper_clip']
    bank=donors(a0,a1)
    p=np.asarray(SOURCE(isqrt(hi)),dtype=np.uint32)
    shear=meta['kind']!='H1-large'
    raw=np.zeros((n if shear else 0,len(KS),len(RAW)),dtype=np.int64)
    lpf=np.zeros((hi-lo)//2+1,dtype=np.uint32)
    gpf=np.zeros(len(lpf),dtype=np.int64)
    multiplicity=np.zeros(len(lpf),dtype=np.uint8)
    offsets=((bank-a0)//2).astype(np.uint32) if shear else np.empty(0,dtype=np.uint32)
    code=lib.crossing(lo,hi,a0,a1,H+2,n if shear else 0,p,len(p),offsets,len(offsets),raw,lpf,gpf,multiplicity)
    if code:
        raise RuntimeError(f'Guarded factor kernel returned {code} for {meta}')
    actual=(lpf==0).astype(np.uint8)
    if meta['kind']!='v2':
        lo_actual,val,*_=bip(lo,hi,isqrt(isqrt(meta['H1_band'][1])),meta['H1_c'])
        assert lo_actual==lo and np.array_equal(val,actual)
    p_tail=p[p>7]
    caps=[R_cap(hi,p_tail[k:]) for k in KS] if shear else []
    T=ledger(H,d,a0,a1,bank,lo,actual)
    g=[]; rows=[]
    if shear:
        assert np.array_equal(raw[:,:,5],np.broadcast_to(T[:,6,None],raw[:,:,5].shape))
        assert raw[:,:,0].min()>0
    owner_record={'source_map':packed(np.column_stack((lpf,gpf,multiplicity))),
                  'source_columns':['LPF','GPF','proper_raw_m_after_210'],
                  'source_rows':spot_checks(meta,T,raw if shear else None,bank,lpf,gpf,multiplicity,p)}
    del lpf,gpf,multiplicity
    phases=[]
    if meta['kind']=='v2':
        for f in range(0,210,2):
            ix=np.flatnonzero(T[:,0]%210==f)
            phases.append({'phase_mod210':f,'lags':len(ix),'K':[{'K':K,**group(raw[ix,k,:],caps[k],T[ix,6],True)}
                           for k,K in enumerate(KS)]})
            for j,K in enumerate(KS):
                v=phases[-1]['K'][j]
                rows.append({'experiment':'B3-T1-mod210','factorial':meta['factorial'],'delta':d,'kind':meta['kind'],
                             'phase_mod210':f,'lag_count':len(ix),'K':K,'min_W':v['min_W'],**v['minima'],
                             **{key:v[key] for key in ('mean_compulsory_main','mean_cov_total','mean_cov_dense_rough',
                                                      'mean_cov_sparse_rough')}})
    for f in FAMILIES:
        ix=np.flatnonzero(T[:,0]%12==f)
        W=list(map(int,T[ix,6]))
        group_T=[]
        if shear:
            for k,K in enumerate(KS):
                q=group(raw[ix,k,:],caps[k],T[ix,6],True)
                group_T.append({'K':K,**q})
                rows.append({'experiment':'B3-T1-crossing','factorial':meta['factorial'],'delta':d,'kind':meta['kind'],
                             **rail(f),'K':K,'min_W':q['min_W'],'lag_count':q['lags'],**q['minima'],
                             **{key:q[key] for key in q if key.startswith('mean_cov_frac') and key.endswith('_display')}})
        boxes=[]
        if meta['kind']!='v2':
            for mod in (1,5,35,385):
                block=box_phase(None,0,W,mod)
                if shear and d==40320 and mod in (35,385):
                    block['K']=[{'K':K,**box_phase(raw[ix,k,:],caps[k],W,mod)} for k,K in enumerate(KS)]
                    rows.extend({'experiment':'B3-T1-Rcap-Gram','factorial':meta['factorial'],'delta':d,'kind':meta['kind'],
                                 **rail(f),'modulus':mod,'K':v['K'],'certified_floor':v['Rcap_Gram_floor']}
                                for v in block['K'])
                boxes.append(block)
                rows.append({'experiment':'B3-T1-box','factorial':meta['factorial'],'delta':d,'kind':meta['kind'],
                             **rail(f),'modulus':mod,'certified_floor':block['H1_floor'],'min_W':block['minimum']})
        g.append({**rail(f),'K':group_T,'boxes':boxes})
    result={**meta,'bank':len(bank),'mod210_phases':phases,'rails':g,
            'tail_p_next':[int(p_tail[k]) for k in KS] if shear else [],
            'R_caps':caps,'owner_witnesses':owner_record,'OMC':packed(T),
            'crossings':packed(raw) if shear else None}
    return result,rows


def build(config):
    lib=model()
    cases=[]
    result=[]; rows=[]
    for n in config['factorials']:
        for d in config['widths']:
            meta=frame(n,d,'A7')
            if meta is not None: cases.append(meta)
    if config['v2']:
        cases.append(frame(10,0,'v2'))
    if config['extended']:
        cases.extend(frame(n,120960,'H1-large') for n in (12,13))
    for meta in cases:
        r,s=case(meta,lib)
        result.append(r); rows.extend(s)
        print(f"T1 {meta['kind']} {meta['factorial']}! Δ={meta['delta']}: {r['bank']} donors",flush=True)
    return {'OMC_columns':['E','W_win','P_low','P_up','A_miss','CC','W','chi4'],
            'crossing_columns':list(RAW),'K':list(KS),'cases':result},rows,None


def audit_factor_field(lo,hi,width,p):
    sites=np.arange(lo,hi+1,2,dtype=np.int64)
    rem=sites.copy()
    lpf=np.zeros(len(sites),dtype=np.uint32)
    gpf=np.zeros(len(sites),dtype=np.int64)
    m=np.zeros(len(sites),dtype=np.uint8)
    narrow=np.zeros(len(sites),dtype=np.uint8)
    prior=np.zeros((7,len(sites)),dtype=np.uint32)
    for q in map(int,p):
        if q==2:
            continue
        first=max(q*q,lo+(-lo%q))
        if first%2==0:
            first+=q
        start=(first-lo)//2
        if start>=len(sites):
            continue
        address=slice(start,None,q)
        a=lpf[address]
        a[a==0]=q
        gpf[address]=q
        residue=rem[address]
        hit=residue%q==0
        while hit.any():
            residue[hit]//=q
            hit=residue%q==0
        if q>7:
            keep=np.flatnonzero(a>7)
            ix=start+q*keep
            counts=m[ix]
            for slot in range(int(counts.max(initial=0))):
                earlier=prior[slot,ix]
                narrow[ix]+=((earlier!=0)&(earlier<=width//q))
            prior[counts,ix]=q
            m[ix]+=1
    gpf=np.where(lpf>0,np.maximum(gpf,rem),0)
    return lpf,gpf,m,narrow


def audit_direct_crossings(r,raw,bank,owners,m,clip_pairs,p):
    a0,a1=r['lower_clip']
    lo,hi=r['upper_clip']
    tail=p[p>7]
    width=a1-a0+1
    E=r['H']+2
    pos=(E-bank-lo)//2
    errors=0
    for k,K in enumerate(KS):
        ps=tail[K:]
        addresses=pos[(owners[pos]==0)|(owners[pos]>=ps[0])]
        indicator=np.zeros(len(owners),dtype=bool)
        indicator[addresses]=True
        values=m[addresses].astype(np.int64)
        cardinalities=[]
        for q in map(int,ps):
            start=max(q*q,lo+(-lo%q))
            start+=q*int(start%2==0)
            cardinalities.append(int(indicator[(start-lo)//2::q].sum()))
        sizes=np.array(cardinalities,dtype=np.int64)
        pref=np.r_[0,np.cumsum(sizes)]
        i=np.arange(len(ps))
        def dense(cut):
            end=np.maximum(np.searchsorted(ps,cut//ps,side='right'),i+1)
            return int(np.sum(sizes*(pref[end]-pref[i+1]),dtype=np.int64))
        expected=[len(values),int(values.sum()),int((values*(values-1)//2).sum()),
                  int((values*(values-1)*(values-2)//6).sum()),int(clip_pairs[addresses].sum()),
                  int(np.count_nonzero(values==0)),int((pref[-1]**2-np.dot(sizes,sizes))//2),
                  dense((E-a0)//int(ps[0])),dense(width)]
        errors+=int(expected!=raw[0,k,:].tolist())
    return errors


def audit(config,result,state):
    targets=0; bounds=0; errors=0; cell_count=0; owner_count=0; owner_sites=0; exact_source_direct=0
    for r in result['cases']:
        H,d=r['H'],r['delta']
        a0,a1=r['lower_clip']
        lo,hi=r['upper_clip']
        bank_mask=audit_sieve(a0,a1)[::2]
        bank=np.flatnonzero(bank_mask)*2+a0
        # Upper audit mask is independently segmented and built only here.
        truth=np.concatenate([audit_sieve(l,min(l+3_999_999,hi))[::2]
                              for l in range(lo,hi+1,4_000_000)])
        T=unpack(r['OMC'])
        oracle=ledger(H,d,a0,a1,bank,lo,truth)
        errors+=int(np.count_nonzero(np.any(T!=oracle,axis=1)))
        targets+=len(T)
        raw=unpack(r['crossings']) if r['crossings'] else None
        roots=np.flatnonzero(audit_sieve(0,isqrt(hi))).astype(np.int64)
        owners,greatest,count_m,clip_pairs=audit_factor_field(lo,hi,a1-a0+1,roots)
        source=unpack(r['owner_witnesses']['source_map'])
        errors+=int(np.count_nonzero((source[:,0]!=owners)|(source[:,1]!=greatest)|(source[:,2]!=count_m)))
        errors+=int(np.count_nonzero((owners==0)!=truth))
        owner_sites+=len(owners)
        if raw is not None:
            errors+=audit_direct_crossings(r,raw,bank,owners,count_m,clip_pairs,roots)
            exact_source_direct+=len(KS)
            for j,R in enumerate(r['R_caps']):
                f,u,p2,p3,*_=raw[:,j,:].T
                radj=R*(f-u)+2*p2
                errors+=int(np.count_nonzero((radj>R*oracle[:,6])|(f-u+p2-p3>oracle[:,6])))
                bounds+=len(T)
        physical=np.arange(a0,a1+1,2)
        for row in r['owner_witnesses']['source_rows']:
            E=row['E']
            right=truth[(E-physical-lo)//2]
            got=omc(E,bank_mask,right,a0)
            j=(E-H-2)//2
            errors+=int(got!=list(map(int,T[j])))
            owner_count+=1
        for family in r['rails']:
            f=int(family['family'][1:])
            W=list(map(int,oracle[oracle[:,0]%12==f,6]))
            for box in family['boxes']:
                for check in box['cells']:
                    v=W[check['phase']::box['modulus']]
                    total=sum(v)
                    variance=len(v)*sum(t*t for t in v)-total*total
                    errors+=int(check['S_lo']!=total or check['V_hi']!=variance or check['H1_floor']>min(v))
                    cell_count+=1
                for k in box.get('K',[]):
                    errors+=int(k['Rcap_Gram_floor']>min(W))
    return {'audited_targets':targets,'audited_crossing_bounds':bounds,'audited_phase_boxes':cell_count,
            'direct_omc_samples':owner_count,'audited_lpf_gpf_sites':owner_sites,
            'direct_source_covariance_checks':exact_source_direct,'soundness_violations':errors}


if __name__=='__main__':
    run('b3_t1',build,audit,{'factorials':[10,11,12,13],'widths':[5040,40320],'v2':True,'extended':True},
        {'factorials':[10],'widths':[120],'v2':False,'extended':False})
