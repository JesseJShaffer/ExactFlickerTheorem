"""Dense-only BS-3 scaling, growing cutoffs and Jesse's exact phase ratchet."""
from fractions import Fraction
from hashlib import sha256
from math import factorial, isqrt
import time

import numpy as np

from b4_common import (FAMILIES, SOURCE, array, audit_sieve, band_geometry, bip, ci,
                       convolution, cube_root, donors, i64, native, packed, prefix, rail, run, unpack)
from b4_goldbach import (base_targets, conventional, dense_data, field, growing, ledger,
                         native_bits, stats)

RAW=['F','U','P2','P3','W','chi4','max_m','all_pair_products','dense_pair_products']
OMC=['E','W_win','P_low','P_up','A_miss','CC','W','chi4',
     'W_a1','W_a3','W_a5','W_a7','W_a9','W_a11']
ANCHORS=[10**6,factorial(10),10**7,factorial(11),10**8]


def kernel():
    lib=native('b4_t1_kernel')
    U=array(np.uint32); I=array(np.int64); B=array(np.uint8)
    lib.clip_owners.argtypes=[i64,i64,U,i64,U,I,B]
    lib.clip_owners.restype=None
    lib.shear.argtypes=[i64,i64,i64,I,i64,U,i64,U,i64,I,i64,I,U,I,B]
    lib.shear.restype=ci
    return lib


def clip_arrays(lo,hi):
    size=(hi-lo)//2+1
    return np.zeros(size,dtype=np.uint32),np.zeros(size,dtype=np.int64),np.zeros(size,dtype=np.uint8)


def roots_native(hi):
    return np.asarray(SOURCE(isqrt(hi)),dtype=np.uint32)


def conventional_clip(lo,hi):
    lib=native('b4_t2_kernel')
    lib.ordinary_base.argtypes=[i64,array(np.uint32)]
    lib.ordinary_base.restype=i64
    lib.classical_segment.argtypes=[i64,i64,array(np.uint32),i64,array(np.uint8)]
    lib.classical_segment.restype=None
    lim=isqrt(hi)
    buf=np.empty(lim//2+2,dtype=np.uint32)
    count=lib.ordinary_base(lim,buf)
    p=buf[:count].copy()
    size=(hi-lo)//2+1
    mask=np.empty(size,dtype=np.uint8)
    for j in range(0,size,4_000_000):
        end=min(size,j+4_000_000)
        lib.classical_segment(lo+2*j,lo+2*(end-1),p,len(p),mask[j:end])
    return p,mask


def a7(n,d,limit):
    H=factorial(n)
    c=cube_root(H-1)
    bottom,top=band_geometry(c)
    V=min(factorial(n-1)//4,H-bottom)//12*12
    if V<=3*d:
        return {'factorial':n,'H':H,'delta':d,'W_ext':V,'tested':False,'required_strict_width':3*d+1}
    L,U=2*d+1,V-d-1
    E=np.arange(H+2,H+d+1,2,dtype=np.int64)
    if limit and d//12>limit:
        selected=[]
        for f in FAMILIES:
            values=E[E%12==f]
            p=np.arange(limit)*(len(values)-1)//(limit-1)
            selected.extend(values[p].tolist())
        E=np.asarray(sorted(selected),dtype=np.int64)
    return {'factorial':n,'H':H,'delta':d,'W_ext':V,'tested':True,'target_count':len(E),
            'complete_target_count':d//2,'lower':[L,U],'upper':[int(E[0])-U,int(E[-1])-L],
            'band':[bottom,top],'split':c,'targets':E}


def r_cap(p,hi):
    v=1
    i=0
    for q in p:
        if v*int(q)>hi: break
        i+=1
        v*=int(q)
    return max(1,i)


def owner_hash(arrays):
    h=sha256()
    for x in arrays:
        h.update(memoryview(x))
    return h.hexdigest()


def omc_from_crossing(meta,bank,actual,raw):
    targets=meta['targets']
    lo=meta['upper'][0]
    L,U=meta['lower']
    count=(U-L)//2+1
    ends=(targets-L-lo)//2+1
    P=prefix(actual)
    upper=P[ends]-P[ends-count]
    W=raw[:,0,4]
    chi=raw[:,0,5]
    return np.column_stack((targets,np.full(len(targets),count),np.full(len(targets),len(bank)),
                            upper,len(bank)-W,count-len(bank)-upper+W,W,chi))


def exact_extreme(nums,den,which):
    # A display projection picks a starting incumbent. Integer cross-products
    # decide the actual extremum and retain the first exact tie.
    fs=np.divide(nums,den,dtype=float)
    j=int(fs.argmin() if which=='min' else fs.argmax())
    a,b=int(nums[j]),int(den[j])
    for i,(x,y) in enumerate(zip(nums,den)):
        a1,b1=int(x),int(y)
        cross=a1*b-a*b1
        if (cross<0 if which=='min' else cross>0) or (cross==0 and i<j):
            j,a,b=i,a1,b1
    return j,str(Fraction(a,b))


def strict(meta,cust,config):
    n,d=meta['factorial'],meta['delta']
    L,U=meta['lower']; lo,hi=meta['upper']
    targets=meta['targets']
    bank=donors(L,U)
    shifts=((bank-L)//2).astype(np.uint32)
    p=roots_native(hi)
    ks=np.array(list(range(config['lastK']+1)) if n>=14 else [0,2,3,4,5,6],dtype=np.int64)
    raw=np.zeros((len(targets),len(ks),len(RAW)),dtype=np.int64)
    low,high,m=clip_arrays(lo,hi)
    err=kernel().shear(lo,hi,L,targets,len(targets),p,len(p),shifts,len(bank),ks,len(ks),raw,low,high,m)
    if err: raise ArithmeticError(f'Guarded kernel {err} at {n}! Δ={d}')
    side=cust.store(f'strict_{n}_{d}',lo,[('LPF',low),('GPF',high),('raw_m_after_210',m)])
    signature=owner_hash((low,high,m))
    actual=low==0
    z=isqrt(isqrt(meta['band'][1]))
    b,hand,*_=bip(lo,hi,z,meta['split'])
    assert b==lo and np.array_equal(actual,hand)
    T=omc_from_crossing(meta,bank,actual,raw)
    caps=[r_cap(p[4+k:],hi) for k in ks]
    report=[]
    for f in FAMILIES:
        selected=targets%12==f
        ts=targets[selected]
        witness=T[selected,6]
        assert len(ts)>0
        for j,K in enumerate(ks):
            F,U,P2,P3,W,chi,max_m,A,B=raw[selected,j,:].T
            R=caps[j]
            floor=R*(F-U)+2*P2
            main=R*F*(F-U)+2*B
            dense=2*(F*P2-B)
            sparse=2*(B-A)
            den=R*F*F
            rc=-((-floor)//R)
            d3=F-U+P2-P3
            assert np.array_equal(witness,W) and np.all(max_m<=R) and np.all(sparse<=0)
            assert np.array_equal(main+dense,F*floor) and np.all(rc<=W) and np.all(d3<=W)
            ii,di=exact_extreme(dense,den,'min')
            j1,mi=exact_extreme(main,den,'min')
            j2,ma=exact_extreme(main,den,'max')
            j3,db=exact_extreme(floor*F,den,'min')
            report.append({'experiment':'B4-T1-strict','factorial':n,'delta':d,**rail(f),'K':int(K),
                'tested_lags':len(W),'R':R,'p_star':int(p[4+K]),'negative_dense':int((dense<0).sum()),
                'min_cov_normalized':di,'min_cov_target':int(ts[ii]),'min_dense_main_normalized':mi,
                'min_dense_main_target':int(ts[j1]),'max_dense_main_normalized':ma,
                'max_dense_main_target':int(ts[j2]),'min_BS2_normalized':db,
                'min_BS2_normalized_target':int(ts[j3]),'min_BS2':int(rc.min()),
                'min_depth3':int(d3.min()),'min_W':int(W.min())})
    first=min((int(k) for k in ks if all(r['min_BS2']>0 for r in report if r['K']==k)),default=None)
    json_meta={k:v for k,v in meta.items() if k!='targets'}
    return {**json_meta,'owner_map':side,'owner_signature':signature,'R_caps':caps,'K':ks.tolist(),
            'first_tested_K_all_rails':first,'rail_metrics':report,'OMC':packed(T),
            'crossings':packed(raw)},report


def ratchet_offset(n):
    return 0 if n==0 else 2*n+(0,2,-2)[(n-1)%3]


def convolution_ledger(E0,d,L,U,bank,lo,actual,species=True):
    count=(U-L)//2+1
    carrier=np.arange(L,U+1,2)
    b=np.isin(carrier,bank)
    ix=(E0-L-lo)//2+np.arange(d//2+1,dtype=np.int64)
    W=convolution(b,actual)[ix].astype(np.int64)
    plus=convolution(b&(carrier%4==1),actual)[ix]
    pre=prefix(actual)
    upper=pre[ix+1]-pre[ix-count+1]
    columns=[E0+2*np.arange(len(W)),np.full(len(W),count),np.full(len(W),len(bank)),
             upper,len(bank)-W,count-len(bank)-upper+W,W,2*plus.astype(np.int64)-W]
    for f in range(1,12,2) if species else ():
        columns.append(convolution(b&(carrier%12==f),actual)[ix])
    return np.column_stack(columns)


def persist(bank,lo,owners,path):
    totals=np.zeros(len(path)-1,dtype=np.int64)
    for i in range(0,len(totals),512):
        j=min(i+512,len(totals))
        A=owners[(path[i:j,None]-bank[None,:]-lo)//2]
        B=owners[(path[i+1:j+1,None]-bank[None,:]-lo)//2]
        totals[i:j]=((A>=5)&(A==B)).sum(axis=1)
    return totals


def carried(anchors,bank,lo,prime,step,residue,upper_delta):
    b=bank[(bank%6==residue)&np.isin(bank+step,bank)]
    out=np.empty(len(anchors),dtype=np.int64)
    for i in range(0,len(anchors),512):
        j=min(i+512,len(anchors))
        slots=(anchors[i:j,None]+upper_delta-b[None,:]-lo)//2
        out[i:j]=prime[slots].sum(axis=1)
    return out


def ratchet(E0,d,cust,footer):
    L,U=5,9999
    lo,hi=E0-U,E0+d-L
    ps=roots_native(hi)
    bank=donors(L,U)
    low,high,m=clip_arrays(lo,hi)
    kernel().clip_owners(lo,hi,ps,len(ps),low,high,m)
    precise=low==0
    T=convolution_ledger(E0,d,L,U,bank,lo,precise)
    pth=np.array([E0+ratchet_offset(i) for i in range(d//2+1)],dtype=np.int64)
    assert np.array_equal(np.sort(pth),T[:,0]) and set(np.diff(pth))=={-2,2,4}
    loss=persist(bank,lo,low,pth)
    assert loss.max()==0
    anchors=np.arange(E0,E0+d+1,6,dtype=np.int64)
    groups={}
    for name,valid,step,rail6,delta in (
            ('backward_twin',anchors[1:],-2,1,0),
            ('forward_twin',anchors[:-1],2,5,0),
            ('forward_cousin',anchors[:-1],4,1,2)):
        carry=carried(valid,bank,lo,precise,step,rail6,delta)
        dest=valid+(6 if delta else step)
        assert np.all(carry<=T[(dest-E0)//2,6])
        groups[name]=np.column_stack((valid+delta,dest,carry))
    rows=[]
    rail_stats=[]
    inner=anchors[1:-1]
    for f in FAMILIES:
        rs=T[T[:,0]%12==f]
        active=[a for a in (1,5,7,11) if (f-a)%12 in (1,5,7,11)]
        idx=[8+(a-1)//2 for a in active]
        assert np.array_equal(rs[:,6],rs[:,idx].sum(axis=1))
        phases=[]
        head={'factorial':footer,'target':E0,'delta':d,**rail(f)}
        for mod in (1,35,385):
            series=rs[:,6]
            cells=[{'phase':j,**stats(series[j::mod])} for j in range(min(mod,len(series)))]
            item={'modulus':mod,'step':12*mod,'children':len(cells),
                  'sub_Poisson_children':sum(x['sub_Poisson'] for x in cells),
                  'min_M4':min(x['M4'] for x in cells),'min_LS2':min(x['LS2'] for x in cells),
                  'phase0_var_over_mean':cells[0]['var_over_mean'],'cells':cells}
            phases.append(item)
            rows.append({'experiment':'B4-T1-ratchet-phase',**head,**{k:v for k,v in item.items() if k!='cells'}})
        complete_trio=(inner[:,None]+np.array([-2,0,2]))
        points=complete_trio[complete_trio%12==f]
        trio=stats(T[(points-E0)//2,6])
        rows.append({'experiment':'B4-T1-ratchet-trio-member',**head,**trio})
        deliveries=[]
        for mode,x in groups.items():
            y=x[x[:,1]%12==f]
            if len(y):
                v={'transfer':mode,'lag_count':len(y),'minimum':int(y[:,2].min()),
                   'mean':str(Fraction(int(y[:,2].sum()),len(y)))}
                rows.append({'experiment':'B4-T1-ratchet-transfer',**head,**v})
                deliveries.append(v)
        rail_stats.append({'family':head['family'],'coupling':head['coupling'],'active_lower_mod12':active,
                           'line_minima':[int(rs[:,i].min()) for i in idx],
                           'trio_role_moments':trio,'phases':phases,'receive':deliveries,
                           'outgoing_transition_count':int((pth[:-1]%12==f).sum()),
                           'shared_external_LPF':int(loss[pth[:-1]%12==f].sum())})
    trio_sums=[]
    for f in (0,6):
        mat=(inner[inner%12==f,None]+np.array([-2,0,2]))
        tri=stats(T[(mat-E0)//2,6].sum(axis=1))
        trio_sums.append({**rail(f),**tri})
        rows.append({'experiment':'B4-T1-ratchet-trio-sum','factorial':footer,'target':E0,'delta':d,
                     **rail(f),**tri})
    owner=cust.store(f'ratchet_{footer}_{d}',lo,[('LPF',low),('GPF',high),('raw_m',m)])
    return {'factorial':footer,'H':E0,'delta':d,'lower':[L,U],'upper':[lo,hi],'bank':len(bank),
            'owner_map':owner,'owner_signature':owner_hash((low,high,m)),'OMC':packed(T),
            'walk':packed(np.column_stack((pth[:-1],pth[1:],loss))),
            'transfers':{k:packed(v) for k,v in groups.items()},
            'rails':rail_stats,'trio_sums':trio_sums},rows


def build(config,cust):
    outcomes=[]; rows=[]; ratchets=[]
    ticks={}
    for n in config['factorials']:
        t=time.perf_counter()
        for d in config['widths']:
            pick=config['slice14'] if n==14 and d>=40320 else None
            m=a7(n,d,pick)
            if m['tested']:
                obj,report=strict(m,cust,config)
                outcomes.append(obj); rows.extend(report)
                print('Strict',n,d,obj['target_count'],'K*',obj['first_tested_K_all_rails'],flush=True)
            else:
                outcomes.append(m)
        ticks[n]=round(time.perf_counter()-t,3)
    tuples=base_targets(config['growing'])
    h=max(E for A,E in tuples)
    ps,low,high=field(h)
    owners=cust.store('growing_owners',1,[('LPF',low),('GPF',high)])
    target_array=np.array([E for A,E in tuples],dtype=np.int64)
    omc=ledger(native_bits(low),target_array,a0=5)
    grow=[]
    for j,(scale,E) in enumerate(tuples):
        items=growing(ps,low,E,(2,3,4,5),a0=5)
        assert all(x['W']==omc[j,6] for x in items)
        grow.extend(items)
        rows.extend({'experiment':'B4-T1-growing','scale':scale,**x} for x in items)
    for n in config['ratchets']:
        for d in config['ratchet_widths']:
            meta,table=ratchet(factorial(n),d,cust,n)
            ratchets.append(meta); rows.extend(table)
            print('Ratchet',n,d,flush=True)
    return {'strict':outcomes,'strict_columns':RAW,
            'strict_OMC_columns':OMC[:8],'growing_OMC_columns':OMC,'growing_owners':owners,
            'growing':grow,'growing_OMC':packed(omc),'growing_upper_limit':h,'ratchets':ratchets},rows,ticks


def audit_source(lo,hi,signature,mode):
    p,truth=conventional_clip(lo,hi)
    low,high,m=clip_arrays(lo,hi)
    kernel().clip_owners(lo,hi,p,len(p),low,high,m)
    truth_match=np.array_equal(low==0,truth)
    if mode=='strict':
        m=np.where(low>7,m,0).astype(np.uint8)
    return truth,p,low,m,int(not truth_match)+int(owner_hash((low,high,m))!=signature)


def check_ray_rows(meta,T,table,p,owners,m,bank):
    """Independent per-conductor histogram on a fixed target in each 14! rail."""
    lo,_=meta['upper']
    L,_=meta['lower']
    tail=p[4:].astype(np.int64)
    ks=meta['K']
    max_k=max(ks)
    selected=[0] if meta['factorial']<14 else [int(np.flatnonzero(T[:,0]%12==f)[0]) for f in FAMILIES]
    errors=0
    for j in selected:
        E=int(T[j,0])
        locations=(E-bank-lo)//2
        own=owners[locations]
        keep=(own==0)|(own>7)
        used=locations[keep]
        q=own[keep]
        ranks=np.searchsorted(tail,q)
        ranks[q==0]=max_k
        ranks=np.minimum(max_k,ranks)
        addresses=np.zeros(len(owners),dtype=np.uint8)
        addresses[used]=ranks+1
        hist=np.zeros((max_k+1,len(tail)),dtype=np.int64)
        for i,r in enumerate(map(int,tail)):
            start=max(r*r,lo+(-lo%r))
            start+=r*int(start%2==0)
            x=addresses[(start-lo)//2::r]
            counts=np.bincount(x,minlength=max_k+2)
            hist[:,i]=counts[1:]
        suffix=np.cumsum(hist[::-1,:],axis=0)[::-1,:]
        for i,k in enumerate(ks):
            rc=suffix[k,:]
            sums=np.r_[0,np.cumsum(rc)]
            cut=(E-L)//int(tail[k])
            b=np.maximum(np.arange(len(tail))+1,np.searchsorted(tail,cut//tail,side='right'))
            reference=int(np.sum(rc*(sums[b]-sums[1:]),dtype=np.int64))
            who=used[ranks>=k]
            m0=m[who].astype(np.int64)
            expected=[len(m0),int(m0.sum()),int((m0*(m0-1)//2).sum()),
                      int((m0*(m0-1)*(m0-2)//6).sum()),int((m0==0).sum())]
            x=table[j,i]
            errors+=int(expected!=x[:5].tolist() or reference!=x[8] or
                        int((sums[-1]**2-np.dot(rc,rc))//2)!=x[7])
    return errors,len(selected)*len(ks)


def audit(config,res,state):
    errors=0; targets=0; bounds=0; ratchet_targets=0; transfer_steps=0; audited_owner_slots=0; direct=0
    strict_times={}
    for x in res['strict']:
        if not x['tested']: continue
        t=time.perf_counter()
        L,U=x['lower']; lo,hi=x['upper']
        mask,p,owners,multiplicity,errs=audit_source(lo,hi,x['owner_signature'],'strict')
        errors+=errs
        audited_owner_slots+=len(mask)
        T=unpack(x['OMC'])
        raw=unpack(x['crossings'])
        bank=np.flatnonzero(conventional_clip(L,U)[1])*2+L
        violations,n=check_ray_rows(x,T,raw,p,owners,multiplicity,bank)
        errors+=violations
        direct+=n
        if len(T)==x['complete_target_count']:
            independent=convolution_ledger(int(T[0,0]),x['delta']-2,L,U,bank,lo,mask,species=False)
            W=independent[:,6]
            errors+=int(np.any(T!=independent[:,:8]))
        else:
            W=np.empty(len(T),dtype=np.int64)
            count=(U-L)//2+1
            pre=prefix(mask)
            for j,ledger_row in enumerate(T):
                E=int(ledger_row[0])
                b=mask[(E-bank-lo)//2]
                W[j]=b.sum()
                ch=int(b[bank%4==1].sum())-int(b[bank%4==3].sum())
                stop=(E-L-lo)//2+1
                up=int(pre[stop]-pre[stop-count])
                expected=[E,count,len(bank),up,len(bank)-int(W[j]),count-len(bank)-up+int(W[j]),int(W[j]),ch]
                errors+=int(ledger_row.tolist()!=expected)
        for j,R in enumerate(x['R_caps']):
            F,U,P2,P3,C,_,m,A,B=raw[:,j,:].T
            errors+=int(((m>R)|(C!=W)|(R*(F-U)+2*P2>R*W)|(F-U+P2-P3>W)).sum())
            bounds+=len(W)
        targets+=len(T)
        strict_times[str(x['factorial'])]=round(strict_times.get(str(x['factorial']),0)+time.perf_counter()-t,3)
    truth,p,low,high=conventional(res['growing_upper_limit'],owners=True)
    errors+=int(owner_hash((low,high))!=res['growing_owners']['uncompressed_sha256'])
    T=unpack(res['growing_OMC'])
    oracle=ledger(truth,T[:,0],a0=5)
    errors+=int(np.any(T!=oracle))
    for j,E in enumerate(T[:,0]):
        out=growing(p,low,int(E),(2,3,4,5),a0=5)
        expected=res['growing'][4*j:4*j+4]
        errors+=sum(a!=b or b['BS2_floor']>int(oracle[j,6]) for a,b in zip(out,expected))
    del truth,p,low,high
    for r in res['ratchets']:
        L,U=r['lower']; lo,hi=r['upper']
        mask,ps,owners,_,errs=audit_source(lo,hi,r['owner_signature'],'ratchet')
        errors+=errs
        audited_owner_slots+=len(mask)
        bank=np.flatnonzero(conventional_clip(L,U)[1])*2+L
        T=convolution_ledger(r['H'],r['delta'],L,U,bank,lo,mask)
        errors+=int(np.any(T!=unpack(r['OMC'])))
        ratchet_targets+=len(T)
        x=unpack(r['walk'])
        path=np.r_[x[:,0],x[-1,1]]
        independent=persist(bank,lo,owners,path)
        errors+=int(np.any(independent!=x[:,2]) or independent.max()!=0)
        transfer_steps+=len(x)
        for label,step,residue,delta in (('backward_twin',-2,1,0),('forward_twin',2,5,0),('forward_cousin',4,1,2)):
            y=unpack(r['transfers'][label])
            got=carried(y[:,0]-delta,bank,lo,mask,step,residue,delta)
            errors+=int(np.any(got!=y[:,2]))
    return {'audited_strict_targets':targets,'audited_strict_bound_rows':bounds,'audited_growing_targets':len(res['growing']),
            'audited_ratchet_targets':ratchet_targets,'audited_walk_transitions':transfer_steps,
            'audited_segment_owner_slots':audited_owner_slots,'direct_covariance_rows':direct,'strict_rebuild_seconds':state,'strict_audit_seconds':strict_times,
            'soundness_violations':errors}


if __name__=='__main__':
    run('b4_t1',build,audit,{'factorials':[10,11,12,13,14],'widths':[5040,40320],
                            'slice14':128,'lastK':14,'growing':ANCHORS,'ratchets':[10,11,12,13],
                            'ratchet_widths':[40320,120960]},
        {'factorials':[10],'widths':[120],'slice14':8,'lastK':6,'growing':[10**6],
         'ratchets':[10],'ratchet_widths':[120]})
