"""Cubic one-sided discrepancy and fixed-carrier phase cancellation."""
from fractions import Fraction

import json
from math import factorial,isqrt

import numpy as np

from b7_common import ROOT, array, band_geometry, donors, i64, native, packed, rail, root, run, unpack
from b7_exact_log import Q, ceiling, lb, ln_ratio
from b7_goldbach import board, center_stats, digest, OMC, conductors, targets, interval_ca, kernel as goldbach_kernel

SCALES=[10**6,factorial(10),10**7,factorial(11),5*10**7,10**8,5*10**8]
MAX=2**64-1


def kernels():
    lib=native('b7_t1_kernel')
    H,U,I=[array(x) for x in (np.uint16,np.uint32,np.int64)]
    lib.screened_half.argtypes=[H,i64,i64,U]
    lib.screened_half.restype=i64
    lib.histograms.argtypes=[U,i64,i64,U,i64,I]
    lib.histograms.restype=None
    lib.cell_phases.argtypes=[U,i64,i64,i64,U,i64,I,i64,I,i64,i64,I]
    lib.cell_phases.restype=None
    return lib


def fixed(x):
    d=x.numerator*Q
    return [d//x.denominator,ceiling(d,x.denominator)]


def enclose(a,b):
    return [a*Q//b,ceiling(a*Q,b)]


def cumulative(bands,keys):
    return {k:[sum(r[k][j] for r in bands) for j in (0,1)] for k in keys}


def one(E,n,z,U,ps,hits,hist):
    d={}
    cols=[]
    keylist=('B','B_guard','Vplus','Vplus_guard','D_over_F2','Vhist','Vhist_guard')
    r=0
    for p,h,(np0,C,hr) in zip(ps,hits,hist):
        p,h,np0,C,hr=map(int,(p,h,np0,C,hr))
        cols.append([p,h,np0,C,hr])
        if E%p==0:
            r+=h
            assert h<=1 and hr==0
            continue
        assert hr==h
        disp=(p-1)*(np0+2*C)-np0*np0
        assert disp>=0
        k=((p-1)//z).bit_length()-1
        dx=max(0,h*(p-1)-n);dy=max(0,h*(p-1)-np0)
        v=[(1,p-1),(np0,n*(p-1)),(dx*dx,n*n*(p-1)),
           (dy*dy,n*np0*(p-1)) if np0 else (0,1),
           (disp,n*n*(p-1)),((p-2)*disp,n*n*(p-1)),
           ((p-2)*disp,n*np0*(p-1)) if np0 else (0,1)]
        assert dx*dx<=(p-2)*disp and dy*dy<=(p-2)*disp
        g=d.setdefault(k,{'band':k,'conductor_count':0,**{key:[0,0] for key in keylist}})
        g['conductor_count']+=1
        for key,(a,b) in zip(keylist,v):
            lo,hi=enclose(a,b)
            g[key][0]+=lo
            g[key][1]+=hi
    assert r<=2 and sum(hits)==U
    bands=[d[k] for k in sorted(d)]
    res={'resonant_U':r,'bands':bands,**cumulative(bands,keylist)}
    for suffix in ('','_guard'):
        a,b=res['B'+suffix]; vl,vh=res['Vplus'+suffix]
        g0=Q-ceiling(Q*r,n)-b; g1=Q-Q*r//n-a
        floor=[g0-isqrt(b*vh)-1,g1-isqrt(a*vl)]
        assert n*floor[0]<=Q*(n-U) and g0>0 and a>0
        failure=[g0*g0//b,ceiling(g1*g1,a)]
        run=0
        for row in bands:
            run+=row['Vhist'+suffix][0]
            if run>failure[1]:
                res['first_exceed_band'+suffix]=row['band']
                break
        else:res['first_exceed_band'+suffix]=None
        res['floor'+suffix]=floor
        res['failure'+suffix]=failure
    return res,np.asarray(cols,dtype=np.int64)


def scale_slopes(rows):
    high=rows[-6:];prev=rows[-12:-6]
    out=[]
    scale=lb(high[0]['target'],prev[0]['target'])
    for x,y in zip(high,prev):
        scale=lb(x['target'],y['target'])
        tags={}
        for key in ('Vhist','Vhist_guard','Vplus','Vplus_guard','D_over_F2'):
            # The largest scale comparison uses direct rational logarithm bounds.
            a,b=x[key];c,d=y[key]
            if a<=0 or c<=0:continue
            ll=lb(a,d)[0];hh=lb(b,c)[1]
            tags[key]=[min(ll*Q//s for s in scale),max(ceiling(hh*Q,s) for s in scale)]
        out.append({'scale':x['scale'],'target':x['target'],**rail(x['target']%12),'slope':tags})
    return out


def local_owner(lo,hi,mode):
    native_owner=native('b7_t2_kernel').forward_owners
    old=goldbach_kernel().audit_owners_clip
    U,B,I=[array(x) for x in (np.uint32,np.uint8,np.int64)]
    for f in (native_owner,old):
        f.argtypes=[i64,i64,U,i64,U,I,B]
        f.restype=None
    if mode=='native':
        p=conductors(isqrt(hi),mode)
        truth=None
    else:
        p,truth=interval_ca(lo,hi,mode)
    n=(hi-lo)//2+1
    u=np.zeros(n,np.uint32);v=np.zeros(n,np.int64);m=np.zeros(n,np.uint8)
    (native_owner if mode=='native' else old)(lo,hi,p,len(p),u,v,m)
    if truth is not None:
        assert np.array_equal(u==0,truth)
    return p,u,v,m


def cells(N,delta,mode):
    H=factorial(N)
    V=min(factorial(N-1)//4,H-band_geometry(root(H-1,3))[0])//12*12
    L,R=2*delta+1,V-delta-1
    es=np.arange(H+2,H+delta+1,2,dtype=np.int64)
    z=root(int(es[-1]),3)
    _,lp,gp,raw=local_owner(int(es[0])-R,int(es[-1])-L,mode)
    if mode=='native':
        bank=donors(L,R)
    else:
        _,truth=interval_ca(L,R,'audit')
        bank=np.flatnonzero(truth)*2+L
    lo=int(es[0])-R
    p=conductors(isqrt(int(es[-1])),mode)
    U,B,I=[array(x) for x in (np.uint32,np.uint8,np.int64)]
    reserve=native('b7_t2_kernel').reserve
    reserve.argtypes=[i64]*5+[U,B,B,i64,I,i64,I,i64,I,i64,I,I]
    reserve.restype=i64
    O=np.zeros((len(es),12),dtype=np.int64)
    empty=np.empty((0,2),dtype=np.int64)
    assert reserve(L,R,lo,int(es[-1])-L,z,lp,raw,np.empty(0,np.uint8),0,
                   bank,len(bank),es,len(es),empty,0,O,np.empty((0,7),np.int64))==0
    assert np.all(O[:,8]==O[:,6]+O[:,9])
    out=[]
    for f in (0,2,4,6,8,10):
        arr=es[es%12==f]
        e=int(arr[0])
        up=lp[(e-bank-lo)//2]
        F=np.ascontiguousarray(bank[(up==0)|(up>z)],dtype=np.uint32)
        ps=p[(p>z)&(p<=isqrt(e))]
        assert len(ps) and min(ps)>12
        for h in (420,4620):
            stride=h//12
            mem=np.asarray([(k,len(arr[k::stride])) for k in range(min(stride,len(arr)))],dtype=np.int64)
            records=np.zeros((len(mem),12,12),dtype=np.int64)
            if h==4620:
                assert len(arr)<2*stride
            kernels().cell_phases(F,len(F),e,z,ps,len(ps),arr,len(arr),mem,len(mem),h,records)
            for k,j in mem:
                for row in records[k]:
                    # Directed error at most one last unit per conductor.
                    assert (int(row[1])<<64|(int(row[0])&MAX))<=(int(row[5])<<64|(int(row[4])&MAX))+int(row[11])
            out.append({'N':N,'H':H,'V':V,'delta':delta,'anchor':e,**rail(f),'z':z,
                        'stride':h,'F':len(F),'members':mem.tolist(),'energy':packed(records)})
    return {'N':N,'lower':[L,R],'lo':lo,'upper_owner_sha256':digest(lp,gp,raw),
            'lower_bank_sha256':digest(bank),'groups':out,'OMC':packed(O)}


def common_samples(E,p,lp,truth,z):
    data,o,h=center_stats(p,lp,truth,E,z)
    res=[]
    lib=kernels()
    for j,e in enumerate(E):
        F,U,P2,P3,W=map(int,data[j,0,:5])
        assert P2==P3==0 and W==F-U
        c=z[j][0]
        use=(p>c)&(p<=isqrt(e));ps=p[use]
        a=np.empty(F,np.uint32)
        n=lib.screened_half(lp,e,c,a)
        assert n==F
        tab=np.empty((len(ps),3),np.int64)
        lib.histograms(a,n,e,ps,len(ps),tab)
        res.append((F,U,W,ps,h[j,0,0,use].tolist(),tab,o[j]))
        if j%6==5:print('histograms',e,flush=True)
    return res


def prior_floors():
    path=ROOT.parent/'Codex_GapPlacement_Batch6'/'b6_t1_prospective.json'
    # Only analytically derived floors, to compare after native production.
    data=json.loads(path.read_bytes())
    return {row['target']: row['Abel']['discrete']['terminal_normalized_witness_margin_fixed']
            for row in data['result']['target_rows']}


def build(config,cust):
    ts=targets(config['scales'])
    E=[e for _,e in ts];z=[[root(e,3)] for e in E]
    p,lp,gp,truth=board(max(E),'native')
    sha=digest(lp,gp)
    del gp
    raw=common_samples(E,p,lp,truth,z)
    del lp
    prev=prior_floors()
    rows=[]; records=[]
    for (scale,e),zc,(F,U,W,ps,hit,hist,omc) in zip(ts,z,raw):
        res,h=one(e,F,zc[0],U,ps,hit,hist)
        base={'target':e,'scale':scale,'z':zc[0],**rail(e%12),'F':F,'U':U,'P2':0,'P3':0,
              **dict(zip(OMC[1:],map(int,omc[1:])))}
        result={**base,**res,'histogram_moments':packed(h),'Abel_terminal_normalized':prev[e]}
        records.append(result)
        rows.append({'experiment':'B7-T1-single',**base,**{k:v for k,v in res.items() if not isinstance(v,list)},
                     **{k+'_'+s:str(Fraction(x,Q)) for k,v in result.items() if isinstance(v,list) and
                        k!='bands' for s,x in zip(('lo','hi'),v)}})
        for band in res['bands']:
            rows.append({'experiment':'B7-T1-band',**base,'band':band['band'],
                         'conductor_count':band['conductor_count'],
                         **{k+'_'+s:str(Fraction(x,Q)) for k,v in band.items() if isinstance(v,list)
                            for s,x in zip(('lo','hi'),v)}})
    del raw
    cell_rows=[]
    for N in config['factorials']:
        result=cells(N,config['delta'],'native');cell_rows.append(result)
        for omc in unpack(result['OMC']):
            rows.append({'experiment':'B7-T1-cell-OMC','N':N,**rail(int(omc[0])%12),
                         **dict(zip(OMC+['F','U','P2','P3'],map(int,omc)))})
        for g in result['groups']:
            raw=unpack(g['energy'])
            for (k,j),a in zip(g['members'],raw):
                for d,r in enumerate(a):
                    n=int(r[11])
                    if not n:continue
                    header={k0:v for k0,v in g.items() if k0 not in ('members','energy')}
                    line={'experiment':'B7-T1-cell',**header,'E0':g['anchor']+12*k,'J':j,'band':d,
                          'conductor_count':n,'omitted_resonant_incidence':int(r[10])}
                    for i,key in enumerate(('phase_energy','worst_hist','distinct_phase_cap','requested_phase_cap','dispersion')):
                        value=(int(r[2*i+1])<<64)|(int(r[2*i])&MAX)
                        line[key+'_lo']=str(Fraction(value,Q));line[key+'_hi']=str(Fraction(value+n,Q))
                    rows.append(line)
        print('frozen carrier cells',N,flush=True)
    return {'owner_sha256':sha,'odd_owner_slots':(max(E)+1)//2,'Q':Q,'single':records,
            'single_slopes':scale_slopes(records) if len(records)>6 else [],
            'cells':cell_rows,'cell_OMC_columns':OMC+['F','U','P2','P3'],'histogram_columns':['p','h','n_p','C_p','H(E_mod_p)']},rows,None


def audit(config,res,state):
    E=[x['target'] for x in res['single']]
    p,lp,gp,truth=board(max(E),'audit')
    errors=int(digest(lp,gp)!=res['owner_sha256'])
    del gp
    a=common_samples(E,p,lp,truth,[[r['z']] for r in res['single']])
    del lp,truth
    for row,(F,U,W,ps,h,tab,o) in zip(res['single'],a):
        x=np.column_stack((ps,h,tab))
        errors+=int(not np.array_equal(x,unpack(row['histogram_moments'])))
        errors+=int([row[k] for k in OMC[1:]]!=list(o[1:]))
        errors+=int(row['F']!=F or row['U']!=U or row['W']!=W)
    groups=0
    for case in res['cells']:
        current=cells(case['N'],config['delta'],'audit')
        errors+=int(case!=current)
        groups+=len(case['groups'])
    return {'audited_single_targets':len(a),'audited_conductors':sum(len(x[3]) for x in a),
            'audited_cell_groups':groups,'soundness_violations':errors}


if __name__=='__main__':
    run('b7_t1',build,audit,{'scales':SCALES,'factorials':[11,12,13],'delta':5040},
        {'scales':[10**6],'factorials':[11],'delta':120})
