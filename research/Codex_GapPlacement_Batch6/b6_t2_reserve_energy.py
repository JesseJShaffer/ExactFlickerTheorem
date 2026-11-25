"""Strict A.7 reserve ledgers and matched historical narrow-bank replays."""
import csv
from math import factorial, isqrt
from time import perf_counter

import numpy as np

from b6_common import FAMILIES, ROOT, array, band_geometry, donors, i64, native, packed, rail, root, run, unpack
from b6_goldbach import OMC, conductors, digest, interval_ca, kernel as goldbach_kernel
from b6_t2_reserve_metrics import PeriodicBank, centers, compare, metrics, periodic

ARCHIVE=ROOT.parent/'5UP_Joint_Clearance_Pincer_v19'/'v15_cells.csv'
COLUMNS=OMC+['F','U','P2','P3']
STEPS=['W_release','W_block','U_release','U_block','LPF5','LPF7','LPF11']


def kernels():
    lib=native('b6_t2_kernel')
    U,B,I=[array(x) for x in (np.uint32,np.uint8,np.int64)]
    lib.forward_owners.argtypes=[i64,i64,U,i64,U,I,B]
    lib.forward_owners.restype=None
    lib.reserve.argtypes=[i64]*5+[U,B,B,i64,I,i64,I,i64,I,i64,I,I]
    lib.reserve.restype=i64
    k=goldbach_kernel()
    k.audit_owners_clip.argtypes=lib.forward_owners.argtypes
    k.audit_owners_clip.restype=None
    return lib,k


def a7(N,d):
    H=factorial(N)
    c=root(H-1,3)
    end,_=band_geometry(c)
    V=min(factorial(N-1)//4,H-end)//12*12
    assert V>3*d
    return H,V


def partition(H,d,h):
    offset_to_id={o:i for i,o in enumerate(range(2,d+1,2))}
    result=[]
    for e in range(2,min(d,h)+1,2):
        x=[offset_to_id[o] for o in range(e,d+1,h)]
        result.append((h,x,'stride'))
    return result


def fixed(N,d):
    H,V=a7(N,d)
    axes=list(range(H+2,H+d+1,2))
    plans=[g for h in (12,420,4620) for g in partition(H,d,h)]
    ratchet=[2*n+(0,2,-2)[(n-1)%3] for n in range(1,d//2+1)]
    assert sorted(ratchet)==list(range(2,d+1,2))
    plans.append((0,[r//2-1 for r in ratchet],'ratchet'))
    return {'N':N,'anchor':H,'V':V,'delta':d,'lower':[2*d+1,V-d-1],'z':root(axes[0],3),
            'targets':axes,'label':f'factorial_{N}','plans':plans}


def history(N,d):
    with ARCHIVE.open(newline='') as stream:
        candidates=({k:int(r[k]) for k in ('N','portfolio','E0','lags')} for r in csv.DictReader(stream))
        row=min((r for r in candidates if r['N']==N),key=lambda r:r['portfolio'])
    left,J=row['E0'],row['lags']
    assert N!=13 or (left,J)==(7005398408,141)
    halves=[(left,J),(left,(J+1)//2),(left+420*((J+1)//2),J//2)]
    for hix,(E,j) in enumerate(halves):
        axes=list(range(E,E+420*j,420))
        H,V=a7(N,d)
        H2=12*((E-2)//12)
        width=max(d,12*((axes[-1]-H2+11)//12))
        assert V>3*width
        start_seam=2*width+1
        stop_seam=V-width-1
        hi=axes[-1]
        z=isqrt(hi//2)+1
        ahi=(E-3)//z
        assert E-ahi>hi//2 and hi-z<z**3 and hi-z-(E-ahi)<2*z
        plans=[(420,list(range(j)),'stride')]
        plans.extend((4620,list(range(k,j,11)),'stride') for k in range(min(j,11)))
        for tag,L,U,cut in (('narrow',z|1,ahi if ahi%2 else ahi-1,z-1),
                            ('translated_A7',start_seam,stop_seam,root(E,3))):
            yield {'N':N,'anchor':H2,'factorial_anchor':H,'V':V,'delta':width,'lower':[L,U],
                   'z':cut,'targets':axes,'label':f'history_{N}_{hix}_{tag}','half':hix,'plans':plans}


def plan(meta):
    edges={}
    for h,ids,kind in meta['plans']:
        for a,b in zip(ids,ids[1:]):
            edges.setdefault((a,b),len(edges))
    return np.asarray(list(edges),dtype=np.int64).reshape(-1,2),edges


def frame(meta,cust,audit=False):
    lib,old=kernels()
    E=np.asarray(meta['targets'],dtype=np.int64)
    left,right=meta['lower']
    lo,hi=int(min(E))-right,int(max(E))-left
    z=meta['z']
    assert lo>max(z*z,1) and hi<(z+1)**3
    n=(hi-lo)//2+1
    u=np.zeros(n,dtype=np.uint32)
    v=np.zeros(n,dtype=np.int64)
    m=np.zeros(n,dtype=np.uint8)
    if audit:
        p,upper=interval_ca(lo,hi,'audit')
        _,lower=interval_ca(left,right,'audit')
        bank=np.flatnonzero(lower)*2+left
        get=old.audit_owners_clip
    else:
        p=conductors(isqrt(hi),'native')
        upper=np.empty(0,dtype=np.uint8)
        bank=donors(left,right)
        get=lib.forward_owners
    get(lo,hi,p,len(p),u,v,m)
    edges,pairs=plan(meta)
    out=np.zeros((len(E),len(COLUMNS)),dtype=np.int64)
    steps=np.zeros((len(edges),len(STEPS)),dtype=np.int64)
    ret=lib.reserve(left,right,lo,hi,z,u,m,upper,int(audit),bank,len(bank),E,len(E),edges,len(edges),out,steps)
    assert ret==0
    if audit:
        errors=int(np.any((u==0)!=upper))
        return out,steps,edges,digest(u,v,m),digest(bank),n,errors
    sidecar=cust.store(meta['label'],lo,[('LPF',u),('GPF',v),('proper_raw_m',m)])
    return out,steps,edges,pairs,bank,sidecar,[lo,hi]


def cover(meta,cust):
    a,s,edges,pairs,bank,sidecar,upp=frame(meta,cust)
    arithmetic=PeriodicBank(bank)
    rows=[]; groups=[]; base={'N':meta['N'],'frame':meta['label'],'z':meta['z']}
    for h,ids,kind in meta['plans']:
        seq=a[ids]
        F=seq[:,8]
        assert np.array_equal(F,seq[:,6]+seq[:,9])
        es=seq[:,0].tolist()
        e0=es[0]
        c=centers(F)
        ij=[pairs[x,y] for x,y in zip(ids,ids[1:])]
        dw=s[ij,0]-s[ij,1]
        du=s[ij,2]-s[ij,3]
        W=metrics(seq[:,6],F,dw,c[0])
        U=metrics(seq[:,9],F,du,c[1])
        if h:
            refined=meta['label'].endswith('_translated_A7') and (
                h==420 or (meta['half']==0 and e0 in (meta['targets'][0],meta['targets'][0]+2520)))
            refs=periodic(arithmetic,meta['z'],h,es,F,{'W':W,'U':U},
                          meta['label'].endswith('_narrow'),refined)
        else:
            # The transported net ratchet has constant stride +6 in each
            # phase subsequence. Arc cuts are certified on those substreams.
            refs={}
        record={**base,'kind':kind,'stride':h,'E0':e0,'J':len(seq),'W':W,'U':U,
                'periodic':refs,'persistence_5_7_11':s[ij,4:].sum(axis=0).tolist()}
        if not h:
            assert not np.any(s[ij,4:]) and all(abs(y-x) in (2,4) for x,y in zip(es,es[1:]))
            record['ratchet_periodic_substreams']=[
                {'E0':es[k],'J':len(es[k::3]),'stride':6,
                 'arcs':periodic(arithmetic,meta['z'],6,es[k::3],F[k::3],
                     {'W':metrics(seq[k::3,6],F[k::3],np.diff(seq[k::3,6]),c[0]),
                      'U':metrics(seq[k::3,9],F[k::3],np.diff(seq[k::3,9]),c[1])},False)}
                for k in range(3)]
        else:
            assert all(e%12==e0%12 for e in es)
        groups.append(record)
        geom=rail(e0%12) if h else {'family':'mixed','coupling':'mixed'}
        for chan,m in (('W',W),('U',U)):
            head={'experiment':'B6-T2-cell',**base,**geom,'channel':chan,'stride':h,'E0':e0}
            rows.append({**head,**{k:v for k,v in m.items() if not isinstance(v,dict)},
                         **{'balanced_'+k:v['deficit'] for k,v in m['integer_balanced'].items()}})
            for p,x in refs.items():
                z=x[chan]
                flat={k+suffix:v[j] for k,v in z.items() if k in
                      ('main','arc','remaining_tail','tail_over_main','abs_tail_over_main') and v
                      for j,suffix in enumerate(('_lo','_hi'))}
                rows.append({**head,**flat,'experiment':'B6-T2-phase-arc','conductor':p,
                             'den':z['den'],'pincer_cap_num':z['cap'],'pair_reference':z['pair_reference']})
    for r in a:
        head={**base,**rail(int(r[0])%12)}
        rows.append({'experiment':'B6-T2-OMC',**head,**dict(zip(COLUMNS,map(int,r)))})
    for (i,j),v in zip(edges,s):
        step=int(a[j,0]-a[i,0])
        assert all(not v[k] or step%p==0 for k,p in enumerate((5,7,11),4))
        rows.append({'experiment':'B6-T2-step',**base,**rail(int(a[i,0])%12),
                     'E0':int(a[i,0]),'E_next':int(a[j,0]),'stride':step,
                     **dict(zip(STEPS,map(int,v)))})
    return {**meta,'upper':upp,'owners':sidecar,'bank_size':len(bank),'bank_sha256':digest(bank),
            'OMC':packed(a),'edges':packed(edges),'steps':packed(s),'cells':groups},rows


def build(config,cust):
    frames=[]; rows=[]
    parents={}
    ticks={}
    for N in config['N']:
        t=perf_counter()
        opts=[fixed(N,config['delta'])]
        if N in config['history']:
            opts.extend(history(N,config['delta']))
        for case in opts:
            result,tab=cover(case,cust)
            frames.append(result)
            rows.extend(tab)
            if 'history' in case['label']:
                key=(N,case['half'])
                tag='narrow' if case['label'].endswith('_narrow') else 'wide'
                parents.setdefault(key,{})[tag]=result['cells']
        ticks[str(N)]=round(perf_counter()-t,3)
        print('reserve',N,len(opts),ticks[str(N)],flush=True)
    comparisons=[]
    for (N,half),both in parents.items():
        for wide,small in zip(both['wide'],both['narrow']):
            assert (wide['E0'],wide['stride'],wide['J'])==(small['E0'],small['stride'],small['J'])
            item={'N':N,'half':half,'E0':wide['E0'],'stride':wide['stride'],'J':wide['J'],
                  **rail(wide['E0']%12),**compare(wide,small)}
            comparisons.append(item)
            for arm in ('W','U'):
                vals=item[arm]
                base={k:x for k,x in item.items() if k not in ('W','U')}
                rows.append({'experiment':'B6-T2-matched',**base,'channel':arm,
                             **{k:v for k,v in vals.items() if not isinstance(v,dict)}})
                for p,v in vals['abs_tail_wide_over_narrow'].items():
                    rows.append({'experiment':'B6-T2-matched-tail',**base,'channel':arm,
                                 'conductor':p,'ratio_lo':v[0] if v else None,'ratio_hi':v[1] if v else None})
    return {'OMC_columns':COLUMNS,'step_columns':STEPS,'frames':frames,'comparisons':comparisons},rows,ticks


def audit(config,res,state):
    errors=targets=edges=sites=0
    for case in res['frames']:
        out,rel,ix,sha,bank,n,bad=frame(case,None,True)
        errors+=bad+int(np.any(out!=unpack(case['OMC'])))+int(np.any(rel!=unpack(case['steps'])))
        errors+=int(np.any(ix!=unpack(case['edges'])))+int(sha!=case['owners']['uncompressed_sha256'])
        errors+=int(bank!=case['bank_sha256'])
        targets+=len(out);edges+=len(ix);sites+=n
    # The legacy v19 period-main and clipped arithmetic use a different
    # center. Reproduce its exact early and final energies on all archived
    # conditioned cells, with no legacy upper counts entering the rebuild.
    archived={}
    with (ARCHIVE.parent/'clearance.csv').open(newline='') as stream:
        for r in csv.DictReader(stream):
            E0,int_stride=int(r['E0'])+420*int(r['residue']),4620
            archived[(int(r['N']),E0,int_stride,int(r['child_lags']))]=r
    replayed=0
    for case in res['frames']:
        if not case['label'].endswith('_narrow'):
            continue
        omc=unpack(case['OMC'])
        for g in case['cells']:
            k=(case['N'],g['E0'],g['stride'],g['J'])
            if k not in archived:
                continue
            old=archived[k]
            ref=g['periodic'][str(old['p'])]['v19_early'] if str(old['p']) in g['periodic'] else g['periodic'][int(old['p'])]['v19_early']
            c0=ref['center']
            target=set(range(g['E0'],g['E0']+g['stride']*g['J'],g['stride']))
            W=[int(r[6]) for r in omc if r[0] in target]
            errors+=int(c0!=int(old['center']) or ref['early_center_energy']!=int(old['early_energy'])
                        or sum((w-c0)**2 for w in W)!=int(old['final_energy']))
            replayed+=1
    return {'legacy_v19_replayed':replayed,'rebuild_factorial_seconds':state,'audited_targets':targets,'audited_transitions':edges,
            'audited_odd_owner_slots':sites,'audited_matched_cells':len(res['comparisons']),
            'soundness_violations':errors}


if __name__=='__main__':
    run('b6_t2',build,audit,{'N':[11,12,13,14],'delta':5040,'history':[12,13]},
        {'N':[11],'delta':120,'history':[]})
