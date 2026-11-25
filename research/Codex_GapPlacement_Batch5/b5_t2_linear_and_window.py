"""Sliding cutoff diagnostics with bounded sieve functions and a strict 14! replay."""
from fractions import Fraction
from math import factorial, isqrt, prod
from time import perf_counter

import numpy as np
from b5_common import FAMILIES, array, band_geometry, convolution, cube_root, donors, i64, packed, prefix, rail, root, run, unpack
from b5_exact_log import Q, lb, outward, sieve_functions
from b5_goldbach import (OMC, CLIP_COLS, board, center_stats, conductors, crossing, digest,
                         interval_ca, kernel, targets)

ALPHAS=tuple(map(Fraction,('1/5','2/9','1/4','2/7','1/3')))
LEVELS=tuple(map(Fraction,('1/2','4/7')))
RS=(2,3,4)
OUT=10**12


def cutoff_matrix(E):
    return [[root(e**alpha.numerator,alpha.denominator) for alpha in ALPHAS] for e in E]


def maximum_R(alpha):
    return (alpha.denominator-1)//alpha.numerator


def density(primes,E,z):
    return Fraction(prod(int(p)-2 for p in primes if 2<p<=z and E%int(p)),
                    prod(int(p)-1 for p in primes if 2<p<=z and E%int(p)))


def weighted(interval,a):
    return (interval[0]*a,interval[1]*a)


def diagnostic(E,alpha,z,X,Y,actual,p,uncut_hist,cut_hist):
    V=density(p,E,z)
    F,U,R=actual['F'],actual['U'],actual['R']
    credit=Fraction(2*actual['P2'],R)
    Elog=lb(E); zlog=lb(z)
    rows=[]
    for beta in LEVELS:
        u=beta/alpha
        lu=beta*Fraction(Elog[0],zlog[1]); hu=beta*Fraction(Elog[1],zlog[0])
        lower,upper=sieve_functions(u)
        lo_cut=int(np.searchsorted(p,root(E**beta.numerator,beta.denominator)//z,side='right'))
        raw_lost=int(uncut_hist[lo_cut:].sum())
        actual_lost=int(cut_hist[lo_cut:].sum())
        floored_functions=(sieve_functions(lu),sieve_functions(hu))
        f_floor=(floored_functions[0][0][0],floored_functions[1][0][1])
        F_floor=(floored_functions[1][1][0],floored_functions[0][1][1])
        named=[]
        for kind,f0,F0 in (('nominal',lower,upper),('integer_cutoff',f_floor,F_floor)):
            e=weighted(f0,X*V)
            u_m=weighted(F0,Y*V)
            # A ray with p*z>D has residual level below one. Charge its exact
            # pre-screen count in this alternate, still nominal, comparison.
            c=weighted(F0,(Y-raw_lost)*V)
            charged=(c[0]+raw_lost,c[1]+raw_lost)
            main=(e[0]-u_m[1]+credit,e[1]-u_m[0]+credit)
            charge_main=(e[0]-charged[1]+credit,e[1]-charged[0]+credit)
            okF=F>=e[1]
            okU=U<=u_m[0]
            named.append({'reference':kind,'f_bounds':outward(f0),'F_function_bounds':outward(F0),
                'lower_F_main_bounds':outward(e),'upper_U_main_bounds':outward(u_m),
                'actual_minus_lower_F_bounds':outward((F-e[1],F-e[0])),
                'upper_U_minus_actual_bounds':outward((u_m[0]-U,u_m[1]-U)),
                'margin_bounds':outward(main),'margin_over_F_bounds':outward((main[0]/F,main[1]/F)),
                'margin_raw_charged_bounds':outward(charge_main),
                'actual_verifies_main_lower_and_upper':okF and okU,
                'main_margin_positive':main[0]>0,
                'positive_with_finite_comparison':okF and okU and main[0]>0,
                'actual_verifies_lower':okF,'actual_verifies_upper':okU,
                'actual_verifies_upper_raw_charged':bool(U<=charged[0])})
        rows.append({'level_exponent':str(beta),'u_nominal':str(u),'u_integer_cutoff_bounds':outward((lu,hu)),
                     'p_max_with_residual_level_at_least_one':root(E**beta.numerator,beta.denominator)//z,
                     'raw_Y_below_residual_level_one':raw_lost,
                     'actual_U_below_residual_level_one':actual_lost,
                     'comparison':named,'scale':OUT,'V_exact':str(V),
                     'X':X,'raw_Y':Y,'pair_credit_exact':str(credit)})
    return rows


def table_center(config,cust):
    pairs=targets(config['scales'])
    E=[e for _,e in pairs]
    zs=cutoff_matrix(E)
    p,low,high,truth=board(max(E),'native')
    owners=cust.store('center_owners',1,[('LPF',low),('GPF',high)])
    counts,ledger,hists=center_stats(p,low,truth,E,zs,raw=True)
    rows=[]; groups=[]
    for j,(scale,e) in enumerate(pairs):
        result=[]
        for k,alpha in enumerate(ALPHAS):
            z=zs[j][k]
            a=counts[j,k]
            R=maximum_R(alpha)
            assert (z+1)**(R+1)>e
            value=crossing(R,*map(int,a[:8]),int(a[12]))
            assert sum(hists[j,k,2])==a[8]
            info=diagnostic(e,alpha,z,int(ledger[j,2]),int(a[8]),value,p,hists[j,k,2],hists[j,k,0])
            base={'experiment':'B5-T2-center','scale':scale,'target':e,**rail(e%12),'alpha':str(alpha),'z':z,**value,
                  'raw_Y':int(a[8])}
            rows.append(base)
            for diag in info:
                for profile in diag['comparison']:
                    rows.append({**base,'experiment':'B5-T2-linear-sieve','level':diag['level_exponent'],
                                 'u_nominal':diag['u_nominal'],**profile})
            result.append({**base,'linear_sieve':info,'guarded_and_raw_size_by_conductor':
                packed(np.column_stack((p,hists[j,k,0],hists[j,k,2])))})
        groups.append({'target':e,**rail(e%12),'rows':result})
    return {'owner_field':owners,'OMC':packed(ledger),'target_rows':groups,
            'guarded_and_raw_size_columns':['p','guarded_hits_after_screen','guarded_hits_before_screen'],
            'cutoff_matrix':zs},rows


def a7(n,d,pick):
    H=factorial(n)
    c=cube_root(H-1)
    lo,hi=band_geometry(c)
    V=min(factorial(n-1)//4,H-lo)//12*12
    assert V>3*d
    a0,a1=2*d+1,V-d-1
    E=np.arange(H+2,H+d+1,2,dtype=np.int64)
    if pick:
        groups=[E[E%12==f] for f in FAMILIES]
        offsets=np.arange(pick)
        E=np.asarray(sorted(np.concatenate([g[offsets*(len(g)-1)//(pick-1)] for g in groups])),dtype=np.int64)
    return {'N':n,'H':H,'delta':d,'W_ext':V,'lower':[a0,a1],
            'upper':[int(E[0])-a1,int(E[-1])-a0],'E':E,'tested_targets':len(E),
            'complete_frame_targets':d//2}


def extrema(num,den):
    k=min(range(len(num)),key=lambda i:Fraction(int(num[i]),int(den[i])))
    return str(Fraction(int(num[k]),int(den[k]))),k


def window(meta,cust):
    E=meta['E']; lo,hi=meta['upper']; L,H=meta['lower']
    p=conductors(isqrt(hi),'native')
    z=np.array([root(int(E[0]),r+1) for r in RS],dtype=np.int64)
    assert z.tolist()==[root(int(E[-1]),r+1) for r in RS]
    bank=donors(L,H)
    u=np.zeros((hi-lo)//2+1,dtype=np.uint32)
    v=np.zeros(len(u),dtype=np.int64)
    m=np.zeros(len(u),dtype=np.uint8)
    table=np.zeros((len(E),3,9),dtype=np.int64)
    O=np.zeros((len(E),8),dtype=np.int64)
    code=kernel().clipped_profiles(lo,hi,L,H,E,len(E),p,len(p),((bank-L)//2).astype(np.uint32),
                           len(bank),z,len(z),u,v,m,table,O)
    assert code==0,code
    owners=cust.store(f'A7_{meta["N"]}_{meta["delta"]}',lo,[('LPF',u),('GPF',v),('proper_raw_m',m)])
    reports=[]
    for f in FAMILIES:
        use=E%12==f
        t=E[use]
        for j,r in enumerate(RS):
            F,U,P2,P3,W,m0,A,D,pstar=table[use,j].T
            den=r*F*F
            main=r*F*(F-U)+2*D
            cov=2*(F*P2-D)
            sparse=2*(D-A)
            bs=r*(F-U)+2*P2
            assert np.all(cov+main==F*bs) and np.all(sparse<=0) and np.all(m0<=r)
            assert np.all(W==O[use,6]) and (r!=2 or np.all((W==F-U)&(P2==0)&(cov==0)))
            floor=-((-bs)//r)
            assert np.all(floor<=W)
            cov_min,i=extrema(cov,den)
            reports.append({'experiment':'B5-T2-A7','factorial':meta['N'],'delta':meta['delta'],**rail(f),
                            'R':r,'z':int(z[j]),'first_target':int(t[0]),'last_target':int(t[-1]),
                            'tested_targets':len(t),'p_star':int(pstar[0]),'negative_dense_rows':int((cov<0).sum()),
                            'min_cov_dense':cov_min,'binding_cov_target':int(t[i]),
                            'max_cov_dense':str(-Fraction(extrema(-cov,den)[0])),
                            'min_M_dense':extrema(main,den)[0],
                            'min_W_over_F':extrema(W,F)[0],'max_W_over_F':str(-Fraction(extrema(-W,F)[0])),
                            'min_BS2':int(floor.min()),'min_W':int(W.min()),
                            'min_BS2_over_W':extrema(floor,W)[0]})
    return {**{k:v for k,v in meta.items() if k!='E'},'bank':len(bank),'owners':owners,'z':z.tolist(),
            'OMC':packed(O),'crossing_rows':packed(table),'rails':reports},reports


def build(config,cust):
    center,rows=table_center(config,cust)
    cases=[]; times={}
    for n,d,pick in config['windows']:
        t=perf_counter()
        o,r=window(a7(n,d,pick),cust)
        times[str(d)]=round(perf_counter()-t,3)
        cases.append(o); rows.extend(r)
        print('A.7',n,d,o['tested_targets'],flush=True)
    return {'OMC_columns':OMC,'clip_columns':CLIP_COLS,'centers':center,'windows':cases},rows,times


def independent_owners(lo,hi,p):
    n=(hi-lo)//2+1
    lpf=np.zeros(n,dtype=np.uint32)
    gpf=np.zeros(n,dtype=np.int64)
    m=np.zeros(n,dtype=np.uint8)
    f=kernel().audit_owners_clip
    f.argtypes=[i64,i64,array(np.uint32),i64,array(np.uint32),array(np.int64),array(np.uint8)]
    f.restype=None
    f(lo,hi,p,len(p),lpf,gpf,m)
    return lpf,gpf,m


def direct_rows(frame,p,lp,m,bank,OMC,raw):
    errors=0
    L,_=frame['lower']; lo,_=frame['upper']
    z=frame['z']
    ps=p.astype(np.int64)
    ix=(OMC[:,0]%12).tolist()
    for f in FAMILIES:
        j=ix.index(f)
        E=int(OMC[j,0])
        a=(E-bank-lo)//2
        vals=lp[a]
        memberships=np.zeros(len(lp),dtype=np.uint8)
        memberships[a]=sum(((vals==0)|(vals>level)).astype(np.uint8) for level in z)
        bins=np.zeros((4,len(p)),dtype=np.int64)
        for ii,q in enumerate(map(int,p)):
            if q<=min(z): continue
            start=max(q*q,lo+(-lo%q))
            start+=q*int(start%2==0)
            bins[:,ii]=np.bincount(memberships[(start-lo)//2::q],minlength=4)
        for k,R in enumerate(RS):
            keep=(vals==0)|(vals>z[k])
            s=m[a[keep]].astype(np.int64)
            h=bins[3-k:,:].sum(axis=0).astype(np.int64)
            start=int(np.searchsorted(p,z[k],side='right'))
            pref=np.r_[0,np.cumsum(h)]
            D=(E-L)//int(ps[start])
            upper=np.maximum(np.arange(len(ps))+1,np.searchsorted(ps,D//ps,side='right'))
            dense=int(np.sum(h*(pref[upper]-pref[1:]),dtype=np.int64))
            total=int((pref[-1]**2-np.dot(h,h))//2)
            expected=[len(s),int(s.sum()),int((s*(s-1)//2).sum()),int((s*(s-1)*(s-2)//6).sum()),
                      int((s==0).sum()),int(s.max()),total,dense,int(p[start])]
            errors+=int(raw[j,k].tolist()!=expected)
    return errors,18


def audit(config,res,times):
    a=res['centers']
    O=unpack(a['OMC'])
    p,lp,gp,truth=board(int(O[:,0].max()),'audit')
    errors=int(digest(lp,gp)!=a['owner_field']['uncompressed_sha256'])
    del gp
    cases,oracle,hist=center_stats(p,lp,truth,O[:,0],a['cutoff_matrix'],raw=True)
    errors+=int(np.any(O!=oracle))
    profile_checks=0
    for j,b in enumerate(a['target_rows']):
        for k,row in enumerate(b['rows']):
            c=cases[j,k]
            values=crossing(row['R'],*map(int,c[:8]),int(c[12]))
            errors+=int(any(v!=row[key] for key,v in values.items()) or row['raw_Y']!=int(c[8]))
            errors+=int(np.any(unpack(row['guarded_and_raw_size_by_conductor'])!=
                               np.column_stack((p,hist[j,k,0],hist[j,k,2]))))
            profile_checks+=1
    del lp,truth,p,hist
    tcount=checks=0; checked_times={}
    for w in res['windows']:
        t=perf_counter()
        O=unpack(w['OMC']); C=unpack(w['crossing_rows'])
        L,H=w['lower'];lo,hi=w['upper']
        p,upper=interval_ca(lo,hi,'audit')
        lower=interval_ca(L,H,'audit')[1]
        lpf,gpf,multiplicity=independent_owners(lo,hi,p)
        errors+=int(np.any((lpf==0)!=upper))
        errors+=int(digest(lpf,gpf,multiplicity)!=w['owners']['uncompressed_sha256'])
        del gpf
        bank=L+np.flatnonzero(lower)*2
        if len(O)==w['complete_frame_targets']:
            offset=(O[:,0]-L-lo)//2
            f0=convolution(lower,upper)[offset].astype(np.int64)
            ch=convolution(lower&((L+2*np.arange(len(lower)))%4==1),upper)[offset].astype(np.int64)
            sig=2*ch-f0
        else:
            f0=np.empty(len(O),dtype=np.int64); sig=np.empty_like(f0)
            even=bank%4==1
            for j,t0 in enumerate(O[:,0]):
                a=upper[(t0-bank-lo)//2]
                f0[j]=int(a.sum()); sig[j]=2*int(a[even].sum())-f0[j]
        pre=prefix(upper); n=len(lower)
        stop=(O[:,0]-L-lo)//2+1
        up=pre[stop]-pre[stop-n]
        expected=np.column_stack((O[:,0],np.full(len(O),n),np.full(len(O),len(bank)),
                                  up,len(bank)-f0,n-len(bank)-up+f0,f0,sig))
        errors+=int(np.any(expected!=O))
        for k,r in enumerate(RS):
            F,U,P2,_,W,mm,_,_,_=C[:,k].T
            errors+=int(((W!=f0)|(r*(F-U)+2*P2>r*f0)|(mm>r)).sum())
        bad,num=direct_rows(w,p,lpf,multiplicity,bank,O,C)
        errors+=bad; checks+=num
        tcount+=len(O)
        checked_times[str(w['delta'])]=round(perf_counter()-t,3)
    return {'audited_center_cutoffs':profile_checks,'audited_window_targets':tcount,
            'audited_window_bound_rows':3*tcount,'independent_window_covariance_rows':checks,
            'rebuild_window_seconds':times,'audit_window_seconds':checked_times,'soundness_violations':errors}


if __name__=='__main__':
    run('b5_t2',build,audit,{'scales':[10**7,10**8],'windows':[(14,5040,None),(14,40320,32)]},
        {'scales':[10**6],'windows':[(10,120,None)]})
