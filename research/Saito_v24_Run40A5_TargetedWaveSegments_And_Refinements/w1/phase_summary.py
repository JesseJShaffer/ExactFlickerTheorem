"""Independent divisibility checks for fixed-head upper envelopes of the single-hit tail."""
from fractions import Fraction
import numpy as np
from summary import NMAX,TIERS,HEAD,primeflags
from math import isqrt
LABELS=['unfiltered_tail_primes','unfiltered_physical_hits','head','31','61','97','251','997','61_unlocated16','97_unlocated16','251_unlocated16','997_unlocated16']
def check_direct(r,ns,f):
    ps=np.flatnonzero(primeflags(NMAX))
    for n in ns:
        C=n*(n+1);h=2*isqrt(n);a=max(n*n+1,C-h);b=min((n+1)*(n+1),C+h+1)
        ix=TIERS.searchsorted(n,side='right')-1;w=int(TIERS[ix]);ph=int(HEAD[ix])
        if f==5:a=((n*n)//w+1)*w;b=a+w
        L=b-a;q=ps[(ps>L)&(ps<=n)]
        u=(a+q-1)//q;live=u*q<b
        ans=[len(q),int(live.sum())];blind=[]
        for cut in (ph,31,61,97,251,997):
            mask=live.copy()
            for p in ps[:ps.searchsorted(min(L,cut),side='right')]:mask&=(u%p)!=0
            ans.append(int(mask.sum()));blind.append(min(16,len(q))+int(mask[:-16].sum()))
        assert r[n-2].tolist()==ans+blind[2:],(n,f)
def summarize(work,base):
    from summary import emit
    data=np.memmap(work/'physical',mode='r',dtype='<u4',shape=(NMAX-1,3,12))
    ff=np.memmap(work/'forecast',mode='r',dtype='<u4',shape=(NMAX-1,12,4))
    ns=list(range(2,501))+[608,817,1401,10000,11415,12994,26160,109735,510543,750000,846564,971574,999999,NMAX]
    out={}
    for f,fn,name in [(1,'phase_cap','pronic'),(5,'phase_prim','prim_first')]:
        rr=np.memmap(work/fn,mode='r',dtype='<u4',shape=(NMAX-1,12))
        check_direct(rr,ns,f)
        rs=data[:,1,f].astype('i8');p=data[:,0,f].astype('i8')
        # For every non-vacuous bank this capacity was produced in the isolated prefix pass.
        active=rr[:,0]>0
        assert np.all(ff[:,f,0][active]==rs[active])
        med=int(rs[-1]);phi=725 if f==1 else 92160
        resid={}
        for i,key in enumerate(LABELS[2:],2):
            lower=rs-rr[:,i];assert np.all(lower<=p)
            assert np.all(rr[:,i]<=rr[:,0])
            samples={}
            for lo in (2,500,10000,100000):
                l=lower[lo-2:];live=active[lo-2:]
                samples[str(lo)]={'min':int(l.min()),'first_N_min':int(l.argmin()+lo),'eligible':len(l),'with_nonempty_unresolved_bank':int(live.sum()),
                  'at_least':{str(m):int(np.count_nonzero(l>=m)) for m in (1,2,3,5,10)},
                  'at_least_on_nonempty_bank':{str(m):int(np.count_nonzero((l>=m)&live)) for m in (1,2,3,5,10)}}
            bad=np.flatnonzero(lower<=0)
            resid[key]={'suffix':samples,'last_nonpositive':int(bad[-1]+2) if len(bad) else None,
              'nonpositive_N_if_at_most_32':(bad+2).tolist() if len(bad)<=32 else None,'tail_cap_N1M':int(rr[-1,i]),
              'certified_survivors_N1M':int(lower[-1]),'upper_obstruction_ratio_N1M':str(Fraction(phi-med+int(rr[-1,i]),phi))}
        out[name]={'head_ladder':resid,'N1M_raw_caps':rr[-1].tolist(),'oracle_N1M':int(p[-1]),'zero_separate_tail_count':int((~active).sum())}
    obj={'evidence_class':'post_opening_method_refinement_with_label_free_strike_producer_and_fresh_replay_cap_seal',
         'cofactor_screens_inclusive':LABELS,'method':'Rough medium capacity minus at-most-one placed strike per tail q meeting an independent cofactor prefix. Last-16 variants price each held q by one without examining its phase.',
         'small_bank_policy':'When the single-hit tail is empty the displayed R_L is the complete medium source count. Counts with a nonempty tail are explicitly recorded.',
         'independent_division_controls_per_family':len(ns),'families':out}
    emit(base/'PHASE_CAPS.json',obj);return obj
