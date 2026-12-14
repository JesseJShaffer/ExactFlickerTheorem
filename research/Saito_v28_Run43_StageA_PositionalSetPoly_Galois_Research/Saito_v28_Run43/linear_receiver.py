"""Native positional receiver with rank-linear species correction; exact finite tests."""
from fapa import *

def mark_sets(A,rr,hits,q0,U):
    assert q0*q0*q0*q0>U
    R=Mask.from_addresses(A,rr);Q=set();T=set();P=set();counts=Counter();inc=0
    vals={}
    for n,v in rr.items():
        f=v['factors'];r=len(hits[n]);omega=v['rsc'][12];assert omega<=3
        q=int(omega==3 and len(f)==2);t=int(omega==3 and len(f)==3)
        assert q==int(r==2) and t==int(r==3)
        h=1-r+q+2*t
        assert h==int(v['sp']=='P_A')
        if q:Q.add(n)
        if t:T.add(n)
        if h:P.add(n)
        vals[n]=h;inc+=r;counts[(r,q,t)]+=1
    qm=Mask.from_addresses(A,Q);tm=Mask.from_addresses(A,T);pm=Mask.from_addresses(A,P)
    assert not qm.had(tm).pos
    assert R.eval11()-inc+qm.eval11()+2*tm.eval11()==pm.eval11()
    return {'live':R.eval11(),'incidence':inc,'Q':qm.eval11(),'T':tm.eval11(),'P':pm.eval11()},pm,vals

def arm(a,U,q0,bank,A):
    row,live,rr,hits=exact_window(a,U,q0,bank,A)
    rec,pm,val=mark_sets(A,rr,hits,q0,U)
    return live,rr,pm,val

def bilateral(E,lo,hi,bank,q0,A):
    # Physical pullback is on the lower coordinate; both arms preserve own quotient witness.
    L,lr,LP,lv=arm(lo,hi,q0,bank,A)
    U,ur,UP,uv=arm(E-hi,E-lo,q0,bank,A)
    rU=Mask.from_addresses(A,(E-x for x in U.addresses()))
    rUP=Mask.from_addresses(A,(E-x for x in UP.addresses()))
    R=L.had(rU);P=LP.had(rUP)
    out=Counter();states={};pair=0;bil=0;chiral=Counter()
    for n in R.addresses():
        v=lr[n];w=ur[E-n];state=(v['sp'],w['sp']);states[n]=state;out[state]+=1
        # Canonical mirrored tensor radius M-n, restricted to the paired live set.
        M=E//2;d=M-n;assert d>=0 and M-d==n and M+d==E-n
        assert lv[n]*uv[E-n]==int(state==('P_A','P_A'))
        bil+=lv[n]*uv[E-n]
        chiral[(v['chi4'],w['chi4'])]+=1
        for x,f in ((n,v),(E-n,w)):
            assert witness(A,x,f['lpf'])[3]==0
            shear(x,f['lpf'],A)
    assert bil==P.eval11()==out['P_A','P_A'] and sum(out.values())==R.eval11()
    return {'E':E,'lo':lo,'hi':hi,'q0':q0,'live':R.eval11(),'PA_PA':bil,'tensor':{str(k):v for k,v in sorted(out.items())},'chiral':{str(k):v for k,v in sorted(chiral.items())}},states

def main():
    bank=prime_bank(1000000)
    rows=[];A=840
    for q0 in (3,5,7,11,13,17,23):
        U=min(q0*q0*q0*q0-1,q0+1023)
        row,R,rr,hits=exact_window(q0,U,q0,bank,A)
        rec,_,_=mark_sets(A,rr,hits,q0,U);rec.update(q0=q0,U=U);rows.append(rec)
    # All retained shell receipts: this is a rank/species histogram recheck, not replay.
    saved=json.loads(ROOT.joinpath('results','shells_contiguous.json').read_text())
    saved+=json.loads(ROOT.joinpath('results','shells_deep_small.json').read_text())
    saved+=json.loads(ROOT.joinpath('results','shells_deep_large.json').read_text())['rows']
    count=0
    for row in saved:
        if ipow(row['q0'],4)<=row['U']:continue
        h={int(k):v for k,v in row['rank_hist'].items()};r=sum(k*v for k,v in h.items())
        assert row['live']-r+h.get(2,0)+2*h.get(3,0)==row['P']
        count+=1
    bouts=[]
    for E in (720,30030,518400,9699690,223092870,250000000,446185740):
        q0=nextprime_after(isqrt(isqrt(E+2)),bank)
        assert ipow(q0,4)>E+2
        lo=q0 if E<=518400 else max(q0,E//3);hi=E//2 if E<=518400 else min(E//2,lo+8191)
        rec,s=bilateral(E,lo,hi,bank,q0,A)
        rec2,t=bilateral(E+2,lo,hi,bank,q0,A)
        S=set(s);T=set(t);old={n for n in S if s[n]==('P_A','P_A')};new={n for n in T if t[n]==('P_A','P_A')}
        persist=len(old&new);loss=len(old-new);gain=len(new-old)
        assert len(old)==persist+loss and len(new)==persist+gain
        common=S&T;changes=Counter((s[n],t[n]) for n in common)
        assert sum(changes.values())==len(common)
        rec.update(next_PA_PA=rec2['PA_PA'],persistent=persist,released=gain,blocked=loss,live_entered=len(T-S),live_exited=len(S-T),common=len(common),transition_cells=len(changes),scope='complete_rough_lower_carrier' if E<=518400 else 'clipped_8192_address_slice')
        bouts.append(rec);print({k:v for k,v in rec.items() if k not in ('tensor','chiral')},flush=True)
    save('linear_receiver',{'arbitrary_window_controls':rows,'retained_shell_histograms_verified':count,'bilateral':bouts})
if __name__=='__main__':main()
