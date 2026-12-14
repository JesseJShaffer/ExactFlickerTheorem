"""Bilateral source-mask census and separately scoped partial capacity certificate."""
from controls import *
def pn_controls(bank):
    checks=Counter();W=2;head=[2];prom=[]
    for q in bank[1:7]:
        raw={x for x in range(1,q*W) if rough(x,head)};strike={x for x in raw if x%q==0};prop={x for x in strike if proper(q,x)}
        coset={x for x in range(1,W) if rough(x,head)}
        assert strike=={q*x for x in coset} and prop==strike-{q};assert len(raw-strike)==(q-1)*len(coset)
        prom.append({'W':W,'q':q,'raw':len(strike),'proper':len(prop),'survivor':len(raw-strike)});checks['promotion_positions']+=len(raw)
        head.append(q);W*=q
    for A in (6,24,30,120,210):
        for p in bank[:12]:
            for r in (0,1,A-1):
                for t0 in (0,1,7):
                    J=37;lo=A*t0+r;hi=A*(t0+J-1)+r
                    S=Mask.full(A,lo,hi).phase(A,r);raw=S.phase(p,0);guard=raw.clip(p*p,hi)
                    assert guard.count()<=raw.count();assert set(guard.values())=={A*t+r for t in range(t0,t0+J) if proper(p,A*t+r)}
                    E=hi+17;assert set(S.hit(p,E).values())=={x for x in S.values() if proper(p,E-x)};checks['proper_hitmass']+=1
    # Raw proper-divisor semantics vs square onset. Both composite unions,
    # not source incidence masses, agree with a complete bank.
    omc=[]
    for E in range(6,202,2):
        R=Mask.full(24,3,E-3);ls=[];us=[];om=[];fl=[]
        for x in R.values():
            a,b=x,decode(24,reflect(24,E,x));
            for y in (a,b):
                O={p for p in bank[:bisect_right(bank,root(E-3))] if p<y and y%p==0};H={p for p in O if p*p<=y}
                assert bool(O)==bool(H) and (not O or min(O)==min(H));checks['omc_addresses']+=1
                checks['omc_mass_diff']+=len(O)-len(H)
    assert checks['omc_mass_diff']>0
    # Countermodel to the unbound certificate phase field, not to any proved theorem.
    witness_record=witness(120,721,7);assert witness_record==(6,1,103,0)
    return {'checks':dict(checks),'promotions':prom,'certificate_phase_control':{'A':120,'W':30,'q':7,'r':1,'actual_wave':6,'witness':witness_record,'permitted_wrong_phase':0},'negative_minorant':{'lower':-1,'upper':-1,'product':1,'actual_PA_PA':0}}

def bilateral(bank):
    out=[]
    for E,a,hi,headmax,zcut in [(518400,30030,150150,13,59),(250000000,510510,600600,17,499)]:
        U=hi-1;head=tuple(p for p in bank if p<=headmax);R=head_mask(4*30,a,U,head,E)
        # Full source-mask union on each arm. Prioritize head and Z1 in a
        # separate partial stage; never count this as non-enumeration.
        lowL=R.new(0);lowU=R.new(0)
        for p in bank:
            if p<=headmax:continue
            if p>zcut:break
            lowL=lowL.union(R.hit(p));lowU=lowU.union(R.hit(p,E))
        S=R.diff(lowL.union(lowU));M1=0;allL=R.new(0);allU=R.new(0);tailL=R.new(0);tailU=R.new(0)
        for p in bank:
            if p<=headmax:continue
            if p*p>E-a:break
            L=R.hit(p);V=R.hit(p,E);allL=allL.union(L);allU=allU.union(V)
            if p>zcut:
                M1+=S.had(L).count()+S.had(V).count();tailL=tailL.union(S.had(L));tailU=tailU.union(S.had(V))
        PA=R.diff(allL.union(allU));floor=max(0,S.count()-M1);assert floor<=PA.count()
        q0=nextp(zcut,bank);subcubic=q0**3>E-a
        assert M1>=tailL.count()+tailU.count()
        if subcubic:assert M1==tailL.count()+tailU.count()
        # Joint F39 Gram on common lower coordinate, including both arm clips.
        for p in (3,5,7,17,19,59,499):gram(p,R,3,E)
        # Verify exact factor records independently at deterministic spaced addresses.
        samples=list(R.values())[::max(1,R.count()//64)];
        for x in samples:
            for y,mask in ((x,allL),(E-x,allU)):
                f=direct_factor(y);record(24,y,f);assert (len(f)==1 and f[0][1]==1)==(not mask.contains(x))
        # Same fixed lower interval: births and losses of the PA-PA mask, not just counts.
        R2=head_mask(R.A,a,U,head,E+2);Z=R2.new(0)
        for p in bank:
            if p<=headmax:continue
            if p*p>E+2-a:break
            Z=Z.union(R2.hit(p)).union(R2.hit(p,E+2))
        PA2=R2.diff(Z);birth=PA2.diff(PA);loss=PA.diff(PA2);keep=PA.had(PA2);assert PA2.count()+loss.count()==PA.count()+birth.count()
        # Strict no-low-zone-enumeration fallback: no producer for the low loss.
        strict_floor=0
        row={'E':E,'slice_half_open':[a,hi],'head_max':headmax,'zcut':zcut,'R':R.count(),'after_Z1':S.count(),'Z1_union':R.count()-S.count(),'Z1_cross':lowL.had(lowU).count(),'tail_arm_mass':M1,'tail_same_arm_excess':M1-tailL.count()-tailU.count(),'partial_floor':floor,'exact_PA':PA.count(),'strict_no_Z1_enum_floor':strict_floor,'turnover':{'next_PA':PA2.count(),'born':birth.count(),'lost':loss.count(),'retained':keep.count()},'independent_factor_samples':2*len(samples),'target_label_queries_in_capacity':0,'evidence_class':'ADVANCE_PARTIALLY_ENUMERATED_BOUND (exact source phase masks, not target-primality oracle); strict Z1 bound unresolved'}
        print('bilateral',row,flush=True);out.append(row)
    save('bilateral',{'pn':pn_controls(bank),'rows':out})
