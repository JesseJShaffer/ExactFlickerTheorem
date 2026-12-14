"""Open the physical shell only after validating all eight forecast commitments."""
import sys,json,hashlib,zipfile,gzip
from pathlib import Path
from collections import Counter,defaultdict
from functools import cache
from fractions import Fraction as F
from math import gcd,isqrt
HERE=Path(__file__).resolve().parent
BASE=HERE.parent
sys.path.insert(0,str(BASE/'w1'))
from forecast import primes,geom,readw,check,apply,np
from reuse import embed_primal,embed_dual,bounds
OUT=BASE/'receipts'
def dump(fname,data):
    OUT.mkdir(parents=True,exist_ok=True)
    (OUT/fname).write_text(json.dumps(data,sort_keys=True,separators=(',',':'))+'\n')
def seal():
    raw=(BASE/'FORECAST_COMMITMENTS.txt').read_bytes()
    rows=raw.decode().splitlines();assert len(rows)==8
    for j,row in enumerate(rows,1):
        expected,name=row.split();assert name==f'forecasts/F{j}.json'
        assert hashlib.sha256((BASE/name).read_bytes()).hexdigest()==expected
    return hashlib.sha256(raw).hexdigest()
def identity(row):
    return (row['N'],row['W'],int(row['track']=='B'),row['level'],int(row['collar']=='BUF+'),row['k'],0)
def series(v):
    return [str(x) for x in v]
@cache
def physical(n):
    L=n*n;Q=2*n;work=list(range(L+1,L+Q+1));marked=bytearray(Q);pg=primes(n)
    for p in sorted(pg):
        i0=(-L-1)%p
        for i in range(i0,Q,p):
            marked[i]=1
            while work[i]%p==0:work[i]//=p
    actual={};small={}
    for w,M in ((2,16),(6,72)):
        rr={r:[0]*5 for r in range(M) if gcd(r,M)==1};small[w]=0
        for i,rem in enumerate(work):
            m=L+i+1
            if gcd(m,w)!=1:continue
            v=rr[m%M]
            if rem==1:v[2]+=1
            else:
                assert rem>n and m//rem<=n
                h=m//rem
                if h==1:v[0]+=1
                elif h in pg:
                    v[1]+=1;small[w]+=int(h<=isqrt(Q))
                else:v[4]+=1
        assert sum(a[0] for a in rr.values())==sum(not v and gcd(L+i+1,w)==1 for i,v in enumerate(marked))
        assert sum(sum(a) for a in rr.values())==sum(gcd(L+i+1,w)==1 for i in range(Q))
        actual[w]=rr
    return actual,small
def species3(q):return q[0],q[1]+q[3],q[2]
def total_rail(d):
    return [sum(q[j] for q in d.values()) for j in range(5)]
def run_grid(F1,commit):
    summaries={};delta={};sets=[[],[]];checks=[];changes=[]
    for row in F1['grid_A']+F1['grid_B']:
        case=identity(row);n,w,g,l,o,k,_=case
        P,_=physical(n);actual=P[w];tot=total_rail(actual)
        R={int(r):list(map(F,q)) for r,q in row['by_rail'].items()}
        # Prime-head and composite-head mass and smooth donors partition the wheel.
        assert sum(sum(q[i] for i in [0,1,2,4]) for q in R.values())==sum(tot)
        lower=F(row['min_P1']);assert lower==sum(q[0] for q in R.values())<=tot[0]
        frac={r:tuple(a-b for a,b in zip(species3(R.get(r,[0]*5)),species3(v))) for r,v in actual.items()}
        delta[case]=frac
        sums=[sum(a[j] for a in frac.values()) for j in range(3)]
        canceled=[(sum(abs(a[j]) for a in frac.values())-abs(sums[j]))/2 for j in range(3)]
        checks.append((lower,tot[0],case));sets[g].append(dict(case=list(case),min_P1=str(lower),physical_prime_count=tot[0],slack=str(tot[0]-lower),witness_sha256=row['witness_sha256']))
        rec=dict(case=list(case),optimizer_minus_physical_by_finest_rail={r:series(t) for r,t in frac.items()},signed_sum=series(sums),opposing_rail_mass=series(canceled))
        moduli=((4,8,16) if w==2 else (12,18,24,36))
        active=set(moduli[:l] if w==2 or l<3 else moduli)
        discrepancies={}
        for M in moduli:
            signed=defaultdict(F)
            for r,physical_counts in actual.items():
                candidate=R.get(r,[0]*5)
                signed[r%M]+=sum(candidate[i]-physical_counts[i] for i in (0,1,2,4))
            assert sum(signed.values())==0
            need=sum(max(F(),v) for v in signed.values())
            if M in active:assert not need
            discrepancies[str(M)]=str(need)
        rec['whole_wheel_mass_to_reassign_for_d1_phase']=discrepancies
        prev=(n,w,g,l-1,o,k,0)
        if prev in delta:
            dv={r:[a-b for a,b in zip(frac[r],delta[prev][r])]for r in frac}
            change=[sum(d[j] for d in dv.values()) for j in range(3)]
            rec['phase_minus_previous_by_finest_rail']={r:series(q) for r,q in dv.items()}
            rec['phase_minus_previous_total']=series(change)
            changes.append((change[0],case))
        summaries[case]=rec
    for row in F1['positive_lower_only']:
        case=tuple(row['case']);n,w=case[:2];v=F(row['positive_lower']);a=total_rail(physical(n)[0][w])[0]
        assert v<=a;checks.append((v,a,case))
    for g,tag in enumerate('AB'):
        dump('w1_grid_'+tag+'.json',dict(evidence_class='RETROSPECTIVE_CONTROL',forecast_seal=commit,track=tag,rows=sets[g]))
    dump('w1_species.json',dict(evidence_class='RETROSPECTIVE_CONTROL',forecast_seal=commit,fields=['P1','P2_mix_plus_P2_smooth','smooth_total'],
        sign='optimizer minus physical, signed count units',opposing_rail_mass='(sum abs(rail difference) minus abs(global difference))/2. Phase-to-phase comparisons use the representatives committed in F1.',
        physical=[dict(N=n,W=w,by_finest_rail=physical(n)[0][w],small_prime_head=physical(n)[1][w])for n in sorted({c[0] for c in summaries})for w in (2,6)],
        rows=[r for c,r in sorted(summaries.items())]))
    low,a,c=min(checks,key=lambda t:t[1]-t[0])
    dump('w1_physical_checks.json',dict(evidence_class='RETROSPECTIVE_CONTROL',forecast_seal=commit,
        grid_minima_checked=len(summaries),sign_only_lowers_checked=len(F1['positive_lower_only']),violations=0,
        closest_slack=str(a-low),closest_case=list(c),closest_physical=a,closest_lower=str(low),upper_reality_scope='Every sealed Grid A/B minimum and additional width minimum, plus every sign-only predecessor.'))
def mutation(F1,commit):
    row=next(r for r in F1['grid_B'] if r['min_P1']!='0');case=identity(row);data=geom(case)
    x,y=readw(BASE/'w1/certificates'/row['witness']);assert check(data,x,y)
    j=min(x);v=x[j];z=F(v.numerator+1,v.denominator);X=dict(x);X[j]=z
    assert not check(data,X,y)
    A,b,*_=data;lhs,u=apply(A,X);neq=[i for i,(a,r) in enumerate(zip(lhs,b)) if a!=int(r)*u];assert neq
    dump('w1_mutation.json',dict(evidence_class='FALSIFIED_OR_REFUTED',forecast_seal=commit,
        case=list(case),mutation='positive primal numerator plus one at fixed denominator',column=j,old=str(v),mutated=str(z),rejected=True,
        failed_exact_moment_rows=len(neq),first_failed_row=neq[0],bounds_emitted=0))
def main():
    commit=seal();F1=json.loads((BASE/'forecasts/F1.json').read_bytes())
    run_grid(F1,commit);mutation(F1,commit)
    from calibration import run_tau
    run_tau(F1,commit,dump,physical,identity)
if __name__=='__main__':main()
