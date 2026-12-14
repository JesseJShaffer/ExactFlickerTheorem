"""Secondary outward search on a guaranteed empty central CRT strip."""
from pathlib import Path
import json,subprocess,tempfile
from fractions import Fraction
from collections import Counter
from math import gcd
from corridors import plan,DELTAS
from run import ROOT,save,check_commit
def compare(a,b):
    # Descending g/log(p) equivalently descending g*log(other p); positive endpoints.
    return pow(b[1],a[0])>pow(a[1],b[0])
def log_merit_ticks(g,n):
    def ln_ratio(a,b):
        z=Fraction(a-b,a+b);r=z*z;term=z;acc=0
        for j in range(36):acc+=2*term/(2*j+1);term*=r
        return acc,acc+2*term/(73*(1-r))
    k=n.bit_length()-1
    a,b=ln_ratio(2,1);c,d=ln_ratio(n,1<<k)
    u,v=10000*g/(k*b+d),10000*g/(k*a+c)
    return [u//1,-((-v)//1)]
def main():
    import argparse
    ap=argparse.ArgumentParser();ap.add_argument('--observe',action='store_true');ap.add_argument('--candidate-list');args=ap.parse_args()
    check_commit();rows=[];clock=[];candidates=[]
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'center';subprocess.run(['g++','-O3','-std=c++17',str(ROOT/'w3/center.cpp'),'-lgmpxx','-lgmp','-o',exe],check=True)
        for delta in DELTAS:
            c=plan(delta);K=4096
            # Search both outward directions to five nominal corridor widths.
            slots=[u for u in range(-5*delta+1,5*delta,2) if gcd(c['r0']+u,c['M'])==1]
            left=max(u for u in slots if u<0);right=min(u for u in slots if u>0)
            src=' '.join(map(str,[K,c['M'],c['r0']]+slots))
            lines=subprocess.check_output([exe],input=src,text=True).splitlines()
            f,s,n,fn,sn=map(int,lines[-1].split()[1:]);assert len(lines)==s+1
            hist=Counter();rank=[];best=None;count=0
            for line in lines[:-1]:
                k,a,b,fixed=map(int,line.split());x=c['r0']+k*c['M']
                width=b-a;hist[width]+=1;count+=int(a==left and b==right)
                candidate=(width,x+a,delta,k,a,b)
                if best is None or width*best[1].bit_length()>=best[0]*(candidate[1].bit_length()-1):
                    if best is None or compare(candidate,best):best=candidate
                rank.append(candidate)
                assert bool(fixed)==(a==left and b==right)
            assert count==f
            candidates.extend(sorted(rank,reverse=True)[:8]);candidates.append(best)
            # Exact merit cut via exp(delta/18) comparison, only for maximizer.
            from corridors import exp_floor
            meets=(best[1]<=exp_floor(Fraction(best[0],18)))
            rows.append(dict(delta=delta,k_range=[1,K],left_protected=left,right_protected=right,
                fixed_preliminary_pairs=f,fixed_width=right-left,spill_preliminary_pairs=s,
                spill_endpoint_calls=n,truncated_pairs=K-s,maximum_observed_spacing_signal=max(hist),
                spacing_signal_at_max_preliminary_merit=best[0],any_preliminary_merit_ge18=meets,
                spacing_signal_histogram=dict(sorted(hist.items())),outer_radius=5*delta))
            clock.append([delta,fn,sn])
    if args.observe:
        save(ROOT/'w3/center_cpu_observation.json',{'columns':['delta','fixed_CPU_ns','spill_CPU_ns'],'times':clock})
    else:clock=json.loads((ROOT/'w3/center_cpu_observation.json').read_bytes())['times']
    for r,(_,f,s) in zip(rows,clock):
        for policy,t in [('fixed',f),('spill',s)]:
            val=Fraction(r[policy+'_preliminary_pairs']*10**9,t);r[policy+'_preliminary_pairs_per_CPU_second']=f'{val.numerator}/{val.denominator}'
    if args.candidate_list:save(Path(args.candidate_list),candidates)
    receipt={'evidence_class':'POST_OPENING_CENTERED_STRIP_POLICY_COMPARISON','corridors':rows,
        'scope':'k=1..4096 per sealed ray, nearest unstruck odd CRT slots below and above the center as nominal protected walls. Any between-slot addresses are CRT-composite. Preliminary spacing diagnostics only; strict frontier remains separate. Timed endpoint paths run independently, both scanning the identical center cohort.'}
    cp=ROOT/'w3/center_order_proof.json'
    if cp.exists():
        from partial_proof import verify as verify_partial
        witness=json.loads(cp.read_bytes());verify_partial(witness)
        c=plan(witness['delta']);X=c['r0']+witness['k']*c['M'];a,b=witness['offsets']
        assert 1<=witness['k']<=4096 and X+a==witness['p'] and X+b==witness['q'] and a<0<b
        receipt['certified_example']={k:witness[k] for k in ('delta','k','gap','p','q','offsets','known_odd_species','unknown_species_count','fully_classified_14_species')}
        receipt['certified_example']['proof']='w3/center_order_proof.json'
        receipt['certified_example']['orders_checked_including_base_2']=1+len(witness['n_minus_one'])
        receipt['certified_example']['merit_1e4_outward']=log_merit_ticks(witness['gap'],witness['p'])
    save(ROOT/'receipts/w3_centered.json',receipt)
if __name__=='__main__':main()
