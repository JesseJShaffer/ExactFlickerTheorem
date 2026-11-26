#!/usr/bin/env python3
"""Exact Pythagorean/pentagonal gap-energy certificates on the Burau carrier.
Native P(n+1) wave generator adapted from supplied rank2 v07. No upper prime
labels used in construction. Optional separate native upper bitmap audit.
"""
import argparse,bisect,csv,heapq,math,time,json
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

def bootstrap():
    W,U,ps=2,[1],[2]
    for _ in range(3):
        q=U[1] if len(U)>1 else W+1
        U=sorted(a+j*W for a in U for j in range(q) if j!=(-a*pow(W,-1,q))%q)
        W*=q;ps.append(q)
    ext=[u for u in U if 1<u<20]
    comp={p*q for i,p in enumerate(ext) for q in ext[i:] if p*q<W}
    ps.extend(u for u in U if u>1 and u not in comp)
    return W,U,ps
@lru_cache(None)
def primes_to(limit):
    W,U,ps=bootstrap()
    if limit<W:return [p for p in ps if p<=limit]
    active=[p for p in primes_to(math.isqrt(limit)) if p>7]
    J=limit//W;rails=[bytearray(J+1) for _ in U]
    for q in active:
        inv=pow(W,-1,q)
        for a,rail in zip(U,rails):
            phase=(-a*inv)%q;start=max(1,(q*q-a+W-1)//W)
            first=start+(phase-start)%q
            if first<=J:rail[first:J+1:q]=b'\1'*((J-first)//q+1)
    return ps+[j*W+a for j in range(1,J+1) for a,rail in zip(U,rails) if j*W+a<=limit and not rail[j]]

def P(x):
    assert x>0 and math.gcd(x,6)==1
    return (x*x-1)//24

def v(p,x):
    assert x!=0
    x=abs(x);e=0
    while x%p==0:x//=p;e+=1
    return e

def algebra_checks():
    n=0;ps=[5,7,11,13,17,19,23]
    for i in range(1,101):
        x,y=6*i-1,6*i+1
        assert P(x)==i*(3*i-1)//2 and P(y)==i*(3*i+1)//2
        assert P(y)-P(x)==i and P(x+6)-P(y)==2*i+1
        assert P(x*x)==24*P(x)**2+2*P(x)
        for p in ps:
            for e in range(1,5):
                z=p**e*x;assert P(z)==p**(2*e)*P(x)+P(p**e)
                assert (24*P(z)+1)%(p**(2*e))==0
                for f in range(1,5):
                    a,b=p**e*x,p**f*y
                    if a==b:continue
                    assert v(p,P(a)-P(b))==v(p,a-b)+v(p,a+b)
                    if v(p,a)!=v(p,b):assert v(p,P(a)-P(b))==2*min(v(p,a),v(p,b))
                    n+=1
    for M in range(4,100):
        for r in range(1,M):
            A=M*M-r*r;D=2*M*r;H=M*M+r*r
            assert A*A+D*D==H*H
            assert H+D==(M+r)**2 and H-D==(M-r)**2
            n+=1
    return n

def edge_energies(xs,M,mode):
    # Primary r, secondary upper-square (24*pentagonal displacement),
    # Pythagorean vector (D,H), where D=2Mr, H=M²+r².
    out=[]
    for a,b in zip(xs,xs[1:]):
        d=b-a
        if mode=='linear':e=d*d
        elif mode=='pentagonal':e=(d*(2*M+a+b))**2
        elif mode=='harmonic':e=d*d*(4*M*M+(a+b)**2)
        else:raise ValueError(mode)
        out.append(e)
    return out

def energy_count_floor(R,S,M,mode):
    er=edge_energies(R,M,mode);es=edge_energies(S,M,mode)
    deficit=sum(es)-sum(er)
    if deficit<=0:return 0,deficit,0
    # Insert k missing points into S. Each original gap E_j can lose at
    # most E_j*k/(k+1). The successive marginal losses E_j/(m*(m+1))
    # are decreasing, so the top-k marginal sum is a valid uniform ceiling.
    # Therefore require enough insertions for this ceiling to reach deficit.
    heap=[(-Fraction(e,2),i,1) for i,e in enumerate(es) if e]
    heapq.heapify(heap);total=Fraction(0);k=0
    while total<deficit:
        z,i,m=heapq.heappop(heap);total-=z;k+=1
        if k>len(R)-2:raise AssertionError('energy floor exceeds carrier size')
        heapq.heappush(heap,(-Fraction(es[i],(m+1)*(m+2)),i,m+1))
    simple=(2*deficit+max(es)-1)//max(es)
    return k,deficit,simple

def carrier(M,ps):
    z=math.isqrt(M);W=math.prod(ps[:bisect.bisect_right(ps,z)])
    # As in the native screened radius source, but restricted to endpoints
    # >=5 on both 6n±1 channels. Bounds 0 and M-2 are shared sentinels.
    R=[[] for _ in range(12)];S=[[] for _ in range(12)]
    for a in ps[bisect.bisect_left(ps,5):bisect.bisect_left(ps,M)]:
        b=2*M-a
        if math.gcd(a,M)==1 and math.gcd(b,W)==1:R[b%12].append(M-a)
    for p in ps[bisect.bisect_right(ps,z):bisect.bisect_right(ps,math.isqrt(2*M-5))]:
        if M%p==0:continue
        low=max(p,M//p+1);high=(2*M-5)//p
        for q in ps[bisect.bisect_left(ps,low):bisect.bisect_right(ps,high)]:
            if M%q: S[(p*q)%12].append(p*q-M)
    rows=[]
    for rail in (1,5,7,11):
        rr=sorted(R[rail]);ss=sorted(S[rail]);assert len(set(ss))==len(ss)
        if (2*M-rail)%12 not in (1,5,7,11):assert not rr;continue
        # For the catalog also enforce lower endpoint >=5 and legal rail.
        R0=[0]+rr+[M-2];S0=[0]+ss+[M-2]
        dr=max(b-a for a,b in zip(R0,R0[1:]));ds=max(b-a for a,b in zip(S0,S0[1:]))
        row=dict(M=M,E=2*M,family=(2*M)%12,upper_rail=rail,R=len(rr),S=len(ss),count_floor=max(0,len(rr)-len(ss)),maxgap_floor=int(dr<ds),old_energy_floor=int(sum(edge_energies(R0,M,'linear'))<ds*ds))
        for mode in ('linear','pentagonal','harmonic'):
            floor,deficit,simple=energy_count_floor(R0,S0,M,mode)
            row[mode+'_floor']=floor;row[mode+'_deficit']=deficit;row[mode+'_simple']=simple
        row['best_floor']=max(row[k] for k in ('count_floor','maxgap_floor','linear_floor','pentagonal_floor','harmonic_floor'))
        rows.append((row,rr,ss))
    return rows

def local_rows(cache,tiles):
    for parent,rr,ss in cache:
        M=parent['M'];H=M-2
        for nt in tiles:
            for t in range(nt):
                l=H*t//nt;h=H*(t+1)//nt
                # Strict interior clips: boundary positions are not claimed.
                # Distinct tile interiors are disjoint, so their floors add.
                R=rr[bisect.bisect_right(rr,l):bisect.bisect_left(rr,h)]
                S=ss[bisect.bisect_right(ss,l):bisect.bisect_left(ss,h)]
                if not R:continue
                R0=[l]+R+[h];S0=[l]+S+[h]
                dr=max(b-a for a,b in zip(R0,R0[1:]));ds=max(b-a for a,b in zip(S0,S0[1:]))
                row=dict(M=M,E=2*M,family=parent['family'],upper_rail=parent['upper_rail'],tiles=nt,tile=t,lo=l,hi=h,R=len(R),S=len(S),count_floor=max(0,len(R)-len(S)),maxgap_floor=int(dr<ds),old_energy_floor=int(sum(edge_energies(R0,M,'linear'))<ds*ds))
                for mode in ('linear','pentagonal','harmonic'):
                    floor,deficit,simple=energy_count_floor(R0,S0,M,mode);row[mode+'_floor']=floor;row[mode+'_deficit']=deficit
                row['best_floor']=max(row[k] for k in ('count_floor','maxgap_floor','linear_floor','pentagonal_floor','harmonic_floor'))
                yield row,R,S

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--out',type=Path,default=Path('harmonic_results'));ap.add_argument('--audit',action='store_true');ap.add_argument('--scales',nargs='+',type=int,default=[300,1000,3000,10000,30000,100000]);ap.add_argument('--per-scale',type=int,default=60);ap.add_argument('--tiles',nargs='+',type=int,default=[4,16,64]);a=ap.parse_args();a.out.mkdir(parents=True,exist_ok=True)
    t=time.monotonic();checks=algebra_checks();Ms=sorted(set(M for scale in a.scales for M in range(scale,scale+a.per_scale)));ps=primes_to(max(Ms));cache=[]
    for M in Ms:cache.extend(carrier(M,ps))
    # No upper-prime labels were read in constructing any row above.
    if a.audit:
        up=set(primes_to(2*max(Ms)))
        for row,rr,ss in cache:
            actual=sum(row['M']+r in up for r in rr);row['actual']=actual
            assert actual==len(set(rr)-set(ss)) and row['best_floor']<=actual,(row,actual)
    locals_=[];local_summary={}
    for row,rr,ss in local_rows(cache,a.tiles):
        if a.audit:
            actual=sum(row['M']+r in up for r in rr);row['actual']=actual;assert actual==len(set(rr)-set(ss)) and row['best_floor']<=actual
        locals_.append(row)
    for nt in a.tiles:
        ls=[r for r in locals_ if r['tiles']==nt];local_summary[str(nt)]={'cells':len(ls),'count_inconclusive':sum(r['count_floor']==0 for r in ls),'energy_rescues_count_and_gap':sum(r['count_floor']==r['maxgap_floor']==0 and max(r['linear_floor'],r['pentagonal_floor'],r['harmonic_floor'])>0 for r in ls),'harmonics_rescue_linear_count_gap':sum(max(r['count_floor'],r['maxgap_floor'],r['linear_floor'])==0 and max(r['pentagonal_floor'],r['harmonic_floor'])>0 for r in ls),'harmonic_strict_over_linear_count_gap':sum(max(r['pentagonal_floor'],r['harmonic_floor'])>max(r['count_floor'],r['maxgap_floor'],r['linear_floor']) for r in ls),'new_energy_strict_over_old':sum(r['best_floor']>max(r['count_floor'],r['maxgap_floor'],r['old_energy_floor']) for r in ls)}
    if locals_:
        with (a.out/'local_certificates.csv').open('w',newline='') as f:w=csv.DictWriter(f,fieldnames=list(locals_[0]));w.writeheader();w.writerows(locals_)
    rows=[r for r,_,_ in cache];keys=('count_floor','maxgap_floor','old_energy_floor','linear_floor','pentagonal_floor','harmonic_floor','best_floor')
    summary={'algebra_checks':checks,'targets':len(Ms),'rail_rows':len(rows),'audit':a.audit,'positive_rail_rows':{k:sum(r[k]>0 for r in rows) for k in keys},'positive_targets':{k:len({r['M'] for r in rows if r[k]>0}) for k in keys},'pentagonal_beats_linear':sum(r['pentagonal_floor']>r['linear_floor'] for r in rows),'harmonic_beats_linear':sum(r['harmonic_floor']>r['linear_floor'] for r in rows),'new_energy_over_old_portfolio':sum(max(r['linear_floor'],r['pentagonal_floor'],r['harmonic_floor'])>max(r['count_floor'],r['maxgap_floor'],r['old_energy_floor']) for r in rows),'new_harmonic_over_linear_count_maxgap':sum(max(r['pentagonal_floor'],r['harmonic_floor'])>max(r['linear_floor'],r['count_floor'],r['maxgap_floor']) for r in rows),'local_summary':local_summary,'seconds':round(time.monotonic()-t,3)}
    with (a.out/'rail_certificates.csv').open('w',newline='') as f:w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
    (a.out/'summary.json').write_text(json.dumps(summary,indent=2)+'\n');print(json.dumps(summary,indent=2))
if __name__=='__main__':main()
