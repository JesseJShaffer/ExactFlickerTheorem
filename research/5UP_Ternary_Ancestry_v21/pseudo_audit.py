"""Audit and enrich v21: exact prime-power clock intersection with the Y address
population, retaining all canonical RSC/pseudo ranks. No per-Y factor search.
The independent ordinary sieve is used only after the prospective run.
"""
import csv,math,json
from collections import Counter
from pathlib import Path
from native_v07_reference import wave_horizon_primes
HERE=Path(__file__).parent
rows=list(csv.DictReader((HERE/'events.csv').open()))
ys={int(r['Y']) for r in rows};maxY=max(ys);lo=min(ys)
ps=wave_horizon_primes(maxY)
prime=set(ps)
# Exact power clock raster: per source and depth, intersect physical events.
# The remaining factor after all sources <=sqrt(maxY) is at most one prime.
support={y:{} for y in ys}
clock_hits=0
for p in ps:
    if p*p>maxY:break
    pe=p;e=1
    while pe<=maxY:
        start=((lo+pe-1)//pe)*pe
        for y in range(start,maxY+1,pe):
            if y in ys:support[y][p]=e;clock_hits+=1
        pe*=p;e+=1

def decode(y,fs):
    rem=y//math.prod(p**e for p,e in fs.items())
    if rem>1:
        assert rem in prime and rem not in fs
        fs[rem]=1
    R=S=C=D=T=1;k=j=ell=B=0
    for p,e in fs.items():
        if e==1:R*=p;k+=1
        elif e%2==0:S*=p**(e//2);j+=1;B+=e//2
        else:
            C*=p;ell+=1;S*=p**((e-3)//2)
            if e>=5:j+=1;B+=(e-3)//2
        if e%2:D*=p
        T*=p**(e//2)
    assert R*S*S*C**3==D*T*T==y and D==R*C and T==S*C
    ra=k+B+2*ell;rb=k+ell+int(B+ell>0)
    assert ra==sum(e%2+e//2 for e in fs.values())
    assert rb==sum(e%2 for e in fs.values())+int(T>1)
    if k==j==ell==0:s='PS_UNIT'
    elif j==ell==0:s='PS_PA' if k==1 else 'PS_PB'
    elif k==ell==0:s='PS_SQ'
    elif k==j==0:s='PS_C'
    elif ell==0:s='PS_P_SQ'
    elif j==0:s='PS_P_C'
    elif k==0:s='PS_SQ_C'
    else:s='PS_P_SQ_C'
    return dict(Y_support=';'.join(f'{p}^{e}' for p,e in sorted(fs.items())),Y_R=R,Y_S=S,Y_C=C,Y_D=D,Y_T=T,Y_pseudo=s,Y_rankA=ra,Y_rankB=rb,Y_lpf=min(fs),Y_gpf=max(fs))
decoded={y:decode(y,fs) for y,fs in support.items()}
# Verify independent exact alphabet for the finite domain, after selection.
maxE=max(int(r['E1']) for r in csv.DictReader((HERE/'cells.csv').open()))
sieve=bytearray(b'\x01')*(maxE+1);sieve[:2]=b'\0\0'
for p in range(2,math.isqrt(maxE)+1):
    if sieve[p]:sieve[p*p::p]=b'\0'*((maxE-p*p)//p+1)
assert wave_horizon_primes(maxE)==[i for i,v in enumerate(sieve) if v]
# Add exact source and mod-3 intersection guarantee over each chosen balance window.
# At most one hit per inherited prime if width<2p; reachability is computed by quotient.
tight=0;triple_clear=Counter();prefix_bound=Counter();prefix_actual=Counter();Yfamilies=Counter()
anchors_by_N={}
for N0 in {int(r['N']) for r in rows}:
    pp=[p for p in ps if p<=N0]; W0=math.prod(pp); G0=W0*math.prod(p*p for p in pp if p*p<=N0); C0=G0*math.prod(p**3 for p in pp if p**3<=N0); anchors_by_N[N0]=(math.factorial(N0),W0,G0,C0)
for r in rows:
    N,E,a,p,q,X,Y,u,v,w,D=[int(r[k]) for k in ('N','E','a','p','q','X','Y','u','v','w','radius3')]
    A,W,G,C=anchors_by_N[N]
    off=lambda x,m:(lambda t:t if 2*t<=m else t-m)(x%m)
    r.update(decoded[Y]);r.update(Y_quotient=Y//A,Y_residual=Y%A,Y_graded_offset=off(Y,G),Y_full_squareorial_offset=off(Y,W*W),Y_cubeorial_offset=off(Y,C),witnessed_even_rail=(p+q)%12,target_rail=E%12)
    for k,x in zip(('u','v','w'),(u,v,w)):
        r.update({f'{k}_quotient':x//A,f'{k}_residual':x%A,f'{k}_rail':x%12})
        assert sieve[x] and 3<=x<E//2
    assert (decoded[Y]['Y_pseudo']=='PS_PA')==bool(int(r['Yprime']))==bool(sieve[Y]);assert math.gcd(Y,p*q)==1
    if (p+q)%12 in (4,10):assert Y%3==0 and not sieve[Y]
    Yfamilies[(p+q)%12]+=1
    # Exact tight span lemma, with width of the symmetric balance envelope.
    L=(X-D+2)//3;U=(X+D)//3
    tight_ok=U-L<2*min(p,q);tight+=tight_ok
    assert tight_ok
    def reach(s):
        r=a%s;r+=s if r%2==0 else 0
        return int(L+(r-L)%(2*s)<=U)
    hp,hq=reach(p),reach(q)
    # a=3 exceptional, excluded from 2-or-3 clock guarantee; if present use 2 hits.
    hit3=0 if E%3==0 else (2 if a==3 else 1)
    bound=max(0,3-hit3-hp-hq)
    actual=sum((E-x)%3!=0 and (E-x)%p!=0 and (E-x)%q!=0 for x in (u,v,w))
    assert actual>=bound
    triple_clear[int(r['external_inherited_clear'])]+=1;prefix_bound[bound]+=1;prefix_actual[actual]+=1
    r.update(tight_span=U-L,tight_inherited_single_hit=int(tight_ok),p_possible=hp,q_possible=hq,mod3_inherited_floor=bound,mod3_inherited_actual=actual)
with (HERE/'events_enriched.csv').open('w',newline='') as f:
    w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
receipt={'event_records':len(rows),'distinct_Y':len(ys),'nested_depth_pulses':clock_hits,'independent_alphabet_limit':maxE,'independent_alphabet_count':sum(sieve),'tight_span_checks':tight,'clear_inherited_hist':dict(triple_clear),'mod3_inherited_lower_hist':dict(prefix_bound),'mod3_inherited_actual_hist':dict(prefix_actual),'witnessed_even_species_hist':dict(Yfamilies),'Y_pseudo_hist':dict(Counter(v['Y_pseudo'] for v in decoded.values()))}
(HERE/'audit.json').write_text(json.dumps(receipt,indent=2)+'\n');print(receipt)
