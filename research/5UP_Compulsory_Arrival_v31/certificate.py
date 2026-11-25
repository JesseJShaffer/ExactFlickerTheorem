#!/usr/bin/env python3
"""Prospective block cardinality transfer certificate. No current PA word
read until certificate complete. Previous W masks are reduced to cardinality
per transported block; only early proper strikes and Newton square shadows
are used to upper-bound possible nontransferring predecessor PA positions.
"""
from stress import *

def early_and_powered(x,P,z):
    early=np.ones(len(x),bool);power=np.zeros(len(x),bool)
    for p in P:
        if p*p>int(x.max()):break
        if p<=z:early &= ~((x>=p*p)&(pulse(x,p)==1))
        power |= pulse(x,p*p)==1
    return early,power

def icbrt(n):
    lo=0;hi=1
    while hi**3<=n:hi*=2
    while hi-lo>1:
        m=(hi+lo)//2
        if m**3<=n:lo=m
        else:hi=m
    return lo

def main():
    P=seed(5039);z=icbrt(E1);rows=[];stats=[];checks=Counter();start=time.monotonic()
    for label,L,U in [('parent',120,600),('child',60,660),('promoted',120,4920)]:
        a0=L|1;A=np.arange(a0,U,2,dtype=np.int64);F=pack(native(A,P)&np.isin(A%12,list(R)));M=(1<<len(A))-1
        B=np.arange(E1-a0,E0-int(A[-1])-1,-2,dtype=np.int64);V=pack(native(B,P));early,power=early_and_powered(B,P,z);Q=pack(early);S=pack(early&~power)
        # No prior upper PA self-header here (all b>z). Removing all p²
        # leaves only distinct-factor squarefree semiprime possibilities after cubic screen.
        elig={e:pack(np.isin((e-A)%12,list(R))) for e in range(0,12,2)}
        old=[];sums=defaultdict(Counter);widths=(6,24,96,len(A));masks={w:(1<<w)-1 for w in widths};H=4
        # Coarse certification on full old stress for parent and child; promoted
        # sample first 6000 targets, enough for a same-domain diagnostic.
        count=COUNT if label!='promoted' else 6000
        for t in range(count):
            E=E0+2*t;e=E%12;cur=F&elig[e];hmax=min(H,t//3);D=[]
            for h in range(1,hmax+1):
                t0=t-3*h;sh=3*h;offset=COUNT-1-t0;prev=F&elig[(E-6*h)%12];W=(old[t0]<<sh)&M
                C=((prev&(Q>>offset))<<sh)&M;CN=((prev&(S>>offset))<<sh)&M
                assert W&~CN==0
                D.append((W,C&~cur,CN&~cur))
            # Read exact current PA only after prospective arithmetic certificates.
            floors={}
            if hmax==H:
                for w in widths:
                    mask=masks[w];e0=e1=0
                    for pos in range(0,len(A),w):
                        a=b=0
                        for W,C,CN in D:
                            k=((W>>pos)&mask).bit_count();a=max(a,k-((C>>pos)&mask).bit_count());b=max(b,k-((CN>>pos)&mask).bit_count())
                        e0+=a;e1+=b
                    assert e0<=e1;floors[w]=(e0,e1)
            actual=cur&(V>>(COUNT-1-t));old.append(actual);n=actual.bit_count();assert all(a<=b<=n for a,b in floors.values())
            if hmax!=H:continue
            for w,(a,b) in floors.items():
                zz=sums[e,w];zz.update(targets=1,actual_positive=int(n>0),early_positive=int(a>0),joint_positive=int(b>0),early_floor=a,joint_floor=b,actual_W=n,Newton_improved=int(b>a));checks['certificates']+=1
            if not floors[6][1] or (floors[6][0]==0 and floors[6][1]>0):rows.append(dict(case=label,E=E,family=f'E{e:02}',W=n,**{f'early_{w}':a for w,(a,b) in floors.items()},**{f'joint_{w}':b for w,(a,b) in floors.items()}))
        for (e,w),v in sorted(sums.items()):stats.append(dict(case=label,family=f'E{e:02}',odd_slot_block=w,physical_width=2*w,cutoff=z,**v))
        by=defaultdict(Counter)
        for (e,w),v in sums.items():by[w].update(v)
        print(label,{w:{k:v[k] for k in ('targets','actual_positive','early_positive','joint_positive','Newton_improved')} for w,v in by.items()},flush=True)
    # widths differ by case; stable keys
    if rows:
        keys=list(dict.fromkeys(k for r in rows for k in r))
        with (ROOT/'certificate_binding.csv').open('w',newline='') as f:w=csv.DictWriter(f,fieldnames=keys);w.writeheader();w.writerows(rows)
    write('certificate_species.csv',stats);(ROOT/'certificate_audit.json').write_text(json.dumps(dict(checks,seconds=time.monotonic()-start),indent=2)+'\n')
if __name__=='__main__':main()
