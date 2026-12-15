"""Exact variation of the physical and transposed channels on a common LPF partition."""
from fractions import Fraction as Q
from collections import Counter
from hashlib import sha256
from math import isqrt
import json
from check_bilateral import frozen, pulse, cube_root, window


def floor6(x):
    return x.numerator*1000000//x.denominator


def upper_log(z):
    # Two convergent atanh pencils, with geometric majorants on the tails.
    def upper(a,b):
        t=Q(a-b,a+b)
        assert 0<=t<=Q(1,3)
        return 2*(t+t**3/3+t**5/5+t**7/(7*(1-t*t)))
    e=z.bit_length()-1
    return e*upper(2,1)+upper(z,1<<e)


def tower_reference(z):
    # Independent whole-square check at small z. Partition by the largest source.
    ps=frozen(z)
    gain=Q(1)
    for p in ps:
        gain*=Q(p,p-1)
    external={}; interior=0
    for m in range(1,z*z+1):
        w=m
        for p in ps:
            for _ in range(m.bit_length()):
                if not pulse(p,w):
                    break
                w//=p
            if w==1:
                break
        if w==1:
            interior+=Q(1,m)
        else:
            u=m//w
            assert w>z and w*u==m and u<=z
            external[u,w]=m
    expected={(u,p):u*p for p in frozen(z*z) if p>z for u in range(1,z*z//p+1)}
    assert external==expected and interior<=gain
    return dict(z=z,outside=len(external),inside=z*z-len(external),
                inside_price=floor6(interior),gain=floor6(gain))


def turns(n, z, c, counts, hits):
    # Prime units. T is the ratio of the live gain to the final gain.
    bank = frozen(z)
    T = Q(1)
    for p in bank:
        T *= Q(p-1,p)
    A,G = sum(counts.values()),sum(hits.values())
    initial = T*A-T*T*G
    reserve = T*Q(7*n,10)
    # A separate finite diagnostic. It does not assume the asymptotic onset.
    assert Q(159,100)*upper_log(z)*T<=1
    probe_b=cube_root(n)
    before=initial
    rises=falls=off=triangle=gram=Q(0)
    total_weight=0
    previous = initial
    worst = (Q(0),0)
    positives=negatives=0
    for p in bank:
        old = T
        T *= Q(p,p-1)
        # compensation = sum f - p * strikeMass f. Same LPF removal in each channel.
        a = A - p*counts[p]
        g = G - p*hits[p]
        dA = old*a/(p-1)
        dG = old*(T*g+old*G)/(p-1)
        change = dA-dG
        A -= counts[p]
        G -= hits[p]
        current = T*A-T*T*G
        assert previous+change == current
        previous = current
        if p<=probe_b:
            before=current
        rises += max(0,change)
        falls += max(0,-change)
        off += max(0,-dA)+max(0,dG)
        triangle += abs(dA)+abs(dG)
        # Weight by the exact #021 height across the factorial anchor z!.
        j=z
        val=0
        for _ in range(z.bit_length()):
            j//=p
            val+=j
        assert j==0 and val>0
        weight=val*(p.bit_length()-1)
        total_weight+=weight
        gram+=max(0,-change)**2/weight
        worst = max(worst,(-change,p))
        positives += change>0
        negatives += change<0
    assert T==1 and initial+rises-falls == A-G and falls<=off<=triangle
    assert falls**2<=gram*total_weight and total_weight<=z*z.bit_length()
    return dict(c=c,probe_head=probe_b,head_margin=floor6(before),
                signed_loss_after_probe=floor6(before-A+G),
                terminal=A-G,terminalRows=A,terminalCells=G,
                opening_ok=initial>reserve, prefix_pass=reserve>=falls,
                factorial_price_pass=gram*total_weight<=reserve**2,
                factorial_vs_opening=(initial>0 and gram*total_weight<initial**2),
                gram_ppm=isqrt(int(10**12*gram*total_weight/(reserve**2))),split_pass=reserve>=off,abs_pass=reserve>=triangle,
                fall_ratio_ppm=floor6(falls/reserve),signs=[positives,negatives],
                opening=floor6(initial),reserve=floor6(reserve),
                EFT_ON=floor6(falls),EFT_OFF=floor6(off),absolute=floor6(triangle),
                rises=floor6(rises),largest_fall=[worst[1],floor6(worst[0])])


def profile(n,tally):
    L,U=n*n,n*n+2*n
    z=cube_root(U)
    clip=max(z,n//2)
    # One physical first strike, including all powers on both coordinates.
    owner=[0]*(2*n+1)
    for p in frozen(z):
        for u in range(L//p+1,U//p+1):
            x=p*u
            assert pulse(p,x)==1
            if not owner[x-L]:
                owner[x-L]=p
    counts=Counter(owner[1:])
    grid=Counter()
    clipped=Counter()
    examples=[]
    for d in range(z+1,n+1):
        for u in range(L//d+1,U//d+1):
            x=d*u
            assert pulse(d,x)==1 and u>n
            p=owner[x-L]
            grid[p]+=1
            if d<=clip:
                clipped[p]+=1
            if p and not examples and pulse(p,d) and pulse(p,u):
                examples.append(dict(x=x,slot=x-L,wave_slot=divmod(x,210),
                                     d=d,u=u,rem=x-d*u,shared_p=p))
    full=turns(n,z,n,counts,grid)
    cut=turns(n,z,clip,counts,clipped)
    # Independent full labels from #171 up through n. No use in the calculation above.
    rows,P,_,_,_,_,_=window(n,z,n,frozen(n))
    assert len(rows)==counts[0] and len(P)==full['terminal']
    assert cut['terminal']==sum(all(p>clip for p in ps) for ps in rows.values())
    assert grid[0]==sum(len(ps) for ps in rows.values())
    assert full['opening_ok']
    # Independent parity twin on A_b. All addresses outside it keep their weights.
    earlier,_,_,_,_,tags,_=window(n,cube_root(n),n,frozen(n))
    alt_rows=counts.copy()
    alt_grid=grid.copy()
    for x,ps in earlier.items():
        k,j,_,ell,*_=tags[x]
        if not j and not ell and k in (1,2,3):
            delta=1 if k==2 else -1
            # Pure rows, so no diagonal. Every composite digit <= n is a pair.
            digits=sum(z<p<=n for p in ps) + sum(z<p*r<=n for p in ps for r in ps if p<r)
            alt_rows[owner[x-L]]+=delta
            alt_grid[owner[x-L]]+=delta*digits
    assert min(alt_rows.values())>=0 and min(alt_grid.values())>=0
    twin=turns(n,z,n,alt_rows,alt_grid)
    assert twin['terminal']==0
    assert not (twin['opening_ok'] and twin['prefix_pass'])
    assert not twin['factorial_vs_opening']
    tally.update(shells=1,steps=len(frozen(z)),addresses=2*n,products=sum(grid.values()),
                 fall_pass=int(full['prefix_pass']),
                 gram_reserve_pass=int(full['factorial_price_pass']),
                 gram_opening_pass=int(full['factorial_vs_opening']),
                 twin_opening=int(twin['opening_ok']),twin_exact_zero=int(twin['terminal']==0),
                 twin_rejected=int(not twin['prefix_pass']),split_pass=int(full['split_pass']),
                 absolute_pass=int(full['abs_pass']),cancellation=int(full['EFT_ON']<full['EFT_OFF']))
    return dict(n=n,z=z,full=full,parity=twin,half_cut=cut,shared=examples)


def run():
    tally=Counter()
    dense=[profile(n,tally) for n in range(30,1025)]
    samples=[profile(n,tally) for n in (2310,10000,30030,100003,510510)]
    worst=max(dense+samples,key=lambda row:row['full']['fall_ratio_ppm'])
    controls=dict(twin_terminal=sum(v['parity']['terminal'] for v in dense+samples),
                  twin_fall_pass=sum(v['parity']['prefix_pass'] for v in dense+samples))
    return dict(all_checks_ok=True,native_operator_receipts=dict(tally),controls=controls,
                small_towers=[tower_reference(z) for z in (9,35,80)],
                units="Prices and margins in millionths of a prime, rounded down only at output",
                dense=[30,1024],dense_sha256=sha256(json.dumps(dense,sort_keys=True).encode()).hexdigest(),
                samples=samples,worst=worst)


if __name__=='__main__':
    assert __debug__
    print(json.dumps(run(),sort_keys=True,indent=2))
