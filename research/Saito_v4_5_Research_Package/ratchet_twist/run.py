"""Square-anchored ERH certificates. Run directly, from any working directory."""
import argparse
import json
import sys
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
from pathlib import Path

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'twist'))
from common import S, DISPLAY, CONDUCTORS, ceildiv, jacobi, interval, log_lo, prime_range, prime_log_mass_upper
from banks import int_root, head_weights
from small import small,lpfx
from liouville import finite_lambda

def up_math(x):
    return ceildiv(x.numerator*S,x.denominator)

def down_math(x):
    return x.numerator*S//x.denominator

def invroot(x):
    return F(S,isqrt(x*S*S))

def invroot_low(x):
    return F(S,isqrt(x*S*S)+1)

@lru_cache(maxsize=150000)
def err_point(x):
    options=[]
    if x<=10**12:options.append(F(2072,1000)*invroot(x))
    if x>=8*10**9:options.append(F(S,840*log_lo(x)))
    return up_math(min(options))

@lru_cache(maxsize=150000)
def err_integral(a,b):
    if a>=b:return 0
    if a<10**12<b:return err_integral(a,10**12)+err_integral(10**12,b)
    options=[]
    if b<=10**12:options.append(F(4144,1000)*(invroot(a)-invroot_low(b)))
    if a>=8*10**9:
        options.append(F(log_lo(log_lo(b)+2)+2-log_lo(log_lo(a)),840*S))
    return up_math(min(options))

def ap_harmonic(l,u,size,phi):
    """Harmonic mass of the selected reduced residue classes."""
    if u<=l:return F(),F()
    if l<10**12<u:
        a,b=ap_harmonic(l,10**12,size,phi)
        c,e=ap_harmonic(10**12,u,size,phi)
        return a+c,b+e
    ll,lu=log_lo(l),log_lo(u)
    mainlo=F(size*(log_lo(lu)-log_lo(ll+2)-2),phi*S)
    mainhi=F(size*(log_lo(lu+2)+2-log_lo(ll)),phi*S)
    options=[]
    if u<=10**12:
        i,j=F(S,ll), F(S,lu)
        options.append(F(2072,1000)*(invroot(l)*i+invroot(u)*j+
                       2*(invroot(l)-invroot_low(u))*(i+i*i)))
    if l>=8*10**9:
        i,j=F(S,ll),F(S,lu)
        options.append((i-F(S,lu+2)+F(3,2)*i*i+j*j/2)/840)
    e=size*min(options)
    return max(F(0),mainlo-e), mainhi+e

def make_events(jumps,chars,lo,hi,v,stop):
    events=defaultdict(int)
    for j in range(2,stop+1):
        l,r=max(v,lo//j),hi//j
        if l<r:
            coeff=jumps[j]*chars[j%len(chars)]*S//j
            events[l]+=coeff
            events[r]-=coeff
    return events

def head_envelope(events,phi,rounding):
    rs=rs_err=partial=0
    near=middle=0
    last=None
    for x in sorted(events):
        # Summation by parts on f/p against d theta_chi, within
        # constant f sections and at the actual jumps.
        if last is not None:
            middle+=abs(partial)*err_integral(last,x)
        jump=events[x]
        near+=abs(jump)*err_point(x)
        old=abs(partial)
        partial+=jump
        d=old-abs(partial)
        ln=log_lo(x)
        rs+=d*(ln+(2 if d>0 else 0))
        rs_err+=abs(d)*ceildiv(S*S,2*ln)
        last=x
    assert partial==0
    # All reduced classes have absolute character one; the main terms cancel.
    return min(F(rs+rs_err,S*S),F(phi*(near+middle),S*S))+rounding

def signed_total(d,chars,span,lo,hi,weights,stop):
    v=int_root(d**11,8)
    jumps=[0]*(stop+1)
    for k,b in weights.items():
        for j in range(k,stop+1,k):jumps[j]+=b
    head=make_events(jumps,chars,lo,hi,v,stop)
    phi=sum(abs(t) for t in chars)
    rounding=F(stop-1,S)*prime_log_mass_upper(v,hi//2)
    val=head_envelope(head,phi,rounding)
    tail=sum((F(abs(b)*span,k*(stop//k+1)) for k,b in weights.items()),F())*prime_log_mass_upper(v,hi//(stop+1))
    return head,val+tail

def small_cross(d):
    y,a,z=d*d,d**4,d**8
    fs=[p for p in prime_range(y,a) if jacobi(p*p-1,d)>=0]
    cuts={}
    for f in fs:cuts.setdefault(z//f,[]).append(f)
    stream=iter(prime_range(a,max(cuts)))
    b=next(stream,None)
    count={1:0,-1:0}; weight={1:0,-1:0}
    masses={1:[0,0,0],-1:[0,0,0]}
    for stop,keys in sorted(cuts.items()):
        while b is not None and b<=stop:
            s=jacobi(b,d)
            count[s]+=1
            weight[s]+=S//b
            b=next(stream,None)
        for p in keys:
            s=jacobi(p,d)
            n,low=count[s],weight[s]
            masses[s][0]+=n
            masses[s][1]+=low//p
            masses[s][2]+=ceildiv(low+n,p)
    return {str(s):dict(pairs=v[0],reciprocal=interval(F(v[1],S),F(v[2],S))) for s,v in masses.items()}

def large(d):
    y,a,z=d*d,d**4,d**8
    chars=[jacobi(i,d) for i in range(d)]
    phi=sum(abs(s) for s in chars)
    total=minimum=maximum=0
    for c in chars:
        total+=c;minimum=min(minimum,total);maximum=max(maximum,total)
    assert total==0
    upprime=prime_range(y,2*y)
    low=low_count=gate=gate_count=0
    for p in upprime:
        if chars[p%d]==1:
            low+=S//p;low_count+=1
            if chars[(p*p-1)%d]>=0:
                gate+=S//p;gate_count+=1
    l,u=ap_harmonic(2*y,a,phi//2,phi)
    hlow=(F(low,S)+l,F(low+low_count,S)+u)
    hhigh=ap_harmonic(a,z,phi//2,phi)
    bmin,bmax=ap_harmonic(a,z//(2*y),phi//2,phi)
    cross_demo=(F(gate,S)*bmin,F(gate+gate_count,S)*bmax)
    jmax=int_root(d**5,16)
    _,pins=head_weights(jmax)
    rows={}
    st=max(2*d,3310);parity=lpfx(st)
    for name,bank in [('unweighted',{1:1}),('fully_pinned',pins)]:
        partials=[];heads=[];lam=[];small_chi=[];small_lam=[]
        for lo,hi in ((y,a),(a,z),(y,z)):
            head,v=signed_total(d,chars,maximum-minimum,lo,hi,bank,max(2*d,3310))
            heads.append(head);partials.append(v)
            h,j=finite_lambda(d,bank,st,lo,hi,jmax,parity)
            lam.append(h);small_lam.append(j)
            vfloor=int_root(d**11,8)
            jumps=[sum(b for k,b in bank.items() if t%k==0) for t in range(jmax+1)]
            sev=make_events(jumps,chars,lo,hi,vfloor,jmax)
            count=sum(c!=0 for c in jumps[2:])
            small_chi.append(head_envelope(sev,phi,F(count,S)*prime_log_mass_upper(vfloor,hi//2)))
        keys=set().union(*heads)
        assert all(heads[0].get(k,0)+heads[1].get(k,0)==heads[2].get(k,0) for k in keys)
        lower,upper,union=partials
        joined=min(lower+upper,union)
        rows[name]=dict(absolute_T_lower_upper=interval(F(0),lower)[1],
            absolute_T_upper_upper=interval(F(0),upper)[1],
            absolute_T_combined_upper=interval(F(0),joined)[1],
            absolute_T_direct_unsplit_upper=interval(F(0),union)[1],
            liouville_lower_upper_unsplit=[interval(*cell) for cell in lam],
            liouville_bisected_combined=interval(lam[0][0]+lam[1][0],lam[0][1]+lam[1][1]),
            short_liouville_lower_upper_unsplit=[interval(*cell) for cell in small_lam],
            absolute_short_chi_lower_upper_unsplit=[interval(F(0),bnd)[1] for bnd in small_chi],
            chi_liouville_separated_lower_upper_unsplit=[c<ld for c,(ld,_) in zip(partials,lam)],
            split_only_margin=interval(6-(lower+upper)/F(log_lo(d),S),F(6))[0],
            direct_only_margin=interval(6-union/F(log_lo(d),S),F(6))[0],
            lower_margin=interval(2-lower/F(log_lo(d),S),F(2))[0],
            upper_margin=interval(4-upper/F(log_lo(d),S),F(4))[0],
            total_margin=interval(6-joined/F(log_lo(d),S),F(6))[0])
    # Ordered lower split powers give 2h1² exactly for rank two.
    # The cross distinct pairs have at most h1*h2 mass. Distinct triples
    # have 8/6 times the ordered cube mass; repeats and cubes make the
    # correction 2/3 sum p^(-3). All eligible triple primes are lower.
    l1,u1=hlow;l2,u2=hhigh
    lowpx=interval(2*l1,2*u1)
    uppermin=2*l2+2*l1*l1+4*cross_demo[0]
    rank3=F(4,3)*u1**3+F(2,3)*u1/y**2
    uppermax=2*u2+2*u1*u1+4*u1*u2+rank3
    return dict(D=d,lower_h=interval(*hlow),upper_h=interval(*hhigh),
                primeEX_lower=lowpx,primeEX_upper=interval(uppermin,uppermax),
                one_plus_T_PX=interval(1+2*l1+uppermin,1+2*u1+uppermax),
                split_shifted_cross_rectangle=interval(*cross_demo),
                rectangle='D²<a≤2D², D⁴<b≤D⁸/(2D²), gate on a',
                windows=rows)

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--write',action='store_true')
    args=p.parse_args()
    rows=[large(d) for d in CONDUCTORS]
    result=dict(scale=DISPLAY,all_inert_PrimeEX=dict(lower=0,upper=0,unit_plus_total=1),cutoff='V=D^(11/8); split the integer product jp at A=D^4',
                full_small_cross={str(d):small_cross(d) for d in (7,11)},
                complete_small=[small(d) for d in (7,11)],rows=rows)
    for row in rows:
        for bank in row['windows'].values():
            assert all(bank['chi_liouville_separated_lower_upper_unsplit'])
            assert bank['split_only_margin']>bank['direct_only_margin']
    for row in result['complete_small']:
        for half in row['finite_T'].values():
            assert half['all_cofactors']['chi'][1] < half['all_cofactors']['liouville'][0]
        assert row['one_plus_T_PX'][0]>DISPLAY
    file=HERE/'receipt.json'
    if args.write:file.write_text(json.dumps(result,indent=2)+'\n')
    else:assert json.loads(file.read_text())==result
    print('Verified square-anchor identity and upper/lower character and orientation certificates.')
if __name__=='__main__':main()
