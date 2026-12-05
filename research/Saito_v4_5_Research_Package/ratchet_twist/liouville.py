"""Finite signed prime-staircase intervals and explicit Liouville tails."""
from collections import defaultdict
from fractions import Fraction as F
from common import S,ceildiv,log_lo,prime_log_mass_upper
from banks import int_root
from small import lpfx

def finite_lambda(d,bank,stop,lo,hi,j_short,parity):
    v=int_root(d**11,8)
    jumps=[0]*(stop+1)
    for h,b in bank.items():
        for j in range(h,stop+1,h):jumps[j]+=b
    big=defaultdict(int)
    short=defaultdict(int)
    active=0
    for j in range(2,stop+1):
        l,r=max(v,lo//j),hi//j
        if l>=r:continue
        c=-(1-2*parity[j])*jumps[j]*S//j
        big[l]+=c;big[r]-=c
        if j<=j_short:
            short[l]+=c;short[r]-=c
            active+=bool(jumps[j])
    def abel(events,terms):
        val=err=state=0
        for x in sorted(events):
            # Signed f, with the negative prime sign included in the events.
            diff=-events[x]
            state-=diff
            ln=log_lo(x)
            val+=diff*(ln+1)
            err+=abs(diff)*(1+ceildiv(S*S,2*ln))
        assert state==0
        rem=F(terms,S)*prime_log_mass_upper(v,hi//2)
        return F(val-err,S*S)-rem,F(val+err,S*S)+rem
    low,up=abel(big,stop-1)
    tail=F()
    for k,b in bank.items():
        t=stop//k
        assert t>1
        delta=F(99,1000) if t>=8918 else F(155,1000) if t>=3310 else F(79,100)
        tail+=2*F(abs(b),k)*delta*F(S,log_lo(t))
    tail*=prime_log_mass_upper(v,hi//(stop+1))
    return (low-tail,up+tail),abel(short,active)
