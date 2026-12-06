"""Outward rational mantissa and exact square-root helpers."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
S=10**7
O=10**6
W=(-2,-1,1,2,1,-1)
def ceil(a,b): return -(-a//b)

def table():
    # Rational atanh series for the dyadic mantissa 1+i/1024.
    b=[]
    for i in range(1025):
        u=F(i,2048+i)
        total=sum((2*u**k/k for k in range(1,36,2)),F(0))
        err=2*u**37/(37*(1-u*u))
        low=int(total*S)
        assert int((total+err)*S)==low
        b.append((low-1,low+2))
    return b


BITS=1<<20
SLOTS=1<<16
def bit_table():
    """For each endpoint A, find the integer v with 2^v <= A^BITS < 2^(v+1).
    A=(SLOTS+i)/SLOTS. Interval squaring produces each bit by pure integer order.
    """
    one=1<<112;values=[]
    for i in range(SLOTS):
        lo=hi=one+i*(one//SLOTS);value=0
        for _ in range(BITS.bit_length()-1):
            lo=lo*lo//one;hi=ceil(hi*hi,one);value*=2
            if lo>=2*one:
                value+=1;lo//=2;hi=ceil(hi,2)
            else:
                if hi>=2*one:
                    # Exact integer fallback when outward intervals straddle 2.
                    value=((SLOTS+i)**BITS).bit_length()-1-(SLOTS.bit_length()-1)*BITS
                    break
        values.append(value)
    values.append(BITS)
    assert values[0]==0 and all(a<=b for a,b in zip(values,values[1:]))
    return values
