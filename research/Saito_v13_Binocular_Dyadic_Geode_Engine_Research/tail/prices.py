"""Dyadic endpoint prices by repeated integer squaring."""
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
            lo=lo*lo//one;hi=-(-(hi*hi)//one);value*=2
            if lo>=2*one:
                value+=1;lo//=2;hi=-(-hi//2)
            else:
                if hi>=2*one:
                    # Exact integer fallback when outward intervals straddle 2.
                    value=((SLOTS+i)**BITS).bit_length()-1-(SLOTS.bit_length()-1)*BITS
                    break
        values.append(value)
    values.append(BITS)
    assert values[0]==0 and all(a<=b for a,b in zip(values,values[1:]))
    return values
