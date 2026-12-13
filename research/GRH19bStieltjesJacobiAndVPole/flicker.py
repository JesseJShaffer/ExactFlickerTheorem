"""Independent prime-power channel on the survey's integer scale."""
from fractions import Fraction as Q
from math import isqrt


def bPulse(q,base,r):
    return (base+r)//q-(base+r-1)//q


def extendBankLead(top):
    base=2
    bank=[2]
    while base<top:
        stop=min(base*base,top)
        frozen=[p for p in bank if p*p<=stop]
        for r in range(1,stop-base+1):
            x=base+r
            for q in frozen:
                if q*q>x:
                    bank.append(x)
                    break
                if bPulse(q,base,r):
                    break
            else:
                bank.append(x)
        base=stop
    return bank


def signed_channels(x):
    return (1,(0,1,0,-1)[x%4],(0,1,0,0,0,-1,0,-1,0,0,0,1)[x%12])


def binary_log_grid(x,u,ln2=None):
    shift=0 if ln2 is None else x.bit_length()-1
    m=x*u >> shift
    v=(m-u)*u//(m+u)
    ratio=v*v//u
    total=0
    for j in range(57):
        total+=v//(2*j+1)
        v=v*ratio//u
    return 2*total+shift*(ln2 or 0)


def spline(x,u):
    v=abs(x)
    if v>=u:
        w=max(2*u-v,0)
        return w*w*w//(6*u*u)
    return (4*u*u*u-v*v*(6*u-3*v))//(6*u*u)


def prime_channel(inputs):
    # Independent orientation by address, order, and the common chi residue.
    bank=extendBankLead(510510)
    assert len(bank)==42331
    assert bPulse(5,16,9)==1 and (16+9)//5==5 and 5 in bank and 25 not in bank
    channels={'zeta':(0,),'chi_-4':(1,),'chi_+12':(2,),
              'dedekind_Q_i':(0,1),'dedekind_Q_sqrt3':(0,2)}
    counts={}
    cells=0
    for h in (210,2310,30030,510510):
        u=1<<(116 if h==30030 else 96)
        log2=binary_log_grid(2,u)
        length=binary_log_grid(h,u,log2)
        widths={n:length//(2*n+2) for n in (6,8,10)}
        tables={n:[[0,0,0] for _ in range(2*n+1)] for n in widths}
        hits=0
        for p in bank:
            if p>h:
                break
            lp=binary_log_grid(p,u,log2)
            x,y=p,lp
            while x<=h:
                hits+=1
                chi=signed_channels(x)
                amp=2*lp*u//isqrt(x*u*u)
                for n,width in widths.items():
                    arg=y*u//width
                    slot=arg//u
                    for i in range(max(0,slot-1),min(slot+3,2*n+1)):
                        kernel=(spline(arg-i*u,u)+spline(arg+i*u,u))*width//(4*u)
                        for j,phase in enumerate(chi):
                            tables[n][i][j]+=phase*(amp*kernel//u)
                x*=p
                y+=lp
        counts[str(h)]=hits
        for n,table in tables.items():
            for kind,cols in channels.items():
                row=inputs[f'{h}/{n}/{kind}']
                for i in range(n):
                    for j in range(n):
                        pulse=sum(table[abs(i-j)][a]+table[i+j+2][a] for a in cols)
                        recorded=row['arch'][i][j]-row['raw'][i][j]-100*int(i==j)
                        # The two recorded cells each have one half-unit of nearest rounding.
                        assert abs(recorded*u-pulse*1000000000)<=u
                        cells+=1
    assert cells==4000
    return dict(bank=len(bank),powers_by_H=counts,cell_checks=cells,
                address=dict(base=16,slot=9,x=25,q=5,cofactor=5,remainder=0,pulse=1,
                             characters=signed_channels(25)),
                projection='two rounded inputs, total one grid unit, exact inequality')
