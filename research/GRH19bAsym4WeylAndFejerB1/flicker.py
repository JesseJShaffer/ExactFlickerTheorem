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
        if not v:
            break
        total+=v//(2*j+1)
        v=v*ratio//u
    return 2*total+shift*(ln2 or 0)


def spline(x,u):
    v=abs(x)
    if v>=u:
        w=max(2*u-v,0)
        return w*w*w//(6*u*u)
    return (4*u*u*u-v*v*(6*u-3*v))//(6*u*u)


def last_extension(M,T):
    """#171, disjoint ownership assigned at first firing in the new wave."""
    assert 2<=M<=T<(M+1)*(M+1)
    head=extendBankLead(M)
    marked=bytearray(T-M)
    counts=[]
    for p in head:
        if p*p>T:
            break
        quot=max(p,M//p+1)
        first=p*quot-M
        if first>T-M:
            continue
        assert bPulse(p,M,first) and (M+first)//p==quot
        count=0
        for slot in range(first,T-M+1,p):
            if marked[slot-1]==0:
                count+=1
                marked[slot-1]=1
        counts.append(count)
    bank=head+[M+1+i for i,v in enumerate(marked) if not v]
    assert len(bank)-len(head)+sum(counts)==T-M
    return bank,len(head),sum(counts)

def hat(x,u):
    return max(0,u-abs(x))

def prime_channel(inputs):
    H=9699690
    # Deliberately use a different frozen horizon and a slow log recurrence.
    M=isqrt(H)
    bank,sources,shadow=last_extension(M,H)
    assert bPulse(5,16,9)==1 and (16+9)//5==5 and 5 in bank and 25 not in bank
    channels={'zeta':(0,),'chi_-4':(1,),'chi_+12':(2,),
              'dedekind_Q_i':(0,1),'dedekind_Q_sqrt3':(0,2)}
    u=1<<96
    log2=binary_log_grid(2,u)
    length=binary_log_grid(H,u,log2)
    tables={n:[[0,0,0] for _ in range(21)] for n in (1,3)}
    widths=[(length//21,1,hat,tables[1]),(length//22,2,spline,tables[3])]
    hits=cells=0
    for p in bank:
        lp=binary_log_grid(p,u,log2)
        x,y=p,lp
        while x<=H:
            hits+=1
            chi=signed_channels(x)
            amp=2*lp*u//isqrt(x*u*u)
            for width,s,bfn,arr in widths:
                arg=y*u//width
                slot=arg//u
                for i in range(max(0,slot+1-s),min(slot+s+1,21)):
                    kernel=(bfn(arg-i*u,u)+bfn(arg+i*u,u))*width//(4*u)
                    val=amp*kernel//u
                    for j,phase in enumerate(chi):
                        arr[i][j]+=phase*val
            x*=p
            y+=lp
    top=0
    for n,table in tables.items():
        for kind,cols in channels.items():
            row=inputs[f'{kind}_{n}']
            for i in range(10):
                for j in range(10):
                    pulse=sum(table[abs(i-j)][a]+table[i+j+2][a] for a in cols)
                    recorded=row['arch'][i][j]-row['raw'][i][j]-100*int(i==j and n==3)
                    top=max(top,abs(recorded*u-pulse*1000000000))
                    assert top<=u
                    cells+=1
    assert cells==1000
    return dict(bank=len(bank),powers=hits,cell_checks=cells,head_horizon=M,
        frozen_sources=sources,placed_first_owner_count=shadow,largest_delta_ticks=top,
        denominator=u,example=dict(tile=1,anchor=16,slot=9,x=25,q=5,cofactor=5,remainder=0,
        pulse=bPulse(5,16,9),characters=signed_channels(25),order=2),
        projection='Arch and full cells each nearest rounded. One unit total test on fresh P_H.')
