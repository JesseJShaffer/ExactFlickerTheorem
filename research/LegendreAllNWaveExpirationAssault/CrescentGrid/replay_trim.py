"""Two odd-power cuts and cubic coordinate spacing on aligned quotient hits."""
from collections import Counter
from hashlib import sha256
from math import isqrt
import json
from replay_crescent import cube_root, frozen, pulse
from replay_powers import sweep, rungs


def triangle(n):
    return n*(n-1)//2


def pair(m,k):
    ab=2*triangle(m+1)
    u,v=1,0
    for i in range(k):
        u,v=(1+ab)*u+ab*v,u+ab*v
    return u,v


def steps(m,k):
    t=triangle(m+1)
    u,v=pair(m,k)
    return u+4*t*v,(2*m+1)*v


def check_layers(ops):
    for m in range(301):
        for k in range(17):
            odd,even=steps(m,k)
            assert odd+m**(2*k+1)==(m+1)**(2*k+1)
            assert even+m**(2*k)==(m+1)**(2*k)
            ops["trim_power_steps"]+=1
    for A in range(61):
        for B in range(A+1):
            assert 3*A**5+5*B**3+2*A==60*sum(triangle(m+1)**2 for m in range(B,A))+3*B**5+5*A**3+2*B
            for k in range(5):
                odd,even=zip(*(steps(m,k) for m in range(B,A))) if B<A else ([],[])
                assert sum(odd)+B**(2*k+1)==A**(2*k+1)
                assert sum(even)+B**(2*k)==A**(2*k)
                ops["trim_power_layers"]+=1
            ops["trim_sixty"]+=1


def geometry(n,ops):
    L=n*n;U=L+2*n
    z=cube_root(U); b=cube_root(n)
    src=frozen(n)
    forbidden=set()
    bank={}
    for p in src:
        if p>z: break
        for v in range(L//p+1,U//p+1):
            x=v*p
            if p<=b:
                forbidden.add(x)
                continue
            w=p
            for _ in range(U.bit_length()):
                if not pulse(w*p,x): break
                w*=p
            bank[x]=bank.get(x,1)*w
    raw={}
    net=set()
    prime_labels=set(src)
    for d in range(1,n+1,2):
        for v in range(L//d+1,U//d+1):
            if pulse(2,v): continue
            M=(v+d)//2;y=M-d
            x=d*v
            assert n<M and M==1+isqrt(L+y*y) and M*M-y*y==x
            C=M*M+M*y+y*y
            F=M**4+M**3*y+M*M*y*y+M*y**3+y**4
            assert y>0 and y not in raw
            assert M**3-y**3==d*C and M**5-y**5==d*F and F+M*y*v*v==C*C
            if n<=60:
                assert sum(steps(m,1)[0] for m in range(y,M))==d*C
                assert sum(steps(m,2)[0] for m in range(y,M))==d*F
            raw[y]=(C,d,x,M)
            if d<=z or x in forbidden or isqrt(d)**2==d: continue
            if bank.get(x,1)>z and d in prime_labels: continue
            net.add(y)
            ops["contact_cube_bounds"]+=1
    pitch=2*n+(10 if n%2 else 14)
    keys=sorted(raw)
    gaps=[]
    for a,b1 in zip(keys,keys[1:]):
        C,d,x,M=raw[a]
        gap=raw[b1][0]-C
        assert gap>=2*M+4*a+4>=pitch
        gaps.append(gap)
        ops["cube_local_spacing"]+=1
    assert min(gaps)==pitch
    bins=Counter()
    for y in net:
        slot=raw[y][0]//pitch
        bins[slot]+=1
    assert max(bins.values(),default=0)<=1
    rays=[y for y in keys if raw[y][3]==n+1]
    lim=isqrt(2*n)
    assert len(rays)==(lim+int(n%2))//2
    lo=raw[rays[0]][0];hi=raw[rays[-1]][0]
    cap=1+(hi-lo)//pitch
    assert len(rays)<=cap
    assert all(raw[y][0] not in range(lo,hi+1) or y in rays for y in keys if y<=lim+2)
    ops["cube_contact_packing"]+=1
    return dict(n=n,full=len(raw),net=len(net),gap=min(gaps),raw_radius_cap=lim,tip_cap=cap,
                odd_tip=len(rays),net_tip=len(net.intersection(rays)),
                global_capacity=1+(raw[keys[-1]][0]-raw[keys[0]][0])//pitch,
                net_capacity=1+(raw[max(net)][0]-raw[min(net)][0])//pitch if net else 0)


def tips(ops):
    stream=sweep()
    values=[]
    for line in stream.splitlines():
        n,z,j,b,A,P,extra,_,_,_,_,_,_,_,_,_,mask,*_=map(int,line.split())
        if j!=3: continue
        U=n*n+2*n
        src=frozen(z)
        assert z==cube_root(U) and rungs(U,b)<=2
        f=1
        for t in range(2,z+2):
            if t**5>U: break
            f=t
        gone=single=0
        for k,a in ((1,z),(2,f)):
            x=sum(steps(m,k)[0] for m in range(a))
            assert x==a**(2*k+1)<=U<(a+1)**(2*k+1)
            if n*n<x and all(not pulse(p,x) for p in src if p<=b):
                gone+=1
                single+=int(a in src)
                assert any(pulse(p*p,x) for p in src)
        assert single==extra and extra<=gone<=min(2,A-mask)
        ops["two_tip_prime_read"]+=A-gone
        values.append(dict(n=n,screened=A,removed=gone,single=extra,broad=A-mask,primes=P))
    return dict(sweep_sha256=sha256(stream).hexdigest(),cases=len(values),
                totals={k:sum(t[k] for t in values) for k in values[0] if k!="n"},
                cuts=[t for t in values if t['removed'] or t['n'] in (568,510510,2000000)])


def main():
    ops=Counter()
    check_layers(ops)
    data=[geometry(n,ops) for n in [*range(30,501),568,1326,2310,10000,30030,100003]]
    return dict(tips=tips(ops),all_checks_ok=True,native_operator_receipts=ops,
            geometry=data,first_layer_improvement=sum(t['tip_cap']<t['raw_radius_cap'] for t in data),
            equal_to_odd_rows=sum(t['tip_cap']==t['odd_tip'] for t in data))


if __name__=="__main__":
    assert __debug__
    print(json.dumps(main(),sort_keys=True,separators=(",",":")))
