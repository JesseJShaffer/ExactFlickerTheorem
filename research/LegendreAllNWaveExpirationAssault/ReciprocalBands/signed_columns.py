"""Test same-address cofactor sums, unlabelled integer columns, and joint energy."""
from collections import Counter, defaultdict
from math import isqrt
from signed_shell import frozen, pulse, cube_root, floor_root, collect, registers

def head_data(n,focus=False):
    L=n*n
    U=L+2*n
    z=cube_root(U)
    r=cube_root(n)
    a=floor_root(U,5)
    ps=frozen(n)
    heads=sorted(set([r,a,floor_root(n*n*n*n,9),isqrt(n)]))
    cap=[n]
    for k in [11,10,9]:
        X=1
        for _ in range(k):
            X*=n
        cap.append(floor_root(X,12))
    cap.append(z)
    cap.reverse()
    for y in heads:
        assert n<(y+1)*(z+1) and z<(y+1)*(y+1)
    upper_labels=set(p for p in ps if z<p)
    grids={y:defaultdict(int) for y in heads}
    slots={y:Counter() for y in heads}
    claims={y:Counter() for y in heads}
    addressed={}
    # F22 reads, then transpose the same pairs without a primality test on d.
    for x,u,f in collect(n,ps,pulse):
        if min(f)<=r:
            continue
        ds={1}
        for p,e in f.items():
            for _ in range(e):
                ds.update([p*d for d in ds if d*p<=n])
        small=[d for d in ds if 1<d<=z]
        assert all(q in f for q in small)
        big=[d for d in ds if z<d]
        steps=[]
        for d in big:
            v=x//d
            assert n<v and L//d<v<=U//d
            count=0
            for q in small:
                a0,w=divmod(U,d)
                e,s=divmod(a0,q)
                assert w+s*d+e*q*d==U
                if pulse(q,v):
                    count+=1
                    assert x==q*d*(v//q)
            steps.append((d,1-count))
        for y in heads:
            if min(f)<=y:continue
            c=claims[y]
            s=len(small)
            c['A']+=1
            c['lower']+=s
            c['supply']+=1-s
            c['prime']+=int(x==min(f))
            T=sum(d in upper_labels for d in big)
            assert sum(v for d,v in steps if d in upper_labels)==T*(1-s)
            c['raw_upper']+=T
            c['paid']+=max(s-1,0)*int(T==0)
            c['true_net']+=T*(1-s)
            c['integer_net']+=sum(v for _,v in steps)
            diff=1-s-sum(v for _,v in steps)-int(x==min(f))
            if diff>0:
                c['wrong']+=1
                c['over']+=diff
                assert U>=(y+1)*(y+1)*(y+1)*(y+1)*(y+1)
                if 'counterexample' not in addressed:
                    addressed['counterexample']=(x,sorted(f.items()),steps,registers(f))
            for d,value in steps:
                grids[y][d]+=value
                slots[y][d]+=1
            if steps and 'cancel' not in addressed and s>=2 and T>0:
                addressed['cancel']=(x,sorted(f.items()),steps,registers(f))
    # Independent stage access through small pulses on d and u on representative axes.
    checks=0
    for y in heads:
        for d in range(z+1,n+1):
            if not focus and (d%257 and d not in cap):continue
            if any(pulse(p,d) for p in ps if p<=y):
                assert not slots[y][d]
                continue
            g=0
            occupied=0
            for u in range(L//d+1,U//d+1):
                if all(not pulse(p,u) for p in ps if p<=y):
                    g+=1-sum(pulse(q,u) for q in range(y+1,z+1))
                    occupied+=1
            assert (g,occupied)==(grids[y].get(d,0),slots[y][d])
            checks+=1
    for y in heads:
        c=claims[y]
        assert c['supply']-c['true_net']+c['paid']==c['prime']
        integral=Counter()
        cost=Counter()
        energy=Counter()
        for d,g in grids[y].items():
            j=next(k+9 for k in range(4) if cap[k]<d<=cap[k+1])
            m=slots[y][d]
            assert m>0
            integral[j]+=g
            cost[j]+=max(0,g)
            # Positive signed-mass CS with occupancy weights. Integer rounding upward.
            if g>0:
                energy['live'+str(j)]+=m
                energy['sq'+str(j)]+=(g*g*65536+m-1)//m
        assert sum(integral.values())==c['integer_net']
        def up(a):
            return (isqrt(a)+256)//256 if a else 0
        c['blind_positive']=sum(cost.values())
        c['cs_band']=sum(up(energy['live'+str(j)]*energy['sq'+str(j)]) for j in cost)
        c['cs_global']=up(sum(energy['live'+str(j)] for j in cost)*sum(energy['sq'+str(j)] for j in cost))
        assert c['true_net']<=c['blind_positive']<=c['cs_band']
        c['integer_margin']=c['supply']-c['integer_net']
        c['cs_margin']=c['supply']-c['cs_band']
        c['coupled_margin']=c['supply']-c['blind_positive']
        c['independent_floor']=c['supply']-sum(slots[y].values())
    return dict(n=n,heads=claims,z=z,brackets=cap,checks=checks,examples=addressed)

if __name__=='__main__':
    import json
    for n in [210,2310,10007,30030,100003,510510]:
        print(json.dumps(head_data(n,n<=2310),sort_keys=True),flush=True)
