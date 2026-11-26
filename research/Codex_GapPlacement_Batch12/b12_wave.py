"""Finite growing-width schedules on physical A.7 promotion clips."""
from b12_common import *
from b11_fullwave import mask
from b8_t1 import primes,setup
from b8_exact_log import lb,ceiling,Q as LOG_DEN
from math import factorial,gcd,lcm
WIDTHS=(720,840,2310,5040)
LADDER={720:'6!',840:'7!/3!',2310:'11#',5040:'7!'}
MULT=(Fraction(1,2),Fraction(1),Fraction(2),Fraction(4),Fraction(8))
SCALES=[factorial(n)**2 for n in (6,7,8)]
LIMIT=2000
def log_width(x,c):
    a,b=lb(x);n=c.numerator;d=c.denominator*LOG_DEN**2
    low,hi=ceiling(n*a*a,d),ceiling(n*b*b,d)
    assert low==hi
    return hi
def crt(w,mode):
    offsets=[r for r in range(w) if gcd(r,w)==1]
    src=primes(100_000,mode,setup());ps=src[src>w][:len(offsets)]
    assert len(ps)==len(offsets)
    k,M=0,1;rows=[]
    for r,q0 in zip(offsets,ps,strict=True):
        q=int(q0); k+=M*((-r*pow(w,-1,q)-k)*pow(M,-1,q)%q);M*=q
        rows.append([r,q])
    k+=M
    assert all((k*w+r)%q==0 and q<k*w+r for r,q in rows)
    return dict(k=str(k),lo=str(k*w),modulus=str(M),rays=rows)
def solo(mode):
    span=lcm(*WIDTHS);end=10**9//span*span
    p=primes(isqrt(10**9),mode,setup())
    f=native('b12_waves').wave_solo;f.argtypes=[i64,i64,B,I];f.restype=None
    out=np.zeros((4,7),np.int64);out[:,[0,1,3,4]]=-1
    for start in range(0,end,span*24):
        stop=min(end,start+span*24);data=mask(start+1,stop-1,p,mode)
        f(start,len(data),data,out)
    # The terminal piece has a common left origin. A separate lane clips every width.
    d=mask(end+1,10**9-1,p,mode);pre=np.r_[0,np.cumsum(d,dtype=np.int64)]
    result=[]
    for w,r in zip(WIDTHS,out.tolist(),strict=True):
        for a in range(end,10**9-w+1,w):
            k=a-end;ct=int(pre[(k+w)//2]-pre[k//2])
            r[5]+=ct==0;r[6]+=1
            if ct<r[3]:r[3]=ct;r[4]=a
        construct=crt(w,mode)
        result.append(dict(width=w,label=LADDER[w],horizon=10**9,prefix_min=r[0],prefix_at=r[1],
            prefix_tiles=r[2],minimum=r[3],minimum_at=r[4],zero=r[5],tiles=r[6],crt=construct,
            obstruction_digits=len(construct['lo']),distinct_crt_primes=len(construct['rays'])))
    return result
def charts(A,E):
    H=(E-2)//24*24;lag=E-H;ext=A//2
    m=(max((H+3)//4,E-(3*H)//4),min(3*H//4,E-(H+3)//4)+1)
    e=(lag+25,min(ext-24,lag+ext-23))
    return m,e
def placement(A,w,family,alignment,carrier):
    anchor=A*A;first=anchor+1+(family-anchor-1)%12;step=12
    if alignment:
        g=gcd(12,w)
        phase=-int(w%2)
        if (family-phase)%g:return [],'incompatible_residue'
        first+=12*(((phase-first)//g)*pow(12//g,-1,w//g)%(w//g)) if w//g>1 else 0
        step=lcm(12,w)
        assert (first-phase)%w==0
    if carrier and ((27+w-1)//w)*w+w>A//2-24:return [],'no_full_tile'
    data=[]
    for j in range(12000):
        E=first+j*step;lo,hi=charts(A,E)[carrier]
        a=((lo+w-1)//w)*w
        for l in range(a,min(hi-w+1,a+w*(LIMIT-len(data))),w):
            data.append([E,l])
        if len(data)==LIMIT:return data,'full'
    return data,'scan_cap'
def color(minimum,maximum,p,mode):
    lo=minimum|1;hi=maximum if maximum%2 else maximum-1
    return lo,mask(lo,hi,p,mode)
def paired(A,E0,w,name,mode,p):
    result=[]
    f=native('b12_waves').wave_pairs
    f.argtypes=[i64,i64,B,B,i64,I,i64,I];f.restype=None
    for arm in (0,1):
        for align in (0,1):
            for family in range(0,12,2):
                tasks,status=placement(A,w,family,align,arm)
                common=dict(anchor=E0,width=w,schedule=name,carrier=('middle','extremis')[arm],
                            alignment=('reflected','both')[align],status=status,**rail(family))
                if not tasks:
                    result.append(dict(**common,tiles=0,empty=0,minimum=None));continue
                xy=np.asarray(tasks,np.int64);E,l=xy.T
                umin=int((E-l-w+1).min());umax=int((E-l).max())
                a0,L=color(int(l.min()),int(l.max())+w-1,p,mode)
                b0,U0=color(umin,umax,p,mode)
                assert max(int(E.max()),umax)<=int(p[-1]+20)**2
                data=np.zeros((len(E),7),np.int64)
                f(a0,b0,L,U0,w,xy,len(E),data)
                q=int(data[:,5].argmin());target,lower=tasks[q]
                # Owner partitions are retained at the minimizing tile.
                a=lower|1;b=(lower+w-1)|1
                if b>=lower+w:b-=2
                low=owners(a,b,mode);up=owners(target-b,target-a,mode)
                rec=dict(E=target,lo=lower,omc=data[q].tolist(),
                         owner_sha=[sig(memoryview(z)) for z in (*low[:3],*up[:3])])
                assert int((low[0]==0).sum())==rec['omc'][1] and int((up[0]==0).sum())==rec['omc'][2]
                result.append(dict(**common,tiles=len(tasks),empty=int((data[:,5]==0).sum()),
                    minimum=int(data[q,5]),minimizer=rec,totals=data.sum(axis=0).tolist(),target_end=int(E.max()),
                    result_sha=sig(data.astype('<i8').tobytes())))
    return result
def studies(mode):
    p=primes(isqrt(SCALES[-1]+100_000_000)+1,mode,setup());out=[];single=[]
    for N,X in zip((6,7,8),SCALES,strict=True):
        sched=[(LADDER[w],w) for w in WIDTHS]+[(str(c),log_width(X,c)) for c in MULT]
        for name,w in sched:
            a=(X+w-1)//w*w;k=np.arange(LIMIT+1,dtype=np.int64)*w+a
            lo,flag=color(a,int(k[-1])-1,p,mode)
            pref=np.r_[0,np.cumsum(flag,dtype=np.int64)]
            v=np.diff(pref[(k-lo+1)//2])
            q=int(v.argmin());single.append(dict(anchor=X,schedule=name,width=w,tiles=LIMIT,minimum=int(v[q]),
                empty=int((v==0).sum()),minimum_at=int(k[q]),sha=sig(v.astype('<i8').tobytes())))
            out.extend(paired(factorial(N),X,w,name,mode,p))
    return single,out
def run(mode):
    sweep=solo(mode);single,dual=studies(mode)
    return dict(single_global=sweep,single_strata=single,bilateral=dual)
def build():return run('native')
def audit(rows):
    assert run('audit')==rows
    return dict(soundness_violations=0,single_global_tiles=sum(r['tiles'] for r in rows['single_global']),
                single_strata_tiles=sum(r['tiles'] for r in rows['single_strata']),
                bilateral_tiles=sum(r['tiles'] for r in rows['bilateral']),
                owner_fixtures=sum(r['tiles']>0 for r in rows['bilateral']))

