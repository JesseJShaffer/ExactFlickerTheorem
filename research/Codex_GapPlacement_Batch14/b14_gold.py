"""Disjoint cubic owner debits, lifted CRT veto and polygonal PA-PA routing."""
from b14_common import *
from math import factorial,prod
from b10_t3 import product,omc

MODULI=(4620,60060,720,900,840)
ORDERS=(3,5,7,11,13,19)
def hist(v):
    u,c=np.unique(v,return_counts=True)
    return [[int(x),int(n)] for x,n in zip(u,c)]
def upper_bank(A,width,z,mode):
    lo=A-width+1;n=width//2
    if mode=='audit':
        l,g,raw,truth=owners(lo,A-1,mode)
        rough=((l==0)|(l>z)).astype(np.uint8);sem=(l>z).astype(np.uint8)
        take=l>z;coords=lo+2*np.flatnonzero(take)
        assert np.all(l[take].astype(np.int64)*g[take]==coords) and np.all(l[take]<=g[take])
        return rough,sem,truth,hist(l[take]),hist(g[take])
    src=primes(A//(z+1),mode)
    rough=np.ones(n,np.uint8);fn=native('b12_veto').rough_bank
    fn.argtypes=[U,i64,i64,i64,i64,B];fn.restype=None
    fn(src,len(src),lo,n,z,rough)
    sem=np.zeros(n,np.uint8);once=[];other=[]
    for p0 in src[(src>z)&(src<=isqrt(A))]:
        p=int(p0);l,h=src.searchsorted([max(p,(lo+p-1)//p),(A-1)//p+1])
        q=src[l:h];i=(p*q.astype(np.int64)-lo)//2
        assert not sem[i].any() and rough[i].all()
        sem[i]=1
        if len(q):once.append([p,len(q)]);other.append(q)
    return rough,sem,rough-sem,once,hist(np.concatenate(other))

def exact_ratio(f,u,ids):
    f=f[ids].astype(np.int64);u=u[ids].astype(np.int64)
    assert np.all(f>u)
    pick=u>0
    if not np.any(pick):return 'infinite'
    f=f[pick];u=u[pick]
    keys=(f*(1<<32))//u
    m=int(keys.min())
    return str(min(Fraction(int(x),int(y)) for x,y in zip(f[keys==m],u[keys==m])))

def lifted_capacities(A,width,sem,U0,mode):
    lo=A-width+1;points=lo+2*np.flatnonzero(sem)
    out=[];lag=A+2*np.arange(len(U0),dtype=np.int64)
    for M in MODULI:
        wheel=[p for p in (3,5,7,11,13) if M%p==0]
        period=prod(wheel);freq=np.bincount(points%period,minlength=period)
        if mode=='native':
            cap=freq.copy();idx=np.arange(period)
            for p in wheel:
                d=period//p
                fib=np.bincount(idx%d,weights=None,minlength=d)
                assert np.all(fib==p)
                cap=cap.reshape(p,d).sum(axis=0)[idx%d]-cap
        else:
            cap=np.zeros(period,np.int64)
            for bit in range(1<<len(wheel)):
                div=prod(p for i,p in enumerate(wheel) if bit>>i&1)
                grouped=freq.reshape(period//div,div).sum(axis=0)
                cap+=(-1)**bit.bit_count()*grouped[np.arange(period)%div]
        assert np.all(cap>=0)
        phase=np.arange(0,M,2)
        ex=np.zeros(len(lag),np.int64)
        for p in wheel:
            possible=(lag[:p]-p-lo)//2
            valid=(possible>=0)&(possible<len(sem))
            indices=np.flatnonzero(valid)
            ex[indices]+=sem[possible[indices]]
        v=cap[lag%period]+ex
        assert np.all(U0<=v)
        rails=[]
        for j in range(0,12,2):
            keep=lag%12==j
            for t in ('all','resonant','nonresonant'):
                prime=wheel[-1]
                sel=keep if t=='all' else keep&((lag%prime==0)==(t=='resonant'))
                n=int(sel.sum());c=int(v[sel].sum());u=int(U0[sel].sum())
                rails.append(dict(**rail(j),resonance=t,prime=prime,lags=n,capacity=c,
                                  debit=u,excess=c-u,cap_over_debit=ratio(c,u)))
        out.append(dict(M=M,period=period,wheel=wheel,phase_sha=sig(cap[phase%period].astype('<i8').tobytes()),
                        raw_total_per_even_period=int(cap[phase%period].sum()),
                        self_headers=int(ex.sum()),rails=rails))
    return out

def full(N,old,mode,species_audit=None):
    A=factorial(N);width=A//12;z=root(A,3);n=width//2+1
    assert (z+1)**3>A
    rough,sem,upper,lp,gp=upper_bank(A,width,z,mode)
    assert np.array_equal(rough,sem+upper)
    donor=np.zeros(width,np.uint8);p=primes(2*width-1,mode);donor[(p[p>2]-1)//2]=1
    F=product(donor,rough,n);U0=product(donor,sem,n)
    W0=F-U0
    # Uncancelled lower χ4, with the reflected upper sign stored via E mod 4.
    pos=donor.copy();pos[1::2]=0
    wp=product(pos,upper,n);ch=2*wp.astype(np.int32)-W0
    pref=np.r_[np.uint32(0),donor.cumsum(dtype=np.uint32)]
    lower=pref[n-1:n-1+n]-pref[:n];up=int(upper.sum())
    sha=[sig(v.astype('<i4').tobytes()) for v in (lower,W0,ch,F)]
    assert sha==old['all_even_sha'] and np.all(F>=U0) and np.all(np.abs(ch)<=W0)
    if mode=='audit':assert np.array_equal(product(donor,upper,n),W0)
    assert sum(k for p,k in lp)==sum(k for p,k in gp)==int(sem.sum())
    sq_debit=None
    if species_audit is not None:
        lo=A-width+1
        square=np.zeros_like(sem)
        roots=p[(p>=isqrt(lo-1)+1)&(p<=isqrt(A-1))].astype(np.int64)
        ix=(roots*roots-lo)//2;square[ix]=1
        assert np.all(square<=sem)
        sq_debit=product(donor,square,n)
        assert np.all(sq_debit<=U0)
        # For these banks all square upper entries are coprime to 6.
        # Remove the lower PA self-header 3 from the paired-unit SQ-A debit.
        exc=np.zeros(n,np.uint8)
        for j in range(2):
            y=A+2*j-3
            if lo<=y<A:exc[j]=square[(y-lo)//2]
        sq_unit=sq_debit-exc
        assert not sq_unit[2::6].any() and not sq_unit[5::6].any()
    charts=[]
    for j in range(6):
        indices=np.arange(j,n,6)
        for typ in ('all','11R','11N','11R13R'):
            if typ=='all':ii=indices
            elif typ=='11R':ii=indices[(A+2*indices)%11==0]
            elif typ=='11N':ii=indices[(A+2*indices)%11!=0]
            else:ii=indices[(A+2*indices)%143==0]
            l=len(ii);assert l
            ww=int(W0[ii].sum());chi=int(ch[ii].sum());pL=int(lower[ii].sum())
            assert abs(chi)<=ww and (ww+chi)%2==0
            if sq_debit is not None:
                q=int(sq_debit[ii].sum());q_unit=int(sq_unit[ii].sum())
                species_audit.append(dict(N=N,**rail((A+2*j)%12),class_name=typ,
                    U_P2=int(U0[ii].sum())-q,U_SQA=q,U_SQA_paired_units=q_unit))
            charts.append(dict(**rail((A+2*j)%12),class_name=typ,lags=l,W_min=int(W0[ii].min()),
                passes=int((F[ii]>U0[ii]).sum()),debit_ratio=exact_ratio(F,U0,ii),
                F=int(F[ii].sum()),U=int(U0[ii].sum()),omc=omc((n-1)*l,pL,up*l,ww,chi),
                chiral=[(ww+chi)//2,(ww-chi)//2]))
    return dict(N=N,A=A,lags=n,width=width,z=z,LPF=lp,GPF=gp,SHA=sha,rails=charts,
                lifted=lifted_capacities(A,width,sem,U0,mode))

def rectangle(lo,hi,mode):
    lp,gp,raw,truth=owners(lo,hi,mode)
    return lp,gp,raw,lp==0 if mode=='native' else truth.astype(bool)
def route(coords,E,lower,upper,rough,sem,p):
    d=p-2;v=E-coords
    quotient=(v-1)//d;offset=(coords-1)//2
    selected=((v-1)%d==0)&(quotient>=offset)
    b=quotient[selected]-offset[selected];L=coords[selected];take=v[selected]
    # Use arbitrary-precision integers for the polygonal differences.
    for b0,l0,u0 in zip(b.tolist(),L.tolist(),take.tolist(),strict=True):
        assert d*(b0+(l0-1)//2)==u0-1
        a=b0+l0
        assert (a+d*a*(a-1)//2)-(b0+d*b0*(b0-1)//2)==l0*u0
    p0=selected&lower
    F=int((p0&rough).sum());D0=int((p0&sem).sum());win=p0&upper
    W0=int(win.sum());assert W0==F-D0
    literal=E-p
    base=(literal-1)//d-(p-1)//2
    literal_valid=(literal-1)%d==0 and base>=0
    if literal_valid:assert d*(base+(p-1)//2)==literal-1
    chi=int(np.where(coords[win]%4==1,1,-1).sum())
    return dict(p=p,F=F,U=D0,W=W0,Om=omc(int(selected.sum()),p0.sum(),(selected&upper).sum(),W0,chi),
                debit_ratio=ratio(F,D0),literal_chord=[p,literal,int(base)] if literal_valid else None,
                first_PA_PA=next(iter(coords[win].tolist()),None))

def veto(E,M,points,mode):
    ps=[p for p in (3,5,7,11,13) if M%p==0]
    if mode=='native':
        keep=np.ones(len(points),bool)
        for p in ps:keep&=(E-points)%p!=0
        R=int(keep.sum())
    else:
        R=0
        for mask in range(1<<len(ps)):
            ds=[p for j,p in enumerate(ps) if mask>>j&1]
            R+=(-1)**len(ds)*int(((E-points)%prod(ds)==0).sum())
    exc=[p for p in ps if np.any(points==E-p)]
    assert all(p not in exc and not np.any(points%p==0) for p in ps if E%p==0)
    return dict(modulus=M,raw=R,donor_self=exc,cap=R+len(exc),veto_primes=ps,resonant=[p for p in ps if E%p==0])

def is_square(x):
    if not len(x):return np.empty(0,bool)
    # Integer roots via bounded exact square enumeration on the clipped interval.
    h=isqrt(int(x.max()));l=isqrt(int(x.min())-1)+1
    r=np.arange(l,h+1,dtype=np.int64)
    return np.isin(x,r*r)
def fixtures(N,mode,species_audit=None):
    A=factorial(N);out=[]
    # W0 / W1 on either side of the bisected handoff. Pin a single upper wave.
    for chart,anchor in (('W0-W0',A),('W0-W1',3*A//2+12),('Extremis-W0',A)):
        for M in MODULI:
            if chart=='Extremis-W0':Lclip,Uclip=3,(M-1)|1
            else:
                # Upper coset address is the same residue r on both waves.
                ruler=(A//4)//2*2+(A if chart=='W0-W1' else 0)
                upper_start=ruler+1;upper_end=ruler+M-1
            for s in range(0,12,2):
                E=anchor+s
                if chart=='Extremis-W0':lowlo,lowhi=Lclip,Uclip;ul,uh=E-lowhi,E-lowlo
                else:ul,uh=upper_start,upper_end;lowlo,lowhi=max(3,E-uh),E-ul
                z=root(max(uh,lowhi),3)
                assert lowlo>=3
                if chart!='Extremis-W0':
                    assert lowhi//A==0 and ul//A==uh//A==int(chart=='W0-W1')
                p,q,raw,high=rectangle(ul,uh,mode)
                l,g,_,low=rectangle(lowlo,lowhi,mode)
                a=lowlo+2*np.arange(len(low),dtype=np.int64);x=E-a
                high=high[::-1];p=p[::-1];q=q[::-1]
                assert len(high)==len(low)
                sem=p>z;rough=sem|high;W0=low&high
                F=int((low&rough).sum());U0=int((low&sem).sum())
                assert (z+1)**3>uh and np.all(p[sem].astype(np.int64)*q[sem]==x[sem])
                assert int(W0.sum())+U0==F
                chi=int(np.where(a[W0]%4==1,1,-1).sum())
                om=omc(len(a),low.sum(),high.sum(),W0.sum(),chi)
                paired_squares=is_square(x)|is_square(a)
                R1=(a%3!=0)&(x%3!=0)
                sq=int((paired_squares&R1).sum())
                channels={}
                for r,s0 in ((5,7),(7,11),(7,7)):
                    mask=(a%12==r)&(x%12==s0)
                    channels[f'{r}/{s0}']=int((paired_squares&mask).sum())
                if E%12 in (4,10):assert sq==0
                assert not channels['5/7'] and not channels['7/11'] and not channels['7/7']
                misses=low&~high;lpf=hist(p[misses]);gpf=hist(q[misses])
                assert sum(v for _,v in lpf)==sum(v for _,v in gpf)==om[3]
                rays=veto(E,M,x[sem],mode)
                if species_audit is not None:
                    sq_sem=low&sem&(p==q)
                    R1_sq=int((sq_sem&R1).sum());sq_num=int(sq_sem.sum())
                    species_audit.append(dict(N=N,E=E,chart=chart,anchor=M,**rail(E%12),
                        U_P2=U0-sq_num,U_SQA=sq_num,U_SQA_paired_units=R1_sq))
                assert U0<=rays['cap']
                polygon_donor='lower_chart'
                pc,pl,pu,pr,ps=a,low,high,rough,sem
                if 2*lowlo>E:
                    # A.7's lower chart can be the larger physical coordinate.
                    # Polygon L is the numerically smaller endpoint.
                    polygon_donor='upper_chart'
                    pc,pl,pu=x,high,low
                    ps=l>z;pr=ps|low
                    assert np.all(l[ps].astype(np.int64)*g[ps]==a[ps])
                assert np.all(2*pc<=E)
                out.append(dict(N=N,E=E,chart=chart,anchor=M,lower=[lowlo,lowhi],upper=[ul,uh],
                    z=z,upper_wave=ul//A,upper_residues=[ul%A,uh%A],**rail(E%12),F=F,U=U0,W=int(W0.sum()),omc=om,
                    paired_chi4_product=(1 if E%4==2 else -1)*int(W0.sum()),
                    square_R1=sq,square_channels=channels,LPF=lpf,GPF=gpf,raw_strikes=int(raw.sum()),
                    veto=rays,polygon_donor=polygon_donor,polygon=[route(pc,E,pl,pu,pr,ps,p0) for p0 in ORDERS]))
    return out
def run(mode,species_audit=None):
    source=checked(B10,'t3');old=[r for r in checked(B13,'t4')['slides'] if r['modulus']==4620]
    slides=[];clips=[]
    for N,b,c in zip((10,11,12),source['slides'],old,strict=True):
        row=full(N,b,mode,species_audit);row['B13_CRT_safety']=c['safety'];slides.append(row)
        tests=fixtures(N,mode,species_audit)
        phases={(t['chart'],t['anchor'],t['family']):t for t in tests}
        for u in tests:
            if u['chart']=='W0-W1':
                old=phases['W0-W0',u['anchor'],u['family']]
                assert u['upper_residues']==old['upper_residues']
                assert all(v-o==factorial(N) for o,v in zip(old['upper'],u['upper']))
        clips.extend(tests)
        print('Goldbach',mode,N,flush=True)
    return dict(slides=slides,fixtures=clips)
def build():return run('native')
def audit(rows):
    species_audit=[]
    assert run('audit',species_audit)==rows
    return dict(soundness_violations=0,slides=sum(r['lags'] for r in rows['slides']),
        fixtures=len(rows['fixtures']),species_debits=species_audit,polygon_rows=sum(len(r['polygon']) for r in rows['fixtures']))

