"""H1 quotient support and exact #067 ownership on the lower cofactor carrier."""
from b14_common import *
from b13_residue import source,terminal,unpack_band,layouts
from b12_quantile import moment_floor
from b8_t1 import plan,SCALES
from math import gcd

SPECIES=('UNIT','P_A','P_B','SQ_A','SQ_B','SQ_SQ','C_A','SQ_A_C_A','SQ_B_C_A','C_C','P_SQ','P_C','SQ_C','P_SQ_C')
@functools.lru_cache(None)
def factor_table(horizon,mode):
    p=primes(isqrt(horizon),mode)
    field=np.zeros(horizon+1,np.uint32)
    for q0 in p if mode=='native' else p[::-1]:
        q=int(q0);v=field[q*q::q]
        if mode=='native':v[v==0]=q
        else:v[:]=q
    return field,p
def species(x,table):
    n=x.copy();lp=np.zeros(len(x),np.uint32);gp=lp.copy()
    k=np.zeros(len(x),np.int8);j=k.copy();j0=k.copy();cube=k.copy();shared=k.copy();B0=k.copy();omega=k.copy()
    while np.any(n>1):
        alive=n>1;p=np.where(alive,np.where(table[n]>0,table[n],n),1)
        lp=np.where((lp==0)&alive,p,lp);gp=np.where(alive,p,gp)
        exp=np.zeros(len(n),np.int8);f=alive.copy()
        while np.any(f):
            n[f]//=p[f];exp[f]+=1;f=alive&(n%p==0)&(n>1)
        k+=exp==1
        j+=(exp>=2)&(exp!=3)
        j0+=(exp>=2)&(exp%2==0)
        cube+=(exp>=3)&(exp%2==1)
        shared+=(exp>=5)&(exp%2==1)
        B0+=exp//2-((exp>=3)&(exp%2==1))
        omega+=exp
    code=np.select([(k==0)&(j==0)&(cube==0),(j==0)&(cube==0),(k==0)&(cube==0),
          (k==0)&(j0==0),cube==0,j0==0,k==0],
         [0,np.where(k==1,1,2),np.where(j==1,np.where(B0==1,3,4),5),
          np.where(cube==1,np.where(shared==0,6,np.where(B0==1,7,8)),9),10,11,12],default=13)
    group=np.select([omega<=1,(k==0)&(cube==0),omega==2,omega%2==0],[0,1,2,3],default=4)
    return lp,gp,omega,code,group

def h1_floor(a,g,N,L):
    if not a:return 0
    return max(moment_floor(a,g,N,L),N-isqrt((a-g)*L),0)
def moments(m,col):
    a=len(m);g=int(col.sum());N=int(m.sum());L=int(m@m);c=m[~col];Q=int(c.sum());Lc=int(c@c)
    return a,g,N,L,Q,Lc

def quotient_multiplicity(k,lo,hi,config,ps):
    """Independent membership check in the exact dense quotient zone."""
    z,c,cap=[config[name] for name in ('z','c','cap')]
    first,last=ps.searchsorted([z,c],'right')
    p=ps[first:last].astype(np.int64);u=(k*p);end=hi//u
    start=np.maximum(c+1,(lo+u-1)//u)
    end=np.minimum(np.minimum(end,cap//p),u)
    # q² <= p*q*k is exactly q <= p*k. q enters by a cofactor conductor table.
    return int(np.maximum(0,ps.searchsorted(end,'right')-ps.searchsorted(start,'left')).sum())

def one(raw,old,config,table,qs,mode):
    b,t=terminal(raw,old);start=b['K']|1;n=(t['end']-start+1)//2
    original=unpack_band(b);m=original[:n].astype(np.int64)
    assert not np.any(original[n:])
    coords=start+2*np.arange(n,dtype=np.int64)
    # The source is the guarded quotient-zone enumerator: each (p,q) increments
    # k only if L <= p*q*k <= R, q <= p*k and p*q is in the dense clip.
    feasible=m>0
    col=table[coords]==0
    a,g,N,L,Q,Lc=moments(m,col)
    ma=m[feasible];pa=col[feasible];ka=coords[feasible]
    af,gf,Nf,Lf,Qf,Lcf=moments(ma,pa)
    assert (N,L,Q,Lc)==(Nf,Lf,Qf,Lcf) and Q>0
    C=a-g;Cf=af-gf
    pure=h1_floor(af,gf,N,L)
    active=Fraction(Cf*Lc,Q**2)
    full=Fraction(C*Lc,Q**2)
    assert full==Fraction(t['baseline'])==Fraction(C,Cf)*active
    lp,gp,omega,cl,group=species(ka,table)
    assert np.array_equal(omega==1,pa)
    assert np.all(ka%lp==0) and np.all(ka%gp==0)
    h0=int((~pa).sum());assert h0==Cf
    # Two support-derived owner partitions and independent Fine-14 / omega labels.
    order=[]
    for k0 in (lp,gp):
        unique,nums=np.unique(k0[~pa],return_counts=True)
        assert int(nums.sum())==Cf
        order.append([len(unique),sig(np.column_stack([unique,nums]).astype('<i8').tobytes())])
    tr=[]
    for v in range(14):
        sel=cl==v;vals=ma[sel];tr.append([int(sel.sum()),int(vals.sum()),int(vals@vals)])
    groups=[]
    for v in range(5):
        sel=group==v;vals=ma[sel];groups.append([int(sel.sum()),int(vals.sum()),int(vals@vals)])
    # Wheel partition is on k itself. Nonunits remain explicit strata.
    partition=[]
    for M,d,parts in layouts(n):
        H=0;A0=Fraction();B0=Fraction()
        for l,h in parts:
            for i in range(min(h-l,M//2)):
                sl=slice(l+i,h,M//2);z=feasible[sl];v=m[sl][z];p=col[sl][z]
                aa,gg,nn,ll,qq,lc=moments(v,p)
                if not aa:continue
                H+=h1_floor(aa,gg,nn,ll)
                A0+=Fraction((aa-gg)*nn,aa);B0+=Fraction(lc*aa,nn)
        partition.append(dict(mod=M,depth=d,active_kappa=str(A0*B0/Q**2),floor=H))
    grid={(v['divisor'],v['k']):v['hybrid'] for v in t['grid']}
    prior=max(v for d,k,v in old['floors'])
    remainder=max(v-grid[d,k] for d,k,v in old['floors'])
    floor=max(pure,*[v['floor'] for v in partition]);assert floor<=N-Q
    # Replay both feasible and empty positions using q intervals with the wheel mask.
    checkids=np.unique(np.r_[np.flatnonzero(feasible)[:2],np.flatnonzero(~feasible)[:2],n//2,n-1,
                     np.flatnonzero(feasible)[-2:]])
    direct=[]
    for j in checkids.tolist():
        k=int(coords[j]);value=quotient_multiplicity(k,raw['shell']**2+1,(raw['shell']+1)**2-1,config,qs)
        assert value==m[j],(raw['shell'],k,value,int(m[j]))
        if gcd(k,30)>1:assert not col[j]
        direct.append([k,value])
    return dict(s=raw['shell'],scale=raw['scale'],K=b['K'],end=t['end'],C=C,C_feas=Cf,Cplus=Cf,Q=Q,Lc=Lc,
        empty_factor=str(Fraction(C,Cf)),active_kappa=str(active),dilute_kappa=str(full),filtered_factor='1',
        owners=order,species=tr,omega_groups=groups,partitions=partition,terminal_floor=floor,
        prior_floor=prior,floor=max(prior,remainder+floor),support_sha=sig(np.packbits(feasible).tobytes()),direct=direct)
def run(mode):
    jobs=list(source());high=max(terminal(s,t)[1]['end'] for s,t in jobs)
    table,_=factor_table(high,mode)
    configs={S:plan(S,n) for S,n in SCALES}
    max_q=max(c['cap']//(c['z']+1) for c in configs.values())
    qs=primes(max_q,mode)
    return [one(s,t,configs[s['scale']],table,qs,mode) for s,t in jobs]
def build():return run('native')
def audit(rows):
    assert rows==run('audit')
    # Replay the fixed Batch 13 peak clip with independent cofactor colors.
    tracked=next((raw,old) for raw,old in source() if raw['shell']==299999997)
    raw,old=tracked;band,_=terminal(raw,old);start=band['K']|1
    lo,hi=11076285,11589147
    t,_=factor_table(hi,'audit')
    v=unpack_band(band)[(lo-start)//2:(hi-start)//2].astype(np.int64)
    color=t[np.arange(lo,hi,2)]==0;c=v[~color];k=c[c>0]
    before=Fraction(len(c),len(k));after=Fraction(len(k)*int(k@k),int(k.sum())**2)
    assert (len(c),len(k),int(k.sum()),int(k@k))==(224862,2244,2261,2295)
    peak=dict(lo=lo,hi=hi,C=len(c),Cplus=len(k),Q=int(k.sum()),Lc=int(k@k),
              before_factor=str(before),after_factor='1',dilute=str(before*after),active=str(after))
    import b9_t2
    truth=b9_t2.run('audit')
    for r,a in zip(rows,truth,strict=True):
        assert r['s']==a['shell'] and r['floor']<=a['prime_count']
    return dict(soundness_violations=0,shells=len(rows),direct_quotient_checks=sum(len(s['direct']) for s in rows),
                physical_prime_counts=[[r['shell'],r['prime_count']] for r in truth],fine14=list(SPECIES),binding_peak=peak)

