"""Evaluate the stride-12 extremizers and a distinct, single-pool cubic receiver."""
from b10_t3 import *
def build(mode='native'):
    original=read('t3');out=[]
    for s in original['slides']:
        a=s['A'];w=s['width'];z=s['z'];upper=a-w+1
        x=unblob(s['samples']);x=x[x[:,0]%12==0]
        bounds=[interval(v[1:]) for v in x];cap=min(h for l,h in bounds)
        possible=[int(v[0]) for v,(l,h) in zip(x,bounds) if l<=cap]
        # Exact upper-bank LPF labels, with the contemporaneous lower PA bitmap at each winning shift.
        lp,up,sh=field(upper,a-1,mode);assert sh==s['owners'][1];b,ids,ps=bank(lp,upper,z)
        values=[]
        for delta in possible:
            lo=delta+1;_,pa,_=field(lo,delta+w-1,mode)
            q=exact_profile(a+delta,pa,lo,b,ids,ps,lp,upper,z)
            values.append(dict(delta=delta,profile=q))
        exact=min(Fr(y['profile']['safety']) for y in values)
        cols=unblob(s['stride12']);W=cols[1].astype(np.int64);F=cols[3].astype(np.int64)
        # Compare U/F on every physical lag by integer arithmetic, then resolve ties exactly.
        bucket=((F-W)<<40)//F;ids0=np.flatnonzero(bucket==bucket.max())
        mx=max(Fr(int(F[i]-W[i]),int(F[i])) for i in ids0)
        loc=[12*int(i) for i in ids0 if Fr(int(F[i]-W[i]),int(F[i]))==mx]
        lam=Fr(s['Bmax']);excess=max(Fr(0),mx-lam)
        pooled=str((1-lam)**2/excess**2) if excess else 'infinite'
        out.append(dict(N=s['N'],stride12_count=len(F),profiled=len(x),ordered_min=str(exact),ordered_min_candidates=values,
                        exact_over_whole_stride12=len(x)==len(F),pooled_min=pooled,pooled_lambda=str(lam),
                        max_loss_fraction=str(mx),max_loss_lags=loc,min_W=int(W.min()),min_W_lag=12*int(W.argmin())))
    return out
def audit(rows):
    assert build('audit')==rows
    return dict(soundness_violations=0,stride12_certificates=sum(r['stride12_count'] for r in rows))
