"""Paired Burau schedules and an exact empirical per-kill envelope."""
from b11_common import *
from b10_t1 import cases
from b10_gap import run,stage_rows,lattice,masksha,tiles
from b10_verify import compare
from b9_t3 import compute
import json
def anatomy(q,ps):
    tot=q['totals'];m=tot['head'];z=q['z'];bands=[];st=list(stage_rows(q))
    upper=int(ps[-1]);a=z
    while a<upper:
        b=min(2*a,upper);items=[r for r in st if a<r[0]<=b]
        pairs=[(r[7],r[2]+r[3],r[0]) for r in items if r[2]+r[3]]
        g=sum(d for d,k,p in pairs);k=sum(k for d,k,p in pairs)
        C=max((Fraction(d,k) for d,k,p in pairs),default=Fraction())
        arg=next((p for d,k,p in pairs if d==C*k),None)
        bands.append(dict(lo=a,hi=b,conductors=int(np.searchsorted(ps,b,'right')-np.searchsorted(ps,a,'right')),
            deaths=k,redundant=sum(r[4]+r[5] for r in items),double=sum(r[6] for r in items),
            gain=g,physical_gain=sum(r[8] for r in items),max_rate=str(C),attained=arg,cap=str(k*C)))
        a=b
    local=[]
    for j in range(5):
        ts=[t for t in q['tiles'] if t['level']==j and t['n']]
        v=max((Fraction(t['index']['V'][2],t['n']*(t['n']+1)) for t in ts),default=None)
        local.append(None if v is None else str(v))
    ceiling=m*(m+1);cap=sum(Fraction(b['cap']) for b in bands)
    C=max(Fraction(b['max_rate']) for b in bands)
    assert sum(b['gain'] for b in bands)==tot['gain_index']<=cap
    return dict(bands=bands,local=local,survival=ratio(tot['survivors'],m),
                empirical_cap=str(cap),uniform_cap=str(C*(m-tot['survivors'])),ceiling=ceiling,cap_strict=(cap<ceiling))
def build():
    out=[]
    for t,kind,X,label,lo,hi in cases():
        if t!='T1a' or kind=='prime_square':continue
        z=root(hi,4);ps=conductors(isqrt(hi),'native')
        runs=[]
        for mode,seed in [(0,0),(1,0),(2,17),(2,271),(2,65537)]:
            q=run(lo,hi,6,z,ps,mode,seed,depth=4)
            runs.append(dict(**q,anatomy=anatomy(q,ps)))
        f=compute((kind,X,label,lo,hi),'native')
        assert runs[0]['totals']['survivors']==f['OMC'][5]
        out.append(dict(kind=kind,X=X,label=label,lo=lo,hi=hi,z=z,omc=f['OMC'],
                        owners=f['owner_sha256'],physical_rails=f['physical_rails'],signed_lanes=f['signed_image'],runs=runs))
    return out
MASK=(1<<64)-1
def random_phase(seed,p):
    while True:
        seed=(seed+0x9e3779b97f4a7c15)&MASK;x=seed
        x=((x^(x>>30))*0xbf58476d1ce4e5b9)&MASK;x=((x^(x>>27))*0x94d049bb133111eb)&MASK
        x^=x>>31
        if x>=(1<<64)%p:return seed,x%p
def audit(rows):
    slots=stages=0
    for row in rows:
        lo,hi,z=row['lo'],row['hi'],row['z'];first,n=lattice(lo,hi,6);coords=first+6*np.arange(n)
        f=compute((row['kind'],row['X'],row['label'],lo,hi),'audit')
        assert (f['OMC'],f['owner_sha256'],f['physical_rails'])==(row['omc'],row['owners'],row['physical_rails'])
        lp,gp,_,truth=owners(first,int(coords[-1])+2,'audit')
        arms=[lp[::3],lp[1::3]];head=((arms[0]==0)|(arms[0]>z))&((arms[1]==0)|(arms[1]>z))
        ps=conductors(isqrt(hi),'audit')
        for q in row['runs']:
            seed=q['seed'];order=np.zeros(n,np.uint32);seen=np.zeros(n,np.uint8);state=head.astype(np.uint8)
            for r in stage_rows(q):
                p,phase=r[:2];event=[0]*5;distinct=[0,0];ix=int(ps.searchsorted(p))+1
                if q['control']==2:
                    seed,test=random_phase(seed,p);assert test==phase
                if q['control']==1:
                    xx=coords[(state==1)]
                    scores=np.bincount(np.r_[xx[xx>=p*p]%p,(xx+2)[xx+2>=p*p]%p],minlength=p)
                    assert int(scores.argmax())==phase
                for arm in (0,1):
                    start=max(0,(p*p-first-2*arm+5)//6)
                    j=start+(phase-first-6*start-2*arm)*pow(6,-1,p)%p
                    ids=np.arange(j,n,p,dtype=np.int64);ids=ids[head[ids]]
                    bits=seen[ids];fresh=bits==0;newarm=(bits&(1<<arm))==0
                    event[arm]=int(fresh.sum());event[2+arm]=len(ids)-event[arm]
                    event[4]+=int((newarm & ~fresh).sum());distinct[arm]=int(newarm.sum())
                    seen[ids]|=1<<arm;order[ids[fresh]]=ix;state[ids]=2
                assert event==r[2:7] and distinct==r[9:11]
                stages+=1
            if q['control']==0:assert np.array_equal(state==1,truth[::3].astype(bool)&truth[1::3].astype(bool))
            assert masksha(state)==q['mask_sha256'] and tiles(state,first,6,lo,hi,4)==q['tiles']
            compare(first,6,lo,hi,state,order,ps,q)
            assert anatomy(q,ps)==q['anatomy']
        slots+=n
    return dict(soundness_violations=0,windows=len(rows),schedules=5*len(rows),conductor_rows=stages,paired_slots=slots)

