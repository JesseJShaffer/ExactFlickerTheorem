from b14_common import *
from b13_budget import optimize
from math import gcd

ANCHORS=(30,210,720,900,4620)
def depth_pulses(lo,hi,mode):
    """Exact telescoped #017 counts and #125 centered depths along full/edge waves."""
    rows=[]
    for A in ANCHORS:
        tile0, tile1 = (lo+A-1)//A, (hi+1)//A
        for p in (2,3,5,7,11):
            if A%p:continue
            e=1;pe=p;counts=[];marked=[hi-lo+1]
            while e<=4 and (e<=2 or A%(pe//p)==0):
                start=max(lo,p*p)
                g=gcd(A,pe);T=pe//g
                if mode=='audit':
                    value=hi//pe-(start-1)//pe
                else:
                    # Exact quotient-phase count, including the noninvertible p|A case.
                    value=0;iv=pow(A//g,-1,T) if T>1 else 0
                    for r in range(0,A,g):
                        tlo=(start-r+A-1)//A;thi=(hi-r)//A
                        beta=(-r//g*iv)%T
                        value+=(thi-beta)//T-(tlo-1-beta)//T
                # Over T quotient steps the centered depth vanishes after summing a whole A*T period.
                assert (A*T)%pe==0
                counts.append([e,g,T,value,p*value-marked[-1]])
                marked.append(value);pe*=p;e+=1
            rows.append([A,p,tile0,tile1,counts])
    return rows
def run(mode):
    old=checked(B13,'t1');deep={r['s']:r for r in checked(B13,'t1depth')}
    p=primes(10**9+4,mode)
    fn=native('b14_tiles').shell_tiles
    fn.argtypes=[i64,i64,U,i64,i64,I,i64,i64,i64,W,W];fn.restype=i64
    result=[]
    for r in old:
        s=r['s'];first,n=lattice(r['lo'],r['hi'],2);z=r['z']
        assert z>=11 and first>=121
        source=r['variants'][0]['stages'];ends=np.array([j['hi'] for j in source],np.int64)
        ps=p[:p.searchsorted(s,'right')]
        width=16 if r['scale']==10**9 else 8
        out=np.zeros((5,4,len(ends),4),np.uint64);tot=np.zeros(len(ends)+3,np.uint64)
        assert fn(first,n,ps,len(ps),z,ends,len(ends),width,int(mode=='audit'),out,tot)==0
        m,witness,viol=map(int,tot[-3:]);assert m==r['m'] and not viol and witness
        anchors=[]
        for A,arr in zip(ANCHORS,out.tolist(),strict=True):
            blocks=[]
            for j,(oldband,k) in enumerate(zip(source,tot[:-3].tolist(),strict=True)):
                D0,d=min((v[j][0],d) for d,v in enumerate(arr))
                blocks.append(dict(hi=oldband['hi'],lo=oldband['lo'],D=D0,raw=k,depth=d,
                                   widths=[2*width*(1<<i) for i in range(4)],tiles=[v[j] for v in arr]))
            cap=optimize(blocks,m)
            anchors.append(dict(A=A,bands=blocks,**cap))
        grouped=min(Fraction(v['ratio']) for v in (deep[s]['levels'][-1]['variants'] if s in deep else r['variants']))
        result.append(dict(s=s,scale=r['scale'],lo=r['lo'],hi=r['hi'],z=z,m=m,witness=witness,
            survivors=m-int(tot[:-3].sum()),anchors=anchors,pulse_depths=depth_pulses(r['lo'],r['hi'],mode),
            B13_period=r['symbolic']['ratio'],B13_grouped=str(grouped)))
        if s==r['scale']:print('Legendre',mode,s,flush=True)
    return result
def build():return run('native')
def audit(rows):
    replay=run('audit');assert rows==replay
    independent={r['s']:r for r in json.loads((B13/'t1_audit.json').read_bytes())['rows']}
    for r in rows:
        obs=independent[r['s']]
        assert r['survivors']==obs['primes']
        for v in r['anchors']:
            assert obs['gain']<=v['optimal']
            for a,b in zip(v['bands'],obs['stages'],strict=True):
                assert a['raw']==b[1] and a['D']>=b[4]
    return dict(soundness_violations=0,shells=len(rows),physical_odd_slots=sum(r['s'] for r in rows),
        witness_and_survivors=[[r['s'],r['witness'],r['survivors']] for r in rows])

