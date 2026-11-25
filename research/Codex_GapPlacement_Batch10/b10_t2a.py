"""Regime-3 moments before and after exact bank-specific physical clipping."""
from b10_common import *
from b8_t1 import plan,setup,primes,SCALES
import b9_t2 as old

def ceilings(s,b,ps):
    low,high=s*s+1,(s+1)**2-1
    z,c,cap=b['z'],b['c'],b['cap']
    fn=native('b10_shell').caps
    fn.argtypes=[i64]*5+[array(np.uint32),i64,array(np.int64)];fn.restype=None
    vals=np.zeros((2,5),np.int64)
    fn(low,high,z,c,cap,ps,len(ps),vals)
    out={}
    for tag,row in zip(('dense','sparse'),vals):
        envelope,k,p,q,x=map(int,row)
        out[tag]=[envelope,k,[p,q,k,x] if k else None]
    return out
def analyze(shells,mode):
    lib=setup();ps=primes(max(s['shell'] for s in shells)+1,mode,lib)
    configs={S:plan(S,n) for S,n in SCALES}
    out=[]
    for r in shells:
        s=r['shell'];b=configs[r['scale']];lims=ceilings(s,b,ps);bands=[]
        floors=[r['T']-r['A']-r['B']]*2
        for i in r['bands']:
            if i['K']==1:continue
            tag,K,end=i['bank'],i['K'],i['end'];cap=lims[tag][1];start=K|1
            clipped=min(end,cap+1);m=np.frombuffer(zlib.decompress(base64.b64decode(i['multiplicities_u32le'])),dtype='<u4')
            assert not np.any(m[max(0,(clipped-start+1)//2):])
            row=dict(bank=tag,K=K,end=end,clipped_end=max(K,clipped),N=i['N'],P=i['P'],Q=i['Q'],L2=i['L2'],L2comp=i['L2_comp'])
            for j,(name,stop) in enumerate((('full',end),('trim',clipped))):
                a=max(0,(stop-start+1)//2);G=max(0,int(ps.searchsorted(np.uint32(max(0,stop)))-ps.searchsorted(np.uint32(start))))
                N,Q,L,Lc=i['N'],i['Q'],i['L2'],i['L2_comp']
                floor=max(0,(G*N-isqrt(G*(a-G)*(a*L-N*N))+a-1)//a) if a else 0
                v=dict(a=a,G=G,kappa_all=ratio(a*L,N*N),kappa_comp=ratio((a-G)*Lc,Q*Q),floor=floor)
                if not j:assert v['kappa_comp']==i['kappa_comp'] and v['kappa_all']==i['kappa_all'] and floor==i['variance_floor']
                assert floor<=i['P'];row[name]=v;floors[j]+=floor
            bands.append(row)
        out.append(dict(scale=r['scale'],s=s,z=b['z'],c=b['c'],capacity=b['cap'],ceilings=lims,bands=bands,
                        T=r['T'],A=r['A'],B=r['B'],W=r['prime_count'],mask=r['physical_mask_sha256'],floor=floors))
    return out
def build():
    return analyze(old.run('native'),'native')
def audit(data):
    truth=old.run('audit')
    # Independent historical multiplicity vectors, cofactor alphabets and shell masks.
    hist=json.loads((B9/'t2_prospective.json').read_bytes())
    assert analyze(hist,'audit')==data
    horizon=max(i['end'] for r in hist for i in r['bands'])
    ps=primes(horizon,'audit',setup());alphabet=np.zeros(horizon+1,np.uint8);alphabet[ps]=1
    for r,f in zip(data,hist,strict=True):
        last={'dense':0,'sparse':0}
        for i in f['bands']:
            raw=zlib.decompress(base64.b64decode(i['multiplicities_u32le']))
            assert sig(raw)==i['address_multiplicity_sha256']
            m=np.frombuffer(raw,dtype='<u4').astype(np.int64);start=i['K']|1
            comp=m[alphabet[start:start+2*len(m):2]==0];idx=np.flatnonzero(m)
            assert int(comp.sum())==i['Q'] and int(m.sum())==i['N']
            assert int(comp@comp)==i['L2_comp'] and int(m@m)==i['L2']
            if len(idx):last[i['bank']]=start+2*int(idx[-1])
        assert last=={tag:r['ceilings'][tag][1] for tag in last}
    for r,f,a in zip(data,hist,truth,strict=True):
        assert r['mask']==a['physical_mask_sha256'] and r['W']==a['prime_count'] and max(r['floor'])<=r['W']
    return dict(soundness_violations=0,shells=len(data),bands=sum(len(r['bands']) for r in data),
                odd_addresses=sum(r['s'] for r in data))
