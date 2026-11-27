"""Source/depth ownership and non-cancelling Catalan masses at the physical origin."""
from common20 import *
from screen18 import character
def run():
    data=read(HERE/'t2.json')['rows'];out=[];scale=1<<60
    for row in data:
        q=row['q'];a=np.arange(q*q,q**3-2,2,dtype=np.int64);ps=history.primes(math.isqrt(q**3))
        src=history.odd_owners(q*q,len(a)+1,ps);rough=np.all(np.column_stack([(src[:-1]==0)|(src[:-1]>=q),(src[1:]==0)|(src[1:]>=q)]),axis=1)
        lo=src[:-1][rough];up=src[1:][rough];a=a[rough];win=(lo==0)&(up==0)
        # Each rough composite here has exactly two prime factors, with multiplicity.
        L=np.where(lo>0,lo,a);U=np.where(up>0,up,a+2)
        G=np.where(lo>0,a//L,a);K=np.where(up>0,(a+2)//U,a+2)
        assert np.all(G>=L) and np.all(K>=U)
        cols=np.column_stack([a,L,G,U,K]);packed=hashlib.sha256(cols.astype('<i8').tobytes()).hexdigest()
        fields=sorted({d for v in row['records'] for d in v['conductors']})
        live={d:(character(-d,a)==-1)&(character(-d,a+2)==-1) for d in fields}
        floor=[scale//(v*v) for v in (a,a+2)];rec=[]
        for z in row['records']:
            origin=np.logical_or.reduce([live[d] for d in z['conductors']])
            mask=origin&win;ans=[]
            for side in (0,1):
                n=a+2*side
                for lane in (1,3):
                    ix=origin&(n%4==lane);r=mask&(n%4==lane)
                    ans.append([[int(floor[side][s].sum()),int(floor[side][s].sum()+s.sum())] for s in (ix,r)])
            c=z['carriers'][-1]
            assert c['loss']==int((origin&~win).sum()) and c['origin']==[int((origin&(a%4==j)).sum()) for j in (1,3)]
            rec.append(dict(conductors=z['conductors'],mass=ans,winners=int(mask.sum())))
        out.append(dict(q=q,N=len(a),owner_digest=packed,rough_squares=[int(((lo>0)&(L==G)).sum()),int(((up>0)&(U==K)).sum())],origins=rec))
    return dict(scale=scale,columns=['lower+','lower-','upper+','upper-'],rows=out)
if __name__=='__main__':save('t2_owners.json',run())
