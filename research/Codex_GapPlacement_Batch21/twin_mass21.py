from shared import *
from fractions import Fraction as F
import numpy as np
from screen18 import character
from fibres18 import segment

def run():
    out=[]
    for row in read(HERE/'twins.json'):
        q=row['q'];U=row['U']
        n=np.arange(q*q,U,2,dtype=np.int64);ps=common20.history.primes(math.isqrt(U))
        (f,e,_),_=segment(int(n[0]),int(n[-1]),ps)
        rough=(f[:-1,0]>=q)&(f[1:,0]>=q)
        win=(e[:-1].sum(axis=1)==1)&(e[1:].sum(axis=1)==1)
        win=win[rough];a=n[:-1][rough]
        fields={d for t in row['rows'] for d in t['ds']}
        live={d:(character(-d,a)==-1)&(character(-d,a+2)==-1) for d in fields}
        masses=[(1<<60)//(x*x) for x in (a,a+2)]
        rec=[]
        for r in row['rows']:
            mask=np.logical_or.reduce([live[d] for d in r['ds']]);channels=[]
            for i in (0,1):
                for j in (1,3):
                    selected=mask&((a+2*i)%4==j)
                    weights=[]
                    for group in (selected,selected&win):
                        l=int(masses[i][group].sum());weights.append([l,l+int(group.sum())])
                    channels.append(weights)
            c=r['carriers'][2]
            assert int((mask&~win).sum())==c['L']
            assert [int((mask&(a%4==j)).sum()) for j in (1,3)]==c['origin']
            rec.append(dict(ds=r['ds'],p=r['p'],channels=channels))
        out.append(dict(q=q,records=rec))
    return dict(scale=1<<60,rows=out)
if __name__=='__main__':emit('twins_mass',run())

