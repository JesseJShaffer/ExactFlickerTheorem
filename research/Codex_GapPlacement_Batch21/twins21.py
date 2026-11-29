"""Common-phase portfolios on nested physical rasters with all prime-power depths."""
from shared import *
from fractions import Fraction as Q
import numpy as np
from screen18 import character,residues
from twins import bits
from balls16 import iv,pt,outer

def run():
    old=read(B20/'t2.json')['rows'];out=[];prev={}
    for row in old:
        q=row['q'];U=2*q**3
        odds=np.arange(q*q,U,2,dtype=np.int64)
        ps=common20.history.primes(math.isqrt(U))
        # Source-ordered product placements recover the full LPF, GPF and Omega,
        # including cofactor multiplicities after the cube boundary.
        from fibres18 import segment
        (f,e,species),_=segment(int(odds[0]),int(odds[-1]),ps)
        first=f[:,0];great=f[np.arange(len(f)),(e>0).sum(axis=1)-1]
        omega=e.sum(axis=1);prime=omega==1
        a=odds[:-1];N=len(a)
        qrough=(first[:-1]>=q)&(first[1:]>=q)
        head13=(first[:-1]>13)&(first[1:]>13)
        assert np.all((a+2)%4==4-a%4)
        wave,slot=np.divmod(odds,210);cof,rem=np.divmod(odds,first)
        assert np.all(cof*first+rem==210*wave+slot) and not rem.any()
        coords=np.column_stack([wave,slot,cof,rem,first,great,omega,species])
        addrhash=hashlib.sha256(coords.astype('<i8').tobytes()).hexdigest()
        base_len=int(np.searchsorted(a+2,q**3))
        w=bits(prime[:-1]&prime[1:]);lanes=[bits(a%4==v) for v in (1,3)]
        rough=bits(qrough);cube=((1<<base_len)-1)&rough
        carriers=[(1<<N)-1,bits(head13),rough,cube]
        deep=int((qrough&((omega[:-1]>=3)|(omega[1:]>=3))).sum())
        assert not (qrough[:base_len]&((omega[:base_len]>=3)|(omega[1:base_len+1]>=3))).any()
        cases=[]
        for p in sorted({r['p'] for r in row['records']}):
            group=[r for r in row['records'] if r['p']==p]
            rp=a%p;leg=residues(p);streams={}
            for d in sorted({d for r in group for d in r['conductors']}):
                co=-d//(p if p%4==1 else -p)
                a1,a2=character(co,a),character(co,a+2)
                # Pack residue lists on the compact p-spaced lattice first, then
                # form full phase masks. Archived strides permute these phases.
                parts={(x,y):[bits((rp==r)&(a1==x)&(a2==y)) for r in range(p)]
                    for x in (-1,1) for y in (-1,1)}
                streams[d]=[]
                for shift in range(p):
                    v=0
                    for r in range(p):
                        x=-int(leg[(r+shift)%p]);y=-int(leg[(r+shift+2)%p])
                        if x and y:v|=parts[x,y][r]
                    streams[d].append(v)
            for ref in group:
                ds=ref['conductors'];stride=ref['stride'];union=[]
                for j in range(p):
                    v=0
                    for d in ds:v|=streams[d][stride*j%p]
                    union.append(v)
                stats=[]
                for mask in carriers:
                    size=mask.bit_count()
                    xs=[(v&mask).bit_count() for v in union]
                    s=sum(xs);V=p*sum(x*x for x in xs)-s*s
                    loss=(union[0]&mask&~w).bit_count()
                    floor=(s-math.isqrt((p-1)*V)+p-1)//p
                    assert floor<=min(xs) and (floor>loss)==(s>p*loss and (s-p*loss)**2>(p-1)*V)
                    stats.append(dict(N=size,s=s,V=V,L=loss,floor=floor,surplus=floor-loss,
                        margin=(s-p*loss)**2-(p-1)*V,origin=[(union[0]&mask&b).bit_count() for b in lanes]))
                b=ref['carriers'][2]
                assert all(stats[3][k]==b[k] for k in ('N','s','V','floor','surplus','origin'))
                cur=stats[2];key=tuple(ds),p
                cur['eta_C1']=outer(1-iv.ln(pt(Q(cur['V'],p*p)))/(2*iv.ln(pt(cur['N'])))) if cur['V'] else None
                if key in prev:
                    before=prev[key];v=Q(cur['V'],before['V']);count=Q(cur['N'],before['N'])
                    assert count>1
                    cur['secant']=outer(1-iv.ln(pt(v))/(2*iv.ln(pt(count))))
                    cur['secant_positive']=v<count**2
                prev[key]=cur
                cases.append(dict(p=p,ds=ds,stride=stride,carriers=stats))
        out.append(dict(q=q,U=U,cut=math.isqrt(U),grid=addrhash,rough_high_depth=deep,rows=cases))
        print('scale',q,flush=True)
    return out
if __name__=='__main__':emit('twins',run())

