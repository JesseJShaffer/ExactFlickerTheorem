"""Rebuild #116 cofactor counts and their exact, variance-normalized exceedances."""
from fractions import Fraction
from math import isqrt
from hashlib import sha256
from struct import pack
import numpy as np


def bank(n):
    s=bytearray([1])*(n+1);s[:2]=bytes(2)
    for p in range(2,isqrt(n)+1):
        if s[p]:s[p*p::p]=bytes((n-p*p)//p+1)
    return np.flatnonzero(np.frombuffer(s,dtype=np.uint8))


def t5():
    modes=('twin','cousin');kappas=(1,2,4,9);out=[]
    base=(128,1024,8192,65536,524288,2097152)
    ps=bank(48*max(base)//29+10);anchors=[int(p) for p in ps if 29<=p<=137]
    for b in base:
        L,U=24*b,48*b
        trajectories={mode:[] for mode in modes}
        for q in anchors:
            i=int(np.searchsorted(ps,max(q+1,(L-4)//q)))
            j=int(np.searchsorted(ps,(U+4)//q,side='right'))
            P=ps[i:j];m=P*q
            earlier=[int(v) for v in ps[:40] if 5<=v<q]
            for mode,gap,left in (('twin',2,m-np.where(m%6==1,2,0)),('cousin',4,m-np.where(m%6==5,4,0))):
                keep=(left>=L)&(left<U);opposite=2*left+gap-m
                for ell in earlier:
                    C=int(np.count_nonzero(keep))
                    hit=keep&(opposite%ell==0);M=int(np.count_nonzero(hit))
                    assert np.array_equal(hit, keep&((left%ell==0)|((left+gap)%ell==0)))
                    J=C-(ell-1)*M
                    trajectories[mode].append([q,ell,C,M,J])
                    keep&=~hit
        fr={'window':[L,U],'counts':{},'paths':trajectories}
        for family,row in trajectories.items():
            assert len(row)==444
            ratios=[Fraction(j*j,c*(e-1)) for q,e,c,m,j in row if c]
            counts=[sum(j*j>k*c*(e-1) for q,e,c,m,j in row) for k in kappas]
            negative=[sum(j<0 and j*j>k*c*(e-1) for q,e,c,m,j in row) for k in kappas]
            assert counts==[sum(r>k for r in ratios) for k in kappas]
            ratio_max=max(ratios)
            fr['counts'][family]=dict(kappa=kappas,two_sided_exceed=counts,negative_exceed=negative,
                    positive_exceed=[a-b for a,b in zip(counts,negative)],denominator=444,
                    positive_C=len(ratios),observed_mean_J2_over_C_ellminus1=str(sum(ratios)/len(ratios)),
                    max_ratio=str(ratio_max),legacy_R3=sum(m>(c+e-2)//(e-1) for q,e,c,m,j in row))
        out.append(fr)
    assert [out[-1]['counts'][k]['legacy_R3'] for k in modes]==[192,222]
    digest=sha256()
    for f in out:
        for typ in modes:
            for q,e,C,M,J in f['paths'][typ]:digest.update(pack('<6q',f['window'][0],q,e,C,M,J))
    assert digest.hexdigest()=='b34c140480d42f6a46971c78dbf63ffc4f643db11438d3df8f53fba6ba617948'
    return out


def check_address(x,primes):
    # Independent shrinking-cofactor factorization; rank uses the original square test.
    u=x;f=[]
    for p in primes:
        if p*p>u:break
        if u%p==0:
            f.append(p)
            while u%p==0:u//=p
    if u!=1:f.append(u)
    return sum(p*p<=x for p in f),int(f[0]>19)


def read_blocks(text):
    out={'twin':{},'cousin':{},'witnesses':[],'window':[9*4*9699690,10*4*9699690]}
    ps=bank(isqrt(out['window'][1]+1)).tolist();spot_count=0;spot_digest=sha256()
    for line in text.splitlines():
        s,*nums=line.split();f,*vs=map(int,nums);fam=('cousin','twin')[f]
        if s=='s':
            x,z,a,b,hr,hs=vs
            assert (a,hr)==check_address(x,ps) and (b,hs)==check_address(z,ps)
            spot_count+=1;spot_digest.update(pack('<7q',f,*vs));continue
        if s=='w':
            out['witnesses'].append([fam,*vs]);continue
        B,lower,truth,seats,nonempty,gaps,pooled,c33=vs
        out[fam][str(B)]=dict(lower=lower,winners=truth,seats=seats,nonempty_blocks=nonempty,
                    blocks_below_truth=gaps,pooled_G2_num=pooled,rank_3_3=c33,
                    retention=str(Fraction(lower,truth)),bound_divisor=9)
    out['independent_rank_rough_pairs']=spot_count;out['independent_rank_rough_sha256']=spot_digest.hexdigest()
    r=out['cousin']
    assert (r['24']['lower'],r['24']['winners'],r[str(4*9699690)]['lower'])==(131415,131783,106997)
    for family in ('twin','cousin'):
        assert out[family]['6']['lower']==out[family]['6']['winners']
    return out
