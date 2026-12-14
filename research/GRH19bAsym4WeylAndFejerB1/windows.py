"""Check both front signs and tail budgets at their actual nodes.

The fixed-point window inputs come from the survey evaluator. Its reduction to a
ppm maximum is independently reconstructed for every node, in both modes.
"""
import sys
from math import comb
from fractions import Fraction as Q
from functools import lru_cache
from build_grids import src

D=src.IV_SCALE

def fronts(groups):
    stats=[]
    for group in groups:
        d=group['deg']
        for kernel in group['kernels']:
            nxt=0
            signed=[]
            for row in kernel['boxes_optimized']:
                assert row['n_lo']==nxt<=row['n_hi']
                nxt=row['n_hi']+1
                ab=row['coeff_boxes_S1e12']
                pts=row['p_nodes_Q1e6']
                assert len(ab)==len(pts)==d+1 and ab[-1][0]>0
                assert all(lo<=hi for lo,hi in ab)
                assert all(x<y for x,y in zip(pts,pts[1:]))
                for i,x in enumerate(pts):
                    # Directed Horner interval, with the exact common denominator.
                    l=h=0
                    base=1
                    for lo,hi in reversed(ab):
                        l,h=min(x*l,x*h)+base*lo,max(x*l,x*h)+base*hi
                        base*=1000000
                    margin=l if (d-i)%2==0 else -h
                    assert margin>0
                    signed.append(margin)
            assert nxt==kernel['n0Tight_orig']+1
            stats.append(dict(kernel=kernel['kernel'],degree=d,boxes=len(kernel['boxes_optimized']),
                              size=nxt,nodes=len(signed),min_slack=min(signed)))
    assert [sum(r['size'] for r in stats if r['degree']==j) for j in (9,10)]==[4842,7345]
    assert [sum(r['boxes'] for r in stats if r['degree']==j) for j in (9,10)]==[47,95]
    return stats

def ceil(a,b):
    q,r=divmod(a,b)
    return q+int(r!=0)

def times(x,y):
    bounds=[a*b for a in x for b in y]
    return min(bounds)//D,ceil(max(bounds),D)

def powers(x,n):
    seq=[(D,D)]
    while len(seq)<=n:
        seq.append(times(seq[-1],x))
    return seq

def scaled(n,d):
    return n*D//d,ceil(n*D,d)

def add_product(a,b):
    y=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):
            y[i+j]+=u*v
    return y

@lru_cache(None)
def transpose(d,p,q):
    # Build the kth term from the preceding term by convolution.
    out=[[0]*(1+d*d) for _ in range(d+1)]
    factor=[1]
    den=1
    for k in range(d+1):
        if k:
            factor=add_product(factor,[-q,p])
            for _ in range(k-1):
                factor=add_product(factor,[1,0,-1])
            den*=q
        for j in range(k+1):
            c=comb(d,j)*comb(d-j,k-j)
            for i,v in enumerate(factor):
                out[j][i]+=Q(c*v,den)
    ans=[]
    for j,row in enumerate(out):
        assert not any(row[:d-j])
        while row and not row[-1]:
            row.pop()
        ans.append([scaled(t.numerator,t.denominator) for t in row[d-j:]])
    return ans

def input_snapshot(*args):
    # Only observe the integer radii and normalized coefficients at return.
    # Neither the survey function nor its globals are patched.
    data={}
    def capture(frame,event,value):
        if event=='return' and frame.f_code is src.eval_hardened_tail_box.__code__:
            for k in ('delta_iv','gamma_s','J_err','leib_tbl'):
                data[k]=frame.f_locals[k]
    prior=sys.getprofile()
    try:
        sys.setprofile(capture)
        result=src.eval_hardened_tail_box(*args)
    finally:
        sys.setprofile(prior)
    return data,result

def dot(a,b):
    pairs=[times(x,y) for x,y in zip(a,b)]
    return tuple(map(sum,zip(*pairs)))

def node_ppms(d,data):
    ds=data['delta_iv']
    assert ds[0]>=0
    nodes=src.RAT_TEST_NUMS[d]
    q=src.RAT_TEST_DEN
    assert q==1000000 and len(nodes)==d-1
    assert all(x<y for x,y in zip(nodes,nodes[1:]))
    dp=powers(ds,d*d)
    scores=[]
    for i,p in enumerate(nodes):
        tc=transpose(d,p,q)
        lo,hi=dot(data['gamma_s'],[dot(row,dp) for row in tc])
        # Hermite recurrence at p/q in homogeneous coordinates.
        u,v=1,p
        for j in range(1,d):
            u,v=v,p*v-j*q*q*u
        assert v!=0 and (v>0)==((d-(i+1))%2==0)
        margin=lo if v>0 else -hi
        assert margin>0
        x=scaled(abs(p),q)
        z=powers(x,d)
        e=powers((D,D+ceil(x[1]*ds[1],D)),d)
        radius=0
        for r,err in enumerate(data['J_err']):
            assert err>=0
            acc=0
            for s,b in enumerate(data['leib_tbl'][r]):
                acc+=comb(d-r,s)*ceil(e[s][1]*ceil(z[d-r-s][1]*b,D),D)
            radius+=ceil(err*comb(d,r)*ceil(e[r][1]*acc,D),D)
        assert 0<=radius<margin
        scores.append(ceil(1000000*radius,margin))
    return scores

def tails(families):
    P=src.parse_lean_95box_table()
    B,F,T,H=src._build_B_newton(10),src._build_F_newton(10),{},{}
    for d in range(5,11):
        H[d]=[]
        for i,p in enumerate(src.RAT_TEST_NUMS[d]):
            x=powers(scaled(p,src.RAT_TEST_DEN),d)
            H[d].append(dot([(u*D,u*D) for u in src.hermite_coeffs_int(d)],x))
            for j,row in enumerate(transpose(d,p,src.RAT_TEST_DEN)):
                assert row==src._build_T_iv(d,j,p,src.RAT_TEST_DEN)
                T[d,i,j]=row
    result={}
    for mode in ('baseline','asym4'):
        rows=[]
        for f,old in zip(families,P,strict=True):
            key,d=f['kernel'],f['deg']
            assert (key,d,f['n0Tight_orig'])==(old['kernel'],old['deg'],old['n0Tight'])
            boxes=old['boxes'] if mode=='baseline' else f['compressed_boxes_asym4']
            start=f['n0Tight_orig']
            for j,b in enumerate(boxes):
                end=b['nHi']
                assert b['nLo']==start
                if j==len(boxes)-1:
                    assert end==('infinity' if mode=='asym4' else start)
                    end=None
                else:
                    assert start<end
                data,info=input_snapshot(key,d,start,end,B,F,T,H,mode)
                ppm=node_ppms(d,data)
                assert max(ppm)==info['computed_ppm']==b.get('ppm',b.get('worstErrOverMarginPpm'))<1000000
                rows.append([key,d,start,end,ppm])
                start=end
        result[mode]=rows
    assert len(result['baseline'])==95 and len(result['asym4'])==36
    return result
