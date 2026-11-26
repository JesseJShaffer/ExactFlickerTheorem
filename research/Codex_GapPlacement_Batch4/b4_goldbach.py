"""Shared exact Goldbach carriers, owner channels and normalized H6 arithmetic."""
from fractions import Fraction
from math import isqrt, log

import numpy as np

from b4_common import FAMILIES, SOURCE, array, audit_sieve, i64, ls, m4, native, rail, root


def kernel():
    lib=native('b4_goldbach_kernel')
    I=array(np.int64); U=array(np.uint32); H=array(np.uint16); W=array(np.uint64)
    signatures={
        'global_owners':[i64,U,i64,H,U],
        'bitset_ledger':[W,W,i64,I,i64,i64,i64,I],
        'growing':[H,U,i64,i64,i64,i64,I,i64,I],
        'cubic_exchange':[H,i64,i64,i64,i64,I],
        'burau':[H,i64,i64,i64,I]}
    for name,signature in signatures.items():
        f=getattr(lib,name)
        f.argtypes=signature
        f.restype=None
    return lib


def field(end):
    lib=kernel()
    roots=np.asarray(SOURCE(isqrt(end)+100),dtype=np.uint32)
    size=(end+1)//2
    low=np.zeros(size,dtype=np.uint16)
    high=np.zeros(size,dtype=np.uint32)
    lib.global_owners(end,roots,len(roots),low,high)
    return roots,low,high


def conventional(end,owners=False):
    """Separate conventional segmented prime mask, complete through end."""
    lib=native('b4_t2_kernel')
    U=array(np.uint32)
    lib.ordinary_base.argtypes=[i64,U]
    lib.ordinary_base.restype=i64
    lib.classical_segment.argtypes=[i64,i64,U,i64,array(np.uint8)]
    lib.classical_segment.restype=None
    z=isqrt(end)+100
    p=np.empty(z//2+2,dtype=np.uint32)
    count=lib.ordinary_base(z,p)
    p=p[:count].copy()
    result=np.empty((end+1)//2,dtype=np.uint8)
    for lo in range(1,end+1,16_000_000):
        hi=min(lo+15_999_999,end)
        lib.classical_segment(lo,hi,p,len(p),result[lo//2:hi//2+1] if hi%2 else result[lo//2:hi//2])
    if owners:
        low=np.zeros(len(result),dtype=np.uint16)
        high=np.zeros(len(result),dtype=np.uint32)
        kernel().global_owners(end,p,len(p),low,high)
        check=(low==0).astype(np.uint8)
        check[0]=0
        assert np.array_equal(check,result)
        return result,p,low,high
    return result


def native_bits(low):
    a=(low==0).astype(np.uint8)
    a[0]=0
    return a


def get_words(b):
    size=(-len(b))%64
    raw=np.packbits(np.pad(b,(0,size)),bitorder='little')
    return raw.view('<u8')


def ledger(bits,targets,a0=3,a_max=None):
    lib=kernel()
    targets=np.ascontiguousarray(targets,dtype=np.int64)
    left=get_words(bits)
    mirrored=get_words(bits[::-1])
    out=np.zeros((len(targets),14),dtype=np.int64)
    lib.bitset_ledger(left,mirrored,len(bits),targets,len(targets),a0,a_max or int(targets.max())//2,out)
    assert np.array_equal(out[:,6],out[:,8:].sum(axis=1))
    return out


def dense_data(R,F,U,P2,P3,W,all_products,dense_products,next_p,max_m=None):
    ru=R*(F-U)+2*P2
    main=R*F*(F-U)+2*dense_products
    dense=2*(F*P2-dense_products)
    sparse=2*(dense_products-all_products)
    den=R*F*F
    assert main+dense==F*ru and ru<=R*W and F-U+P2-P3<=W
    assert sparse<=0
    return {'F':F,'R':R,'U':U,'P2':P2,'P3':P3,'W':W,'next_p':next_p,
            'BS2_floor':-((-ru)//R),'BS2_numerator':ru,'depth3_floor':F-U+P2-P3,
            'M_dense_num':main,'Cov_dense_num':dense,'Cov_sparse_num':sparse,'normalized_den':den,
            'M_dense_ratio':str(Fraction(main,den)),'Cov_dense_ratio':str(Fraction(dense,den)),
            'Cov_sparse_ratio':str(Fraction(sparse,den)),
            'M_all_ratio':str(Fraction(main-sparse,den)),
            'pair_size_products':all_products,'pair_size_products_dense':dense_products,'max_m':max_m}


def growing(roots,low,E,Rs,a0=5,a_max=None):
    lib=kernel()
    cuts=np.array([root(E,r+1) for r in Rs],dtype=np.int64)
    out=np.zeros((len(cuts),9),dtype=np.int64)
    lib.growing(low,roots,len(roots),E,a0,a_max or E//2,cuts,len(cuts),out)
    result=[]
    for r,z,row in zip(Rs,cuts,out):
        F,U,P2,P3,W,max_m,all_pairs,dense_pairs,p=map(int,row)
        assert max_m<=r and F>0 and int(z)**(r+1)<=E<(int(z)+1)**(r+1)
        s=log((r+1)/2)
        result.append({'target':E,**rail(E%12),'z':int(z),'cubic_limit':E,
                       **dense_data(r,F,U,P2,P3,W,all_pairs,dense_pairs,p,max_m),
                       'mertens_model_limit_display':1-s+s*s/r})
    return result


def cubic(low,E,a0=3,a_max=None):
    z=root(E,3)
    v=np.zeros(9,dtype=np.int64)
    kernel().cubic_exchange(low,E,z,a0,a_max or E//2,v)
    pp,ps,sp,ss,S0,selfs,U0,selfu,wself=map(int,v)
    assert S0==pp+ps and U0==ps+ss and selfs-selfu==wself
    core=S0-U0
    whole=S0+selfs-U0-selfu
    assert core==pp-ss and whole==pp+wself-ss
    return {'z':z,'PP':pp,'PS':ps,'SP':sp,'SS':ss,'S0':S0,'U0':U0,
            'small_source':selfs,'small_upper':selfu,'small_witness':wself,
            'S_z_core':S0,'U_z_core':U0,'PP_minus_SS':pp-ss,
            'S_z_full':S0+selfs,'U_z_full':U0+selfu,'PP_with_self':pp+wself,
            'core_margin':core,'canonical_margin':whole,
            'ratio_over_PP':str(Fraction(core,pp)) if pp else None,
            'full_ratio_over_PP':str(Fraction(whole,pp+wself)) if pp+wself else None}


def stats(values):
    x=list(map(int,values))
    n,S=len(x),sum(x)
    D=n*sum(a*a for a in x)-S*S
    lo=min(x)
    return {'n':n,'sum':S,'mean':str(Fraction(S,n)),'D':D,'minimum':lo,
            'var_over_mean':str(Fraction(D,n*S)) if S else None,'sub_Poisson':bool(S and D<n*S),
            'LS2':ls(x),'M4':m4(x),'LS2_over_min':str(Fraction(ls(x),lo)) if lo else None,
            'M4_over_min':str(Fraction(m4(x),lo)) if lo else None}


def base_targets(anchors):
    return [(a,a//12*12+f) for a in anchors for f in FAMILIES]
