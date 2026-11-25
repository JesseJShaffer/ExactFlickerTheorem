"""Local native factor fields and exact signed crossing normalization."""
from fractions import Fraction
from hashlib import sha256
from math import isqrt

import numpy as np
from b8_common import SOURCE, array, ci, i64, native, rail, root

OMC=['E','W_win','P_low','P_up','A_miss','CC','W','chi4']
COLS=['F','U','P2','P3','W','max_m','pair_products','dense_pair_products','raw_Y',
      'unguarded_U','bare_pairs','squares','p_star','sparse_below','sparse_in','sparse_above',
      'sparse_hits','example_p','example_q','example_a']
CLIP_COLS=COLS[:8]+['p_star']


def kernel():
    q=native('b8_goldbach_kernel')
    H=array(np.uint16); B=array(np.uint8); U=array(np.uint32); I=array(np.int64)
    desc={'board_native':[i64,U,i64,H],
          'board_audit':[i64,U,i64,H,B],
          'greatest':[i64,H,U],
          'center_profiles':[H,B,i64,U,i64,I,i64,I,i64,i64,i64,i64,I,I,I],
          'clipped_profiles':[i64,i64,i64,i64,I,i64,U,i64,U,i64,I,i64,U,I,B,I,I]}
    for key,x in desc.items():
        fn=getattr(q,key)
        fn.argtypes=x
        fn.restype=ci if key=='clipped_profiles' else None
    return q


def conductors(limit,mode):
    if mode=='native':
        return np.asarray(SOURCE(limit),dtype=np.uint32)
    lib=native('b8_t3_kernel')
    lib.ordinary_base.argtypes=[i64,array(np.uint32)]
    lib.ordinary_base.restype=i64
    out=np.empty(limit//2+2,dtype=np.uint32)
    n=lib.ordinary_base(limit,out)
    return out[:n].copy()


def board(E,mode):
    k=kernel()
    p=conductors(isqrt(E),mode)
    low=np.zeros((E+1)//2,dtype=np.uint16)
    high=np.zeros(len(low),dtype=np.uint32)
    if mode=='native':
        k.board_native(E,p,len(p),low)
        truth=np.empty(0,dtype=np.uint8)
    else:
        truth=np.empty(len(low),dtype=np.uint8)
        k.board_audit(E,p,len(p),low,truth)
    k.greatest(E,low,high)
    return p,low,high,truth


def digest(*cols):
    h=sha256()
    for x in cols: h.update(memoryview(x))
    return h.hexdigest()


def center_stats(p,low,truth,targets,zs,raw=False,bare=False):
    E=np.ascontiguousarray(targets,dtype=np.int64)
    z=np.ascontiguousarray(zs,dtype=np.int64)
    result=np.zeros((*z.shape,20),dtype=np.int64)
    omc=np.zeros((len(E),8),dtype=np.int64)
    hist=np.zeros((*z.shape,3,len(p)),dtype=np.int64)
    kernel().center_profiles(low,truth,len(truth)>0,p,len(p),E,len(E),z,z.shape[1],5,raw,bare,result,omc,hist)
    assert np.array_equal(result[:,:,4],np.broadcast_to(omc[:,6,None],result[:,:,4].shape))
    return result,omc,hist


def interval_ca(lo,hi,mode):
    p=conductors(isqrt(hi),mode)
    f=native('b8_t3_kernel').classical_segment
    f.argtypes=[i64,i64,array(np.uint32),i64,array(np.uint8)]
    f.restype=None
    mask=np.empty((hi-lo)//2+1,dtype=np.uint8)
    for j in range(0,len(mask),4_000_000):
        k=min(j+4_000_000,len(mask))
        f(lo+2*j,lo+2*(k-1),p,len(p),mask[j:k])
    return p,mask


def crossing(R,F,U,P2,P3,W,max_m,A,D,next_p):
    num=R*(F-U)+2*P2
    main=R*F*(F-U)+2*D
    d=2*(F*P2-D)
    s=2*(D-A)
    assert d+main==F*num and num<=R*W and F-U+P2-P3<=W and s<=0 and max_m<=R
    norm=R*F*F
    return {'F':F,'U':U,'P2':P2,'P3':P3,'W':W,'R':R,'max_m':max_m,'p_star':next_p,
            'BS2_floor':-((-num)//R),'BS2_num':num,'BS2_over_W':str(Fraction(-((-num)//R),W)) if W else None,
            'D3_floor':F-U+P2-P3,'M_dense_num':main,'Cov_dense_num':d,'Cov_sparse_num':s,
            'normalizing_denominator':norm,'M_dense_ratio':str(Fraction(main,norm)),
            'Cov_dense_ratio':str(Fraction(d,norm)),'Cov_sparse_ratio':str(Fraction(s,norm)),
            'W_over_F':str(Fraction(W,F)), 'U_over_F':str(Fraction(U,F))}


def targets(scales):
    return [(s,s//12*12+f) for s in scales for f in (0,2,4,6,8,10)]


def audit_board_digest(E):
    """Independent odd Eratosthenes and a streamed exact GPF field digest."""
    lib=kernel()
    p=conductors(isqrt(E),'audit')
    n=(E+1)//2
    low=np.zeros(n,np.uint16)
    truth=np.empty(n,np.uint8)
    lib.board_audit(E,p,len(p),low,truth)
    horizon=E//3
    prefix=np.zeros((horizon+1)//2,np.uint32)
    lib.greatest(horizon,low,prefix)
    h=sha256()
    h.update(memoryview(low));h.update(memoryview(prefix))
    stream=lib.greatest_tail
    stream.argtypes=[i64,i64,array(np.uint16),array(np.uint32),array(np.uint32)]
    stream.restype=None
    new=np.empty(2_000_000,np.uint32)
    for i in range(len(prefix),n,len(new)):
        count=min(n-i,len(new))
        stream(i,count,low,prefix,new)
        h.update(memoryview(new[:count]))
    return p,low,truth,h.hexdigest()
