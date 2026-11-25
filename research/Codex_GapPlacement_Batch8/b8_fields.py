"""Clipped native divisor fields and independent audit fields."""
from math import isqrt

import numpy as np

from b8_common import native, i64, array
from b8_goldbach import conductors, interval_ca, kernel as base


def owners(lo,hi,mode):
    assert lo>=3 and lo%2==hi%2==1 and lo<=hi
    native_fn=native('b8_t2_kernel').forward_owners
    independent=base().audit_owners_clip
    signature=[i64,i64,array(np.uint32),i64,array(np.uint32),array(np.int64),array(np.uint8)]
    for f in (native_fn,independent):
        f.argtypes=signature
        f.restype=None
    if mode=='native':
        p=conductors(isqrt(hi),mode)
        truth=np.empty(0,np.uint8)
    else:
        p,truth=interval_ca(lo,hi,'audit')
    length=(hi-lo)//2+1
    l=np.zeros(length,np.uint32)
    g=np.zeros(length,np.int64)
    raw=np.zeros(length,np.uint8)
    mark=native_fn if mode=='native' else independent
    mark(lo,hi,p,len(p),l,g,raw)
    if mode=='audit':
        assert np.array_equal(l==0,truth)
    return l,g,raw,truth
