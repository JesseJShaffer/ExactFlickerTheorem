"""Independent all-address control for the terminal H1 square shell."""
import ctypes
import hashlib
import numpy as np
from common15 import native


def check_h1_chart(result):
    s=result["shell"]
    lib=native("b15_h1")
    i=ctypes.c_int64
    arr=ctypes.c_void_p
    lib.ordinary_base.argtypes=[i,arr]
    lib.ordinary_base.restype=i
    lib.classical_segment.argtypes=[i,i,arr,i,arr]
    lib.classical_segment.restype=None
    sources=np.empty(8*(s//30+1)+3,np.uint32)
    ns=lib.ordinary_base(s,sources.ctypes.data)
    assert ns<=len(sources)
    digest=hashlib.sha256()
    count=0
    end=(s+1)**2-1
    for lo in range(s*s+1,end+1,32_000_000):
        hi=min(end,lo+31_999_999)
        mask=np.empty((hi-lo)//2+1,np.uint8)
        lib.classical_segment(lo,hi,sources.ctypes.data,ns,mask.ctypes.data)
        digest.update(np.packbits(mask).tobytes())
        count+=int(mask.sum())
    assert count==result["pi"] and digest.hexdigest()==result["sha"]
    return dict(odd_addresses=s,prime_addresses=count,conductors_through_s=ns,
                packed_address_sha256=digest.hexdigest())
