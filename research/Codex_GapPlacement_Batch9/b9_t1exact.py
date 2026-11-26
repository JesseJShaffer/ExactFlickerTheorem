"""Reduced exact rational evaluations of the evolving valuation profiles."""
from b9_common import *
from b9_t1b import Q
from math import isqrt
from concurrent.futures import ThreadPoolExecutor
import base64,zlib

def frac(txt):
    a,_,b=txt.partition('/')
    return Fraction(int(a,16),int(b or '1',16))

def build():
    raw=(ROOT/'t1b_prospective.json').read_bytes()
    sig=hashlib.sha256(raw).hexdigest()
    assert sig==(ROOT/'t1b_prospective.sha256').read_text().strip()
    data=json.loads(raw);del raw
    lib=native('b9_rational')
    lib.rational.argtypes=[i64]*3+[array(np.uint32),i64,array(np.int32)]
    lib.rational.restype=ctypes.c_void_p
    lib.release.argtypes=[ctypes.c_void_p];lib.release.restype=None
    groups=[]
    for group in data:
        src=conductors(isqrt(group['rows'][-1]['E']),'native')
        def one(row):
            E=row['E'];result={}
            for k,cut in row['cuts'].items():
                ps=src[(src>cut['z'])&(src<=isqrt(E))]
                h=np.ascontiguousarray(np.frombuffer(zlib.decompress(base64.b64decode(cut['profile_i32le'])),dtype='<i4').reshape(4,-1).T)
                ptr=lib.rational(E,cut['F'],cut['resonant'],ps,len(ps),h)
                if ptr:
                    try:safe,share=ctypes.string_at(ptr).decode().split()
                    finally:lib.release(ptr)
                    if 'exact' in cut:
                        assert frac(safe)==Fraction(cut['exact']['safety'])
                        assert frac(share)==Fraction(cut['exact']['newton_share'])
                else:safe=share=None
                # Directed integer lower floor. For integral W, W >= ceil(F*g-F*sqrt(BV)).
                F=cut['F'];(blo,bhi),_,_,(vlo,vhi)=cut['moment_intervals']
                v=F*F*bhi*vhi
                floor=-((isqrt(v)-((F-cut['resonant'])*Q-F*bhi))//Q)
                assert floor<=row['OMC'][5]
                result[k]=[safe,share,floor]
            return [E,result]
        with ThreadPoolExecutor(5) as pool:
            rows=list(pool.map(one,(r for r in group['rows'] if r['cuts'])))
        groups.append(dict(kind=group['kind'],scale=group['scale'],rows=rows))
        print('exact valuations',group['scale'],flush=True)
    return dict(parent_prospective_sha256=sig,encoding='reduced hexadecimal numerator/denominator',groups=groups)
def audit(frozen):
    parent=json.loads((ROOT/'t1b_audit.json').read_bytes())
    assert parent['soundness_violations']==0 and parent['prospective_sha256']==frozen['parent_prospective_sha256']
    source=json.loads((ROOT/'t1b_prospective.json').read_bytes())
    n=0
    for g,d in zip(frozen['groups'],source,strict=True):
        for (e,vals),r in zip(g['rows'],(r for r in d['rows'] if r['cuts']),strict=True):
            assert e==r['E']
            for k,(safe,share,floor) in vals.items():
                assert floor<=r['OMC'][5]
                lo,hi=map(Fraction,r['cuts'][k]['safety_interval'])
                assert lo<=frac(safe)<=hi
                vl,vh=map(Fraction,r['cuts'][k]['newton_interval'])
                assert vl<=frac(share)<=vh
                n+=1
    return dict(soundness_violations=0,independently_mask_verified_parent=parent['prospective_sha256'],exact_valuation_rows=n)
