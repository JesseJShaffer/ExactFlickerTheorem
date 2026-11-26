"""Physical integer widths floor(k sqrt(X)) and disjoint placements they induce."""
from b9_common import *
import b9_t3 as twin
from math import isqrt

def windows():
    for X in (10**6,10**7,10**8,10**9,10**10):
        widths=[(isqrt(k*k*X),str(k)+'sqrt') for k in (2,10,50)]
        widths += [(root(X**a,100),'alpha'+str(a)) for a in (55,60,65)]+[(2000000,'fixed2M')]
        shift=X
        for L,label in sorted(widths):
            yield 'common_origin',X,label,X+1,X+L
            yield 'disjoint',X,label,shift+1,shift+L
            shift+=L
def build():
    return [twin.compute(g,'native') for g in windows()]
def audit(data):
    total=0
    for g,r in zip(windows(),data,strict=True):
        assert twin.compute(g,'audit')==r
        total+=r['OMC'][0]
    return dict(soundness_violations=0,segmented_slots=total,integer_width_windows=len(data))
