"""Hierarchical source-only forecasts. No target-label interface is provided."""
from array import array
from base64 import b85encode
from itertools import accumulate
from math import gcd, isqrt
from pathlib import Path
import json
import sys
import zlib

PAIRS=((6,30),(6,210),(30,210),(30,720),(210,2310),(6,36),(30,900))
SCALES=(100_000,316_227,1_000_000,3_162_277,10_000_000,31_622_776,
        100_000_000,316_227_766,999_900_000)
SHELLS=(256,512,1024,2048,4096,8192,16384,31621,31622)
X=10**9

def prior_sources(upper,left):
    top=isqrt(upper)
    if top>=left:
        raise ValueError('source bank enters target')
    # Generate only the strictly earlier source segment.
    bank=bytearray([1])*(top+1)
    bank[:2]=bytes(2)
    for q in range(2,isqrt(top)+1):
        if bank[q]:
            bank[q*q::q]=bytes((top-q*q)//q+1)
    return [q for q in range(2,top+1) if bank[q]]

def validate_request(queries,source_end,target_start):
    if queries != 0 or source_end>=target_start:
        raise ValueError('target data requested before seal')

def packed(numbers):
    data=array('H',numbers)
    if sys.byteorder!='little': data.byteswap()
    return b85encode(zlib.compress(data.tobytes(),9)).decode('ascii')

def all_scores(live,w):
    prefix=[0,*accumulate(live)]
    width=len(live)
    # One score per physical starting index in the interval, offset-major
    # ranking c is recovered from ordinal start delta+c*w.
    return packed(prefix[min(i+w,width)]-prefix[i] for i in range(width))

def predict(w,anchor,j,mode,n=None):
    origin=j*anchor+mode if n is None else n*n+1
    width=anchor if n is None else 2*n
    hi=origin+width-1
    ps=prior_sources(hi,origin)
    validate_request(0,isqrt(hi),origin)
    # Source coordinates always refer to the physical coordinate grid.
    arrays=[bytearray([1])*width for _ in range(3)]
    first_u=(origin-mode)//w
    for q in ps:
        source_wave=(q-mode)//w
        if source_wave>=first_u:
            raise ValueError('source not born in earlier wave')
        # x = u*W + r on the native 0idx grid. The promoted copy at
        # U*W+a has U == -a/W (mod q) if q does not divide W.
        def mark(mask):
            mask[start::q]=bytes((width-1-start)//q+1)
        start=max((-origin)%q,q*q-origin)
        if start>=width: continue
        k,r=divmod(origin+start,q)
        t,slot=divmod(origin+start-mode,w)
        assert (t*w+slot+mode)==q*k+r and r==0
        assert origin+start>=q*q
        upper_u=(origin+start-mode)//w
        assert source_wave*source_wave*w<=upper_u
        if n is None and anchor%q==0 and w%q:
            a=(origin+start)%w
            copy=((origin+start)-a)//w
            assert copy%q==(-a*pow(w,-1,q))%q
        prefix=(w%q==0 or (n is None and anchor%q==0))
        if prefix: mark(arrays[0])
        if prefix or source_wave<=1: mark(arrays[1])
        mark(arrays[2])
    if n is None:
        assert all(anchor%q==0 for q in ps if w%q==0)
    assert isqrt(hi)<origin and first_u>0
    return dict(W=w,A=anchor if n is None else None,j=j,N=n,conv=('1idx' if mode else '0idx'),
                lo=origin,hi=hi,bank_limit=isqrt(hi),source_count=len(ps),
                max_source_birth_wave=max((q-mode)//w for q in ps),
                min_target_subwave=first_u,
                score_arrays=[all_scores(a,w) for a in arrays])

def emit(path,data):
    path.write_text(json.dumps(dict(evidence_class='PROSPECTIVE_SEALED',target_label_queries=0,**data),
                               separators=(',',':'),sort_keys=True)+'\n')
def main(dest):
    dest.mkdir(exist_ok=True,parents=True)
    forecasts=[]
    for w,a in PAIRS:
        js=sorted({k//a+d for k in SCALES for d in (0,1,2)})
        for j in js:
            for mode in (0,1):
                forecasts.append(predict(w,a,j,mode))
    for w in (6,30,210):
        for n in SHELLS:
            forecasts.append(predict(w,None,None,0,n))
    emit(dest/'F5.json',dict(bank_rule='prime sources through isqrt(hi), strictly before all target addresses',
        channels=['wheel_and_promoted_primes','plus_early_birth_waves_0_1','all_admissible_earlier_sources'],
        ranking='Sort descending by count, then ascending internal index. Numeric tie ranks in evaluation are averaged.',
        encoding='Each of 3 arrays: ASCII Base85 of zlib-packed little-endian unsigned 16-bit integers, one per starting displacement i from lo; score covers [lo+i,min(hi,lo+i+W-1)]. Each offset δ uses i=δ+cW.',
        sample='Three consecutive macros at each of nine arithmetic scales for each pair, both coordinate conventions; nine selected Legendre shells for each W.',
        forecast_cells=forecasts))
    emit(dest/'F6.json',dict(X=X,pairs=PAIRS,conventions=['0idx','1idx'],j_min=1,
        checkpoints=[10**i for i in range(3,10)],shell_top_N=31622,extension_high=(31623)**2-1,
        offsets='Aligned partition includes final partial shell cell. Nonzero shifts use all complete W-wide windows wholly inside the same macro/shell; discarded edge fragments do not contribute to a run.',
        zero_run_equivalence='R(0)=ceil(length/W) iff empty macro. For a rectangle of length ΓW a nonzero internal shift has at most Γ−1 complete cells. On a nondivisible shell any shifted complete-window count is at most floor(length/W). Thus max over these shifts also equals Γ iff the macro is empty.',
        maximum='For δ unrestricted, the longest run of contiguous empty full-width cells is floor(longest contiguous prime-free physical interval/W). Include the aligned run with the final short cell separately.',
        forecast='The two empty-macro equivalences hold on all listed domains. Full earlier-source score equals the prime count on the chosen forecast intervals because all sources through isqrt(hi) are strictly earlier, and hi<(isqrt(hi)+1)^2. Earlier-source eligibility is also checked by wave index and square cone.'))
if __name__=='__main__':
    main(Path(sys.argv[1]))
