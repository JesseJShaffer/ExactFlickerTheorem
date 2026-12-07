"""Shell-source geometry, auxiliary rule committed after the original v24 opening."""
from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
from math import gcd,isqrt,prod
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse,gzip,json,subprocess
from array import array
from itertools import accumulate
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
PIN='115a0f4c6ec3cc1aa15a38dcd075a22c3844676827041e3d5e5c83aabd58bcf7'
PARENT_PIN='ce16e4fc0a90acb68f6fba6a9c43b8497849eca82f5423760a3299f82ebb707e'
FAMS=('prim_first','sub_first','pronic_2isqrt','pronic_4isqrt','aligned_2isqrt','left_4isqrt')
MATCH=(5,7,1,2,9,3)
STRIDES=(0,8,16)
FIELDS=('N','family_id','lo','hi_exclusive','W','head','wide_head','Phi','Phi_wide','R_medium')+tuple(f'{k}_hold_{s}' for s in STRIDES for k in ('tail','blind','revealed_hits','head_cap','wide_cap'))
def validate_seal(base,f,pin):
    raw=(base/f).read_bytes();assert sha256(raw).hexdigest()==pin
    for line in raw.decode().splitlines():
        h,name=line.split('  ');assert sha256((base/name).read_bytes()).hexdigest()==h

def make_bank(n):
    b=bytearray(n+1)
    for p in range(2,isqrt(n)+1):
        if not b[p]:b[p*p::p]=bytes([1])*((n-p*p)//p+1)
    return [p for p in range(2,n+1) if not b[p]]

def direct(r,bank):
    n,_,lo,end,_,h,w,phi,pw,R,*stat=r
    width=end-lo
    for cap,expected in ((h,phi),(w,pw),(min(n,width),R)):
        live=bytearray([1])*width
        for q in bank:
            if q>cap:break
            start=(-lo)%q
            if start<width:live[start::q]=bytes((width-1-start)//q+1)
        assert sum(live)==expected,(n,cap)
    masks=tuple(prod(p for p in bank if p<=head) for head in (h,w))
    cand=[q for q in bank if width<q<=n]
    slopes=[]
    for j,q in enumerate(cand,1):
        a,b=(lo-1)//q,(end-1)//q
        assert b-a in (0,1)
        slopes.append((b-a,int(b>a and gcd(b,masks[0])==1),int(b>a and gcd(b,masks[1])==1)))
    for j,stride in enumerate(STRIDES):
        tail,blind,placed,c1,c2=stat[5*j:5*j+5]
        kept=[x for i,x in enumerate(slopes,1) if stride==0 or i%stride!=0]
        assert len(cand)==tail and blind==tail-len(kept)
        assert (placed,c1,c2)==tuple(sum(row[k] for row in kept)+(blind if k else 0) for k in range(3))

def summarize(raw):
    rows=raw.splitlines()
    bank=make_bank(1000000);idx={k:i for i,k in enumerate(FIELDS)}
    count=defaultdict(lambda:defaultdict(int));aggregate=defaultdict(dict);example={};setn=set();controls=0
    controls_n=set(range(2,82))|{128,1024,4096,16384,131072,1000000}
    # Retain only the necessary prime prefix for small independent controls.
    from bisect import bisect_right
    for line in rows:
        r=list(map(int,line.split()));assert len(r)==len(FIELDS)
        n,f,lo,hi,W,z,z2,phi,phiw,R,*ss=r
        fam=FAMS[f];setn.add(n);tail=ss[0]
        assert lo>n*n and hi<=(n+1)**2 and 0<=R<=phiw<=phi<=hi-lo
        if n in controls_n:
            direct(r,bank[:bisect_right(bank,n)]);controls+=1
        if n==1000000:example[fam]={k:r[j] for j,k in enumerate(FIELDS[2:],2)}
        floor_cases=[]
        for j,k in enumerate(STRIDES):
            qt,blind,placed,ch,cw=ss[5*j:5*j+5]
            assert qt==tail and (blind==tail//k if k else blind==0)
            assert 0<=blind<=cw<=ch<=placed+blind<=tail
            for name,upper,cap in [('head',ch,phi),('wide',cw,phiw),('phase_only',placed+blind,phi)]:
                floor=R-upper
                key=f'{name}_hold_{k}'
                floor_cases.append((key,floor,blind))
                if n==1000000:
                    example[fam][key]=dict(signed_lower=floor,positive_lower=max(0,floor),R_obs=str(Fraction(cap-R+upper,cap)) if cap else None)
        floor_cases.append(('raw_tail',R-tail,0))
        for cohort,lo_n,hi_n in (('all',2,1000000),('contiguous',2,16384),('contiguous_ge500',500,16384),('contiguous_ge10000',10000,16384),('extension_anchors',16385,1000000)):
            if not lo_n<=n<=hi_n:continue
            d=count[(fam,cohort)]
            d['tested']+=1;d['nonempty_tail']+=tail>0
            for key,floor,blind in floor_cases:
                g=aggregate[(fam,cohort)].setdefault(key,dict(positive=0,positive_with_nonempty_tail=0,positive_with_at_least_one_hidden_source=0,cells_with_hidden_source=0,minimum=None,first_minimum_N=None,first_eligible_miss=None,positive_with_nonempty_tail_ge2=0,positive_with_nonempty_tail_ge3=0,positive_with_nonempty_tail_ge5=0))
                g['positive']+=floor>0;g['positive_with_nonempty_tail']+=floor>0 and tail>0
                for k0 in (2,3,5):g[f'positive_with_nonempty_tail_ge{k0}']+=floor>=k0 and tail>0
                g['positive_with_at_least_one_hidden_source']+=floor>0 and blind>0;g['cells_with_hidden_source']+=blind>0
                if g['minimum'] is None or floor<g['minimum']:g['minimum']=floor;g['first_minimum_N']=n
                if tail and floor<=0 and g['first_eligible_miss'] is None:g['first_eligible_miss']=n
    assert len(rows)==len(setn)*6 and len(setn)==16389
    return dict(schema='SAITO_S24_AUX_W1_PHASE_ONLY_CAP',auxiliary_forecast_sha256=PIN,
        evidence_class='post-opening-developed, source-only finite bound; held-out sources charged before address calculation',
        target_label_queries=0,intervals=len(rows),shells=len(setn),independent_cells=controls,
        N_scope='2..16384 inclusive; 32768,65536,131072,262144,524288,1000000',columns=FIELDS,ids=FAMS,
        N1000000=example,cohorts={f:{k[1]:dict(count[k],bounds=aggregate[k]) for k in count if k[0]==f} for f in FAMS})
def opened_check(path,raw):
    # Optional external validation after source outputs are fixed.
    # W1 stores one column at a time as four byte planes of consecutive
    # unsigned differences modulo 2^32, with 999999 shell rows per plane.
    nrows=999999
    selected={j+i for j in MATCH for i in (0,12)}
    cols={}
    with gzip.open(path,'rb') as archive:
        for col in range(36):
            planes=archive.read(nrows*4);assert len(planes)==nrows*4
            if col not in selected:continue
            interleaved=bytearray(len(planes))
            for b in range(4):
                interleaved[b::4]=planes[b*nrows:(b+1)*nrows]
            delta=array('I')
            assert delta.itemsize==4
            delta.frombytes(interleaved)
            if sys.byteorder!='little':delta.byteswap()
            cols[col]=array('I',(value & 0xffffffff for value in accumulate(delta)))
        assert not archive.read(1)
    tested=0
    for b in raw.splitlines():
        n,f,_,_,_,_,_,_,_,R,*s=map(int,b.split())
        truth=cols[MATCH[f]][n-2]
        assert R==cols[MATCH[f]+12][n-2],(n,f,'medium')
        for j in range(3):
            assert R-s[5*j+4]<=truth,(n,f,j,R,s[5*j+4],truth)
        tested+=1
    result=dict(evidence_class='independent post-opening comparison to packaged W1 physical ledger',
                intervals=tested,medium_count_equalities=tested,physical_inequalities=3*tested,
                physical_archive_sha256=sha256(path.read_bytes()).hexdigest(),
                source_caps_raw_sha256=sha256(raw).hexdigest(),violations=0)
    (HERE/'OPENED_CHECK.json').write_text(json.dumps(result,sort_keys=True,indent=2)+'\n')
    print(f'Opened parity: all three widened-head bounds <= physical count on all {tested} intervals; exact medium-count agreement.')
def main():
    p=argparse.ArgumentParser();p.add_argument('--opened-control',type=Path);args=p.parse_args()
    validate_seal(ROOT,'FORECAST_COMMITMENTS.txt',PARENT_PIN);validate_seal(HERE,'AUXILIARY_COMMITMENT.txt',PIN)
    with TemporaryDirectory() as t:
        exe=Path(t)/'placement'
        subprocess.run(['g++','-std=c++17','-O3',str(HERE/'placement.cpp'),'-o',str(exe)],check=True)
        raw=subprocess.check_output([exe])
    obj=summarize(raw)
    (HERE/'RESULTS.json').write_text(json.dumps(obj,indent=2,sort_keys=True)+'\n')
    with (HERE/'source_caps.txt.gz').open('wb') as f:
        with gzip.GzipFile(filename='',mode='wb',mtime=0,fileobj=f,compresslevel=6) as z:z.write(raw)
    print(f"Auxiliary W1 verified {obj['intervals']} finite source-only wave-segment bounds; {obj['independent_cells']} independently priced cells.")
    if args.opened_control:opened_check(args.opened_control,raw)
if __name__=='__main__':main()
