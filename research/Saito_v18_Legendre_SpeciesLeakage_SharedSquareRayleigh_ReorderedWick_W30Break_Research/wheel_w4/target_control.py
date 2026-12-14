from pathlib import Path
from hashlib import sha256
from math import prod
import json,subprocess,tempfile,os,sys,resource
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
def binary():
    src=HERE/'target.cpp';f=Path(tempfile.gettempdir())/('v18_target_'+sha256(src.read_bytes()).hexdigest()[:16])
    if not f.exists():
        with tempfile.TemporaryDirectory() as tmp:
            exe=Path(tmp)/'test';subprocess.run(['g++','-O3','-std=c++17',str(src),'-o',str(exe)],check=True);os.replace(exe,f)
    return str(f)
def targets(ns):
    for ln in (ROOT/'FORECAST_COMMITMENTS.txt').read_text().splitlines():
        h,p=ln.split();assert (ROOT/p).is_file() and sha256((ROOT/p).read_bytes()).hexdigest()==h
    assert len((ROOT/'FORECAST_COMMITMENTS.txt').read_text().splitlines())==8
    ns=sorted(set(ns));data=[subprocess.check_output([binary(),mode,*map(str,ns)],text=True)for mode in ('lpf','nibble')]
    assert data[0]==data[1]
    out=[]
    for n,row in zip(ns,data[0].splitlines(),strict=True):
        nn,c,q,s,bad,first,*f=map(int,row.split());assert nn==n and s<=c//10
        if bad:assert prod(f)==first and min(f)>q and n*n<first<=n*n+2*n and len(f)>=3
        out.append(dict(N=n,C=c,q90=q,strict_tail=s,strict_bad=bad,first_bad=first,first_factors=f,
                        cube_margin=q**3-n*n-2*n))
    return out
def main(ns):
    if not ns:ns=[32,32768,112707,262144,1057596,2000000,2438993,2874846,3500000]
    if (HERE/'extra_targets.txt').exists():ns.extend(map(int,(HERE/'extra_targets.txt').read_text().split()))
    rows=targets(ns)
    def limits():resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    mutant=subprocess.run([binary(),'mutate','32768'],capture_output=True,text=True,preexec_fn=limits)
    assert mutant.returncode and 'independent LPF rejects altered nibble before emission' in mutant.stderr and not mutant.stdout
    out=dict(evidence_class='RETROSPECTIVE_CONTROL',rows=rows,all_numeric_fields_match=True,
             methods=['odd-slot first-factor table with multiplicity flag','four-bit distinct sieving-prime counter, first-hit histogram and ordered factor-product search'],
             mutation=dict(N=32768,changed_nibbles=1,checker='independent LPF population',rejected=True,bounds_emitted=0))
    (ROOT/'receipts/wheel_target_controls.json').write_text(json.dumps(out,sort_keys=True,separators=(',',':'))+'\n')
if __name__=='__main__':main(list(map(int,sys.argv[1:])))
