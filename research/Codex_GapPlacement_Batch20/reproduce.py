"""Build and replay each numeric track in fresh interpreters, preserving deterministic receipts."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import hashlib,json,os,sys,subprocess
D=Path(__file__).resolve().parent
TRACKS={
 't1': [('legendre',['t1'])],
 't2': [('twins',['t2'])],
 'twin_fibres':[('twin_owners',['t2_owners'])],
 't3a': [('adaptive',['t3_adaptive']),('depth_refinement',['t3_refinement'])],
 'dipole':[('dipoles',['t3_dipoles'])],
 'deep_desert':[('high_desert',['t3_deep_desert','t3_deep_desert_cert'])],
 'endpoints':[('certificates',['t3_m4_lean_cert','t3_lean_champions_pack'])],
 't4':[('goldbach',['t4']),('fidelity',['t4_factor_extension','fidelity'])],
 't3b':[('weil',['t3_weil','t3_weil_columns']),('horizons',['t3_horizons']),('pencils',['t3_pencils']),('precision',['t3_precision'])],
 'continuation':[('continuation',['t3_depth_columns','t3_continuation'])],
 'shadows':[('shadows',['t4_shadows'])],
 'portable':[('portable',['t3_portable'])],
 'laws':[('laws',['laws'])]}
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def group(key):
    env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',OPENBLAS_NUM_THREADS='1',TMPDIR=str(D))
    for name,outputs in TRACKS[key]:
        evidence={}
        for mode in ('first','replay'):
            args=[sys.executable,'-B',str(D/(name+'.py'))]+(['--replay'] if mode=='replay' else [])
            with (D/(name+'_'+mode+'.log')).open('wb') as log:
                subprocess.run(args,cwd=D,env=env,stdout=log,stderr=subprocess.STDOUT,check=True)
            evidence[mode]={n:sha(D/(n+'.json')) for n in outputs}
            print(key,name,mode,flush=True)
        assert evidence['first']==evidence['replay']
        (D/(name+'_custody.json')).write_text(json.dumps(evidence,sort_keys=True)+'\n')
def run():
    keys=sys.argv[1:]
    batches=([keys] if keys else [['t3b','t1','t3a','t4','t2','dipole','endpoints','deep_desert'],['laws','continuation','twin_fibres','portable','shadows']])
    for batch in batches:
        with ThreadPoolExecutor(max_workers=3) as pool:list(pool.map(group,batch))
if __name__=='__main__':run()
