"""Build each forecast exclusively from its own read-only source tree."""
import ctypes, errno, hashlib,json,os,shutil,subprocess,sys
from pathlib import Path
from tempfile import TemporaryDirectory
from concurrent.futures import ThreadPoolExecutor
sys.set_int_max_str_digits(0)
ROOT=Path(__file__).resolve().parent
LANES=('w1','w2','w3','w4')
def digest(b):return hashlib.sha256(b).hexdigest()
def allowlist(lane):
    return sorted(p.relative_to(ROOT).as_posix() for p in (ROOT/lane).rglob('*') if p.is_file() and not p.is_symlink() and '__pycache__' not in p.parts and p.suffix not in ('.pyc','.md'))
def socket_filter(path):
    # libseccomp resolves syscall IDs on the active architecture.
    lib=ctypes.CDLL('libseccomp.so.2');lib.seccomp_init.restype=ctypes.c_void_p
    ctx=ctypes.c_void_p(lib.seccomp_init(0x7fff0000))
    assert ctx
    for name in (b'socket',b'connect',b'bind',b'listen',b'accept',b'accept4'):
        nr=lib.seccomp_syscall_resolve_name(name)
        if nr>=0:assert lib.seccomp_rule_add(ctx,0x00050000|errno.EPERM,nr,0)==0
    with path.open('wb') as out:assert lib.seccomp_export_bpf(ctx,out.fileno())==0
    lib.seccomp_release(ctx)
def lane_run(lane,dest):
    expected=json.loads((ROOT/'source_allowlist.json').read_bytes())[lane] if (ROOT/'source_allowlist.json').exists() else allowlist(lane)
    assert expected==allowlist(lane)
    with TemporaryDirectory() as room:
        loc=Path(room); src=loc/'src';out=loc/'out';out.mkdir();src.mkdir()
        for rel in expected:
            assert rel.startswith(lane+'/') and 'preflight' not in rel and '/post/' not in rel
            p=src/rel;p.parent.mkdir(exist_ok=True,parents=True);shutil.copyfile(ROOT/rel,p)
        (src/'forecasts').mkdir()
        cmd=['bwrap','--die-with-parent','--unshare-pid','--clearenv']
        for p in ('/usr','/bin','/lib','/lib64','/etc'):
            cmd+=['--ro-bind',p,p]
        cmd+=['--proc','/proc','--dev','/dev','--tmpfs','/tmp','--ro-bind',str(src),'/mission','--bind',str(out),'/mission/forecasts','--chdir','/mission']
        for k,v in dict(PATH='/usr/local/bin:/usr/bin:/bin',PYTHONPATH='/mission',PYTHONHASHSEED='0',PYTHONDONTWRITEBYTECODE='1',LC_ALL='C',OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',MKL_NUM_THREADS='1',HOME='/tmp',TMPDIR='/tmp').items():cmd+=['--setenv',k,v]
        pre='for p in /workspace /mnt/data /mission/inputs /mission/post /mission/receipts /mission/preflight_audit_only; do test ! -e "$p" || exit 74; done; touch /mission/prohibited-write 2>/dev/null && exit 75; exec "$@"'
        entry=['/usr/bin/python3','-B']+(['-m','w1.forecast'] if lane=='w1' else [lane+'/forecast.py','/mission/forecasts'])
        policy=loc/'filter';socket_filter(policy)
        with policy.open('rb') as fd:
            subprocess.run(cmd+['--seccomp',str(fd.fileno()),'/bin/sh','-c',pre,'room']+entry,pass_fds=(fd.fileno(),),check=True)
        numbers=(2*LANES.index(lane)+1,2*LANES.index(lane)+2)
        assert sorted(p.name for p in out.glob('F*.json'))==[f'F{i}.json' for i in numbers]
        dest.mkdir(exist_ok=True,parents=True)
        for i in numbers:
            p=out/f'F{i}.json';v=json.loads(p.read_bytes());assert v['target_label_queries']==0 and v['evidence_class']=='PROSPECTIVE_SEALED'
            shutil.copyfile(p,dest/p.name)
        return {r:digest((src/r).read_bytes()) for r in expected}
def aggregate(dest):
    lines=[]
    for i in range(1,9):
        path=f'forecasts/F{i}.json';data=(dest/path).read_bytes();x=json.loads(data)
        assert x['evidence_class']=='PROSPECTIVE_SEALED' and x['target_label_queries']==0
        lines.append(digest(data)+'  '+path+'\n')
    raw=''.join(lines).encode();f=dest/'FORECAST_COMMITMENTS.txt'
    if f.exists():assert f.read_bytes()==raw
    else:
        pending=f.with_suffix('.pending');pending.write_bytes(raw);pending.replace(f)
    return digest(raw)
def run(dest):
    with ThreadPoolExecutor(4) as pool:
        jobs={l:pool.submit(lane_run,l,dest/'forecasts') for l in LANES}
        sources={l:j.result() for l,j in jobs.items()}
    listed=''.join(h+'  '+p+'\n' for l in LANES for p,h in sorted(sources[l].items()))
    assert (ROOT/'PROSPECTIVE_INPUTS.txt').read_text()==listed
    return aggregate(dest)
if __name__=='__main__':
    if len(sys.argv)>1 and sys.argv[1] in LANES:
        lane=sys.argv[1]; result=lane_run(lane,ROOT/'forecasts');print(json.dumps(result,sort_keys=True))
    else:print(run(ROOT))
