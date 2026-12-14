"""Read-only room isolation and original forecast commitment."""
from pathlib import Path
from tempfile import TemporaryDirectory
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import ctypes
import errno
import json
import os
import shutil
import subprocess

ROOT = Path(__file__).resolve().parent
LANES = {"w1": (1,), "w2": (2,), "w3": (3, 4), "w4": (5, 6)}
def digest(path):
    return sha256(path.read_bytes()).hexdigest()

def network_filter(path):
    lib=ctypes.CDLL('libseccomp.so.2')
    lib.seccomp_init.restype=ctypes.c_void_p
    ctx=ctypes.c_void_p(lib.seccomp_init(0x7fff0000))
    assert ctx
    for syscall in (b'socket',b'connect',b'bind',b'listen',b'accept',b'accept4',b'socketpair'):
        nr=lib.seccomp_syscall_resolve_name(syscall)
        if nr>=0: assert lib.seccomp_rule_add(ctx,0x00050000|errno.EPERM,nr,0)==0
    with path.open('wb') as f: assert lib.seccomp_export_bpf(ctx,f.fileno())==0
    lib.seccomp_release(ctx)

def room(lane,destination):
    sources=json.loads((ROOT/'source_allowlist.json').read_text())[lane]
    with TemporaryDirectory() as temp:
        base=Path(temp)
        src=base/'src'
        out=base/'out'
        (src/'forecasts').mkdir(parents=True)
        out.mkdir()
        for rel,expected in sources.items():
            assert rel.startswith(lane+'/') and not (ROOT/rel).is_symlink()
            assert digest(ROOT/rel)==expected
            p=src/rel
            p.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(ROOT/rel,p)
        policy=base/'filter'
        network_filter(policy)
        cmd=['bwrap','--die-with-parent','--unshare-pid','--clearenv']
        for system in ('/usr','/bin','/lib','/lib64','/etc'):
            if Path(system).exists():cmd+=['--ro-bind',system,system]
        cmd+=['--dev','/dev','--proc','/proc','--tmpfs','/tmp','--ro-bind',str(src),'/mission',
              '--bind',str(out),'/mission/forecasts','--chdir','/mission']
        for key,value in dict(PATH='/usr/bin:/bin',HOME='/tmp',TMPDIR='/tmp',LC_ALL='C',PYTHONPATH='/mission',PYTHONHASHSEED='0',PYTHONDONTWRITEBYTECODE='1').items():
            cmd+=['--setenv',key,value]
        pre="""set -eu
test ! -e /workspace && test ! -e /mnt/data && test ! -e /mission/inputs && test ! -e /mission/receipts
if touch /mission/rejected 2>/dev/null; then exit 77; fi
/usr/bin/python3 -B -c 'import socket,errno
try: socket.socket()
except PermissionError as e: assert e.errno==errno.EPERM
else: raise RuntimeError("socket accessible")'
exec "$@"
"""
        with policy.open('rb') as f:
            subprocess.run(cmd+['--seccomp',str(f.fileno()),'/bin/sh','-c',pre,'room',
                           '/usr/bin/python3','-B','/mission/'+lane+'/forecast.py','/mission/forecasts'],
                           pass_fds=(f.fileno(),),check=True)
        assert sorted(p.name for p in out.iterdir())==[f'F{i}.json' for i in LANES[lane]]
        for i in LANES[lane]:
            p=out/f'F{i}.json'
            v=json.loads(p.read_bytes())
            assert v['target_label_queries']==0 and v['evidence_class']=='PROSPECTIVE_SEALED'
            shutil.copyfile(p,destination/p.name)

def seal():
    dest=ROOT/'forecasts';dest.mkdir(exist_ok=True)
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(lambda lane:room(lane,dest), LANES))
    value=''.join(digest(dest/f'F{i}.json')+f'  forecasts/F{i}.json\n' for i in range(1,7))
    p=ROOT/'FORECAST_COMMITMENTS.txt'
    if p.exists():assert p.read_text()==value
    else:
        pending=p.with_suffix('.pending')
        pending.write_text(value)
        os.replace(pending,p)
    return check()

def check():
    f=ROOT/'FORECAST_COMMITMENTS.txt'
    lines=f.read_text().splitlines()
    assert len(lines)==6
    for i,line in enumerate(lines,1):
        h,k=line.split('  ',1);assert k==f'forecasts/F{i}.json' and digest(ROOT/k)==h
        row=json.loads((ROOT/k).read_bytes())
        assert row['target_label_queries']==0 and row['evidence_class']=='PROSPECTIVE_SEALED'
    pin=ROOT/'inputs/ORIGINAL_SEAL.sha256'
    if pin.exists():assert digest(f)==pin.read_text().strip()
    return digest(f)

if __name__=='__main__': print(seal(),flush=True)
