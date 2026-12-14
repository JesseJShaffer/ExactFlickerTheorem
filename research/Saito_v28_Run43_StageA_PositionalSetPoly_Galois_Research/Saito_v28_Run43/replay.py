"""Source-only reconstruction of the measured v28 discrete scope."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib,shutil,subprocess,sys
ROOT=Path(__file__).resolve().parent
SCRIPTS=('fapa.py','deep.py','advance_fapa.py','bands_galois.py','linear_receiver.py','wset.py')
RECEIPTS=('controls.json','shells_contiguous.json','shells_deep_small.json','shells_deep_large.json','advance_arcs.json','cubic_bands.json','galois.json','linear_receiver.json','wset.json')
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def one():
    with TemporaryDirectory() as tmp:
        r=Path(tmp);r.joinpath('results').mkdir()
        for name in SCRIPTS+('source_clock.cpp',):shutil.copyfile(ROOT.joinpath(name),r.joinpath(name))
        for name in SCRIPTS:
            subprocess.run([sys.executable,'-B',name],cwd=r,stdout=subprocess.DEVNULL,check=True)
            print(name,'PASS',flush=True)
        return {n:digest(r.joinpath('results',n)) for n in RECEIPTS}
if __name__=='__main__':
    first=one();second=one()
    assert first==second
    original={n:digest(ROOT.joinpath('results',n)) for n in RECEIPTS}
    assert first==original,[(n,first[n],original[n]) for n in RECEIPTS if first[n]!=original[n]]
    ROOT.joinpath('CLEAN_REPLAY.txt').write_text('Two fresh source-only directories, both reconstructed all nine implemented discrete receipts. Both match the retained receipts. Same container/toolchain; no external inputs. Not a replay of unimplemented W2 or unrun full large bilateral/advance scopes.\n'+''.join(v+'  results/'+n+'\n' for n,v in sorted(first.items())))
    print('9/9 byte-identical in both fresh replays, and matches original',flush=True)
