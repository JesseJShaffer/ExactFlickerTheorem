"""Bounded independent replay, separate from the full heavy replay."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib,shutil,subprocess,sys,json
ROOT=Path(__file__).resolve().parent
FILES=('fapa.py','deep.py','advance_fapa.py','bands_galois.py','linear_receiver.py','wset.py','source_clock.cpp','focused_replay.py')
def controls():
    from fapa import prime_bank, exact_window, key, signed_coeff, save
    from wset import independent_gpf
    from bands_galois import cubic_source_bands,galois
    from linear_receiver import bilateral,mark_sets
    bank=prime_bank(100000);out={'gpf':[],'cubic':[],'bilateral':[]}
    for A in (24,120,840):
        for q0 in (5,7):
            U=q0*q0*q0*q0-1
            row,R,rr,hits=exact_window(q0,U,q0,bank,A)
            p={key(A,n):(v['sp'],v['rsc'],v['lpf'],v['gpf'],v['chi4'],signed_coeff(A,n)) for n,v in rr.items()}
            assert p==independent_gpf(q0,U,q0,A,bank)
            m,_,_=mark_sets(A,rr,hits,q0,U);out['gpf'].append(m)
    for N in (128,1024,10000):out['cubic'].append(cubic_source_bands(N,bank))
    for E,q0 in ((720,7),(30030,17)):
        r,_=bilateral(E,q0,E//2,bank,q0,840);out['bilateral'].append(r)
    out['galois']=galois(bank,100000)
    save('focused',out)
def run():
    with TemporaryDirectory() as tmp:
        r=Path(tmp);r.joinpath('results').mkdir()
        for name in FILES:shutil.copyfile(ROOT.joinpath(name),r.joinpath(name))
        subprocess.run([sys.executable,'-B','focused_replay.py','controls'],cwd=r,check=True,stdout=subprocess.DEVNULL)
        return r.joinpath('results','focused.json').read_bytes()
if __name__=='__main__':
    if len(sys.argv)>1:controls()
    else:
        first=run();second=run();assert first==second
        ROOT.joinpath('results','focused.json').write_bytes(first)
        ROOT.joinpath('CLEAN_REPLAY.txt').write_text('Full heavy source-only replay: INCOMPLETE (timeout after fapa.py, deep.py, advance_fapa.py and bands_galois.py completed in the first fresh directory; no final digest comparison). Two bounded fresh source-only replays: PASS, byte-identical focused.json; includes GPF reconstruction, rank-linear controls, cubic generator, E=720/30030 bilateral and Galois controls at 100000. Same environment, not a full mission replay.\n'+hashlib.sha256(first).hexdigest()+'  results/focused.json\n')
        print('Focused 2/2 replay PASS',flush=True)
