from pathlib import Path,PurePosixPath
from zipfile import ZipFile
from hashlib import sha256
import sys
ROOT=Path(__file__).resolve().parent
SPEC='Saito_Cloud_Mission_v19_OneSidedChiralCollars_ProspectiveSelbergBreach_WheeledWick_W210Onset.md'
COMP='Saito_v19_Companion_Resources_Bundle.zip'
PARENT='Saito_v18_Legendre_SpeciesLeakage_SharedSquareRayleigh_ReorderedWick_W30Break_Research.zip'
PINS=['67d7c6f7f175fa3bea72d830fb0471bfbc5cffdfdd214c910129d966f2441436','2c64506b5b684db43cfa359e2e6f1cfe1ecef37849300c93af765da3a8bd7782','7b0cb4289e27fa8c1a1488a167dab7e063b88a86d8273b6fd27a938e3a92b0ea']
def digest(b):return sha256(b).hexdigest()
def check():
    src=ROOT/'inputs'
    for f,h in zip((SPEC,COMP,PARENT),PINS):assert digest((src/f).read_bytes())==h,f
    for f,tail,n in [(COMP,'MANIFEST_SHA256.txt',32),(PARENT,'SHA256SUMS.txt',994)]:
        with ZipFile(src/f) as z:
            names=set(z.namelist());m=next(s for s in names if s.endswith('/'+tail) or s==tail)
            prefix=m[:-len(tail)];entries={};data=z.read(m)
            for l in data.decode().splitlines():
                if not l.strip() or l.startswith('#'):continue
                h,p=l.split(maxsplit=1);p=p.strip();assert not PurePosixPath(p).is_absolute() and '..' not in PurePosixPath(p).parts
                assert p not in entries;entries[p]=h
            assert len(entries)==n,(m,len(entries))
            assert {prefix+k for k in entries}|{m}=={s for s in names if not s.endswith('/')}
            for p,h in entries.items():assert digest(z.read(prefix+p))==h,p
            if f==COMP:assert z.read('mission/'+SPEC)==(src/SPEC).read_bytes()
            print(f'{n}/{n} '+f+' manifest '+digest(data),flush=True)
if __name__=='__main__':check()
