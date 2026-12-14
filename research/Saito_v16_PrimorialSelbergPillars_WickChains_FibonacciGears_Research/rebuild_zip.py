"""Rebuild the exact release bytes, using fixed entry metadata and lexical order."""
import sys
from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile,ZipInfo,ZIP_DEFLATED
ROOT=Path(__file__).resolve().parent
NAME='Saito_v16_PrimorialSelbergPillars_WickChains_FibonacciGears_Research'
def rebuild(dest):
    dest=Path(dest).resolve()
    if dest.is_relative_to(ROOT):raise ValueError('Choose a ZIP path outside the extraction.')
    names=['SHA256SUMS.txt']+[ln.split('  ',1)[1] for ln in (ROOT/'SHA256SUMS.txt').read_text().splitlines()]
    assert len(names)==len(set(names))
    with ZipFile(dest,'w') as z:
        for name in sorted(names):
            info=ZipInfo(NAME+'/'+name,date_time=(2020,1,1,0,0,0));info.compress_type=ZIP_DEFLATED
            info.create_system=3;info.external_attr=0o100644<<16
            z.writestr(info,(ROOT/name).read_bytes(),compresslevel=7)
    return sha256(dest.read_bytes()).hexdigest()
if __name__=='__main__':print(rebuild(sys.argv[1]))
