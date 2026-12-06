"""Recreate the release from a verified extraction, preserving deterministic ZIP metadata."""
from hashlib import sha256
from pathlib import Path
import sys
from zipfile import ZIP_DEFLATED,ZipFile,ZipInfo
from verify_saito_v14 import manifest

def main(dest):
    root=Path(__file__).resolve().parent
    names=sorted([*manifest(),'SHA256SUMS.txt'])
    assert not dest.is_relative_to(root) and not dest.exists()
    with ZipFile(dest,'x',compression=ZIP_DEFLATED,compresslevel=7) as writer:
        for name in names:
            member=ZipInfo(root.name+'/'+name,(2026,12,5,0,0,0))
            member.compress_type=ZIP_DEFLATED;member.external_attr=0o100644<<16
            writer.writestr(member,(root/name).read_bytes(),compresslevel=7)
    print(sha256(dest.read_bytes()).hexdigest())
if __name__=='__main__':main(Path(sys.argv[1]).resolve())
