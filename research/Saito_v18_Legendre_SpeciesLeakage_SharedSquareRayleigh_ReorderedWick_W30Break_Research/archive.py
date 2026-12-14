"""Canonical flat ZIP encoding and manifest for the release."""
from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile,ZipInfo,ZIP_DEFLATED
import sys
NAME='Saito_v18_Legendre_SpeciesLeakage_SharedSquareRayleigh_ReorderedWick_W30Break_Research'
def files(root):
    return sorted((p for p in root.rglob('*') if p.is_file() and '__pycache__' not in p.parts and p.suffix!='.pyc'),key=lambda p:p.relative_to(root).as_posix())
def digest(path):
    with path.open('rb') as f:
        h=sha256()
        for chunk in iter(lambda:f.read(2**20),b''):h.update(chunk)
        return h.hexdigest()
def manifest(root):
    return ''.join(digest(p)+'  '+p.relative_to(root).as_posix()+'\n' for p in files(root) if p.relative_to(root).as_posix()!='SHA256SUMS.txt')
def pack(root,out):
    with ZipFile(out,'w',compression=ZIP_DEFLATED,compresslevel=5) as z:
        for p in files(root):
            info=ZipInfo(NAME+'/'+p.relative_to(root).as_posix(),(1980,1,1,0,0,0))
            info.create_system=3;info.external_attr=(0o100644<<16);info.compress_type=ZIP_DEFLATED
            z.writestr(info,p.read_bytes(),compresslevel=5)
if __name__=='__main__':
    root=Path(__file__).resolve().parent
    (root/'SHA256SUMS.txt').write_text(manifest(root))
    out=Path(sys.argv[1]).resolve();pack(root,out);print(digest(out),out.name)
