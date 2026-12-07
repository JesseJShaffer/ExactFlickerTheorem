from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile, ZipInfo, ZIP_STORED, ZIP_DEFLATED
import shutil
NAME='Saito_v21_FirstIncidenceGaps_WaveObstruction_CausalInterference_Subwaves_Research'
def members(root):
    return sorted(p for p in root.rglob('*') if p.is_file() and '__pycache__' not in p.parts and p.suffix!='.pyc')
def digest(p):
    h=sha256()
    with p.open('rb') as f:
        while block:=f.read(1<<20):h.update(block)
    return h.hexdigest()
def manifest(root):
    return ''.join(digest(p)+'  '+p.relative_to(root).as_posix()+'\n' for p in members(root) if p!=root/'SHA256SUMS.txt')
def pack(root,dest):
    with ZipFile(dest,'w') as out:
        for p in members(root):
            z=ZipInfo(NAME+'/'+p.relative_to(root).as_posix(),(1980,1,1,0,0,0))
            z.create_system=3
            z.external_attr=0o100644<<16
            z.compress_type=ZIP_STORED if p.suffix in ('.zip','.gz') else ZIP_DEFLATED
            z._compresslevel=6
            with out.open(z,'w') as w, p.open('rb') as r: shutil.copyfileobj(r,w,1<<20)
