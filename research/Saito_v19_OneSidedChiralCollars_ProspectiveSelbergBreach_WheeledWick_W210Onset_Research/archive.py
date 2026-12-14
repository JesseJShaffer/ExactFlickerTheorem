"""Canonical archive, fixed ordering, permissions, method and member times."""
from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile,ZipInfo,ZIP_DEFLATED,ZIP_STORED
NAME='Saito_v19_OneSidedChiralCollars_ProspectiveSelbergBreach_WheeledWick_W210Onset_Research'
def files(root):
    return sorted(p for p in root.rglob('*') if p.is_file() and '__pycache__' not in p.parts and p.suffix!='.pyc')
def digest(p):
    with open(p,'rb') as stream:
        h=sha256()
        while block:=stream.read(1<<20):h.update(block)
        return h.hexdigest()
def manifest(root):
    return ''.join(digest(p)+'  '+p.relative_to(root).as_posix()+'\n' for p in files(root) if p!=root/'SHA256SUMS.txt')
def pack(root,path):
    import shutil
    with ZipFile(path,'w',compression=ZIP_DEFLATED,compresslevel=6) as z:
        for f in files(root):
            k=f.relative_to(root).as_posix();info=ZipInfo(NAME+'/'+k,(1980,1,1,0,0,0))
            info.create_system=3;info.external_attr=0o100644<<16
            info.compress_type=ZIP_STORED if f.suffix in ('.zip','.gz','.xz','.zlib') else ZIP_DEFLATED
            info._compresslevel=6
            with z.open(info,'w') as dest,f.open('rb') as src:shutil.copyfileobj(src,dest,1<<20)
