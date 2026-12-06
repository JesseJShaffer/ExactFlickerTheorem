"""Deterministic release formatting, portable relative members and fixed metadata."""
from pathlib import Path
from zipfile import ZipFile,ZipInfo,ZIP_DEFLATED
from forecast_room import digest
import sys
NAME='Saito_v17_Legendre_ProspectiveCollar_SelbergGap_SignedWick_CubeTail_Research'
def files(root):
    result=[]
    for p in sorted(root.rglob('*')):
        rel=p.relative_to(root)
        if rel.parts[:2] in (('selberg_w2','cells'),('selberg_w2','certs')):continue
        if '__pycache__' in rel.parts or p.suffix=='.pyc':continue
        assert not p.is_symlink()
        if p.is_file():result.append((rel.as_posix(),p))
    return result
def checksums(root):
    return ''.join(f'{digest(p)}  {name}\n' for name,p in files(root) if name!='SHA256SUMS.txt')
def pack(root,out):
    with ZipFile(out,'w',compression=ZIP_DEFLATED,compresslevel=9) as z:
        for name,p in files(root):
            zi=ZipInfo(NAME+'/'+name,(2000,1,1,0,0,0))
            zi.create_system=3;zi.external_attr=0o100644<<16
            z.writestr(zi,p.read_bytes(),compress_type=ZIP_DEFLATED,compresslevel=9)
if __name__=='__main__':pack(Path(__file__).resolve().parent,Path(sys.argv[1]))
