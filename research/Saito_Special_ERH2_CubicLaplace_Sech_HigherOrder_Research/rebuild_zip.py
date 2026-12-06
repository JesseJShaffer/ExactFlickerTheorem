"""Recreate the immutable mission ZIP from manifested files with fixed metadata."""
from hashlib import sha256
from pathlib import Path, PurePosixPath
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED
import argparse

ROOT=Path(__file__).resolve().parent
NAME='Saito_Special_ERH2_CubicLaplace_Sech_HigherOrder_Research'
def manifest(root):
    rows={}
    for line in (root/'SHA256SUMS.txt').read_text().splitlines():
        h,n=line.split('  ',1)
        if n in rows or '..' in PurePosixPath(n).parts or PurePosixPath(n).is_absolute():raise ValueError(n)
        rows[n]=h
    actual={p.relative_to(root).as_posix():sha256(p.read_bytes()).hexdigest()for p in root.rglob('*')if p.is_file() and p!=root/'SHA256SUMS.txt'}
    if rows!=actual or any(p.is_symlink()for p in root.rglob('*')):raise ValueError('Manifest or payload mismatch.')
    return rows
def build(root,out):
    names=manifest(root)
    if out.resolve().is_relative_to(root.resolve()):raise ValueError('Archive output must be outside the source tree.')
    with ZipFile(out,'w')as archive:
        for n in sorted([*names,'SHA256SUMS.txt']):
            info=ZipInfo(NAME+'/'+n,(1980,1,1,0,0,0));info.create_system=3;info.external_attr=0o100644<<16
            archive.writestr(info,(root/n).read_bytes(),compress_type=ZIP_DEFLATED,compresslevel=9)
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);build(ROOT,p.parse_args().output)
