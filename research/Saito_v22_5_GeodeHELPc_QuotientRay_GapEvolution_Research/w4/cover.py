"""Extend the verified prime-cover chain. Every selected anchor has a recursive order proof."""
import argparse,gzip,io,json
from math import gcd, prod
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile
from order import make_prime_certificates,verify_prime_certificates,verify as check_gap
from parent_bridge import verify as check_bridge

ROOT=Path(__file__).resolve().parents[1]
OLD=100000000000010000881
SPAN=2**26
G=1586
B=prod([3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113])
def candidate(n):
    if gcd(B,n)>1:return False
    k=n-1;s=(k&-k).bit_length()-1;d=k>>s
    for a in (2,3,5):
        w=pow(a,d,n)
        if w in (1,n-1):continue
        for _ in range(s-1):
            w=w*w%n
            if w==n-1:break
        else:return False
    return True
def generate():
    a=[OLD]
    while a[-1]<OLD+SPAN:
        v=a[-1]+G-2
        while v>a[-1] and not candidate(v):v-=2
        if v<=a[-1]:raise ValueError('no bridge')
        a.append(v)
    return dict(anchors=a,orders=make_prime_certificates(a))
def verify(data):
    a=data['anchors'];valid=verify_prime_certificates(data['orders'])
    assert a[0]==OLD and a[-1]>=OLD+SPAN and set(a)<=valid
    gaps=[b-c for c,b in zip(a,a[1:])]
    assert min(gaps)>0 and max(gaps)<G
    return dict(anchors=len(a),first=a[0],last=a[-1],extension=a[-1]-a[0],
                min_step=min(gaps),max_step=max(gaps),order_nodes=len(valid),strict_upper_step=G)
def verify_old():
    old=ROOT/'inputs/Saito_v21_5_Gap_Evolution_Research.zip'
    with ZipFile(old) as z:
        def data(name):return z.read(next(p for p in z.namelist() if p.endswith('/'+name)))
        with TemporaryDirectory() as td:
            fn=Path(td)/'anchors.json';fn.write_bytes(data('bridge/anchors.json'));v=check_bridge(fn)
            assert int(json.loads(fn.read_bytes())['anchors'][-1])==OLD
        gap=check_gap(json.loads(data('search/gap1586_certificate.json')))
    return {'prior_lower_cover':v,'prior_upper':gap}
def main():
    p=ROOT/'receipts/w4_anchor_orders.json.gz'
    ap=argparse.ArgumentParser();ap.add_argument('--build',action='store_true');opt=ap.parse_args()
    if opt.build:
        data=generate(); encoded=(json.dumps(data,sort_keys=True,separators=(',',':'))+'\n').encode()
        with p.open('wb') as f,gzip.GzipFile(filename='',fileobj=f,mode='wb',mtime=0,compresslevel=6) as gz:gz.write(encoded)
    result=verify(json.loads(gzip.decompress(p.read_bytes())))
    result.update(verify_old())
    (ROOT/'receipts/w4_cover.json').write_text(json.dumps(result,sort_keys=True,indent=2)+'\n')
    print(result['last'],result['order_nodes'])
if __name__=='__main__':main()
