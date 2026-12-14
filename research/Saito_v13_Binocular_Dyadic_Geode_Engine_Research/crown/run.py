"""Regenerate Ratchet-Wing and cross-shell finite receipts from integer source geometry."""
import argparse
import json
from pathlib import Path
from bounds import histogram_law,safeguards,scan
from moments import full_census,recon
from sparse_law import check_law,frontier
from tables import render


def generate():
    safeguards()
    models=json.loads(Path(__file__).with_name('canonical_laws.txt').read_text())
    forged=json.loads(json.dumps(models['200']))
    key=next(iter(forged['base']))
    forged['base'][key]='2'
    try:check_law(200,forged)
    except AssertionError:pass
    else:raise AssertionError('mutated probability capacity passed')
    single={}
    for n in (128,256,512,1024,2048,4096,8192):
        controls={name:scan(n,2*n,name) for name in ('W0','W1')}
        single[n]={'evidence_class':'CERTIFIED_FINITE','single_controls':controls,'ramp_rows':[]}
        for denominator in (8,4,2):
            R=n//denominator
            single[n]['ramp_rows'].append({'evidence_class':'CERTIFIED_FINITE','R':R,
                'support':scan(n,2*n,'crown',R),'full_polynomials':full_census(n,R)})
    cross={}
    for n in (100,250,500,1000,2000):
        rows={}
        for name in ('W0','W1'):
            rows[name]={'single_Q2':scan(n,2*n,name),'union_Q2':scan(n,2*n,name,coupled=True),
                        'union_Q4':scan(n,4*n,name,coupled=True)}
            assert rows[name]['union_Q4']['physical_piece_ends']==[[n*n+1,n*n+2*n],[(n+1)**2+1,(n+2)**2-1]]
        duals=[histogram_law(n,Q) for Q in (2*n,4*n)]
        boundaries=[frontier(n,Q,rows['W0'][tag],law) for Q,tag,law in zip((2*n,4*n),('union_Q2','union_Q4'),duals)]
        cross[n]={'canonical_frontiers':boundaries,'evidence_class':'CERTIFIED_FINITE','union_cardinality':4*n+2,'seam_excluded':(n+1)**2,
            'tables':rows,'certified_duals':duals}
    return {'evidence_class':'CERTIFIED_FINITE','head_full_error':53,
        'recon_all_modulus_bands':recon(),'single':single,'cross':cross}

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--write',action='store_true')
    args=ap.parse_args()
    dst=Path(__file__).with_name('receipt.json')
    data=generate()
    raw=(json.dumps(data,sort_keys=True,separators=(',',':'))+'\n').encode()
    files={'receipt.json':raw,**render(data)}
    for filename, content in files.items():
        path=dst.with_name(filename)
        if args.write:path.write_bytes(content)
        else:assert path.read_bytes()==content
