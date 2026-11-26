"""Complete exact-GMP replay of the 11! stride-420 grid."""
from time import perf_counter

import numpy as np

from b8_common import run,unpack
from b8_t2 import factory,certificate


def build(config,custody):
    N,d=config['N'],config['delta']
    meta,E,lp,bank=factory(N,d,'native')
    del lp
    start=perf_counter()
    cells,summaries,rows=certificate(meta,E,bank,True,(420,),range(2,421,2))
    assert all(r['method']=='integer_convolution' for r in cells)
    return {'frame':meta,'cells':cells,'summary':summaries},rows,round(perf_counter()-start,3)


def audit(config,res,state):
    m,e,lp,bank=factory(config['N'],config['delta'],'audit')
    errors=int(m!=res['frame'])
    O=unpack(m['OMC'])
    for r in res['cells']:
        i=(r['E0']-m['H'])//2-1
        W=O[i::210,6]
        for result in r['channels'].values():
            c=result['c']
            error=sum((int(x)-c)**2 for x in W)
            errors+=int(len(W)!=r['J'] or error!=result['verified_Ec'])
    return {'audited_stride_420_cells':len(res['cells']),'rebuild_crt_seconds':state,
            'audited_frame_targets':len(e),'soundness_violations':errors}


if __name__=='__main__':
    run('b8_t2_stride420',build,audit,{'N':11,'delta':5040},{'N':11,'delta':120})
