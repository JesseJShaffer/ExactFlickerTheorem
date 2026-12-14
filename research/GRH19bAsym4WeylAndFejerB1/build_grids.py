"""Reconstruct the survey's integer inputs, without importing any status flags."""
import sys
from pathlib import Path
import json
sys.path.insert(0,str(Path('../v3_45A_GRH_Boxes_Weil_Survey2_Lab').resolve()))
import probe_v3_45A_grh_boxes_weil_survey2 as src

def dipole_inputs(g, bank):
    """Keep components before rounding, on one common binary grid."""
    u,h = g.unit,g.horizon//20
    t = -g._log_unit_exact(u-g.exp_grid(-4*h))
    cells = [[0,4*(g.log_int(cond)-g.offset+t)//3,0,0] for cond in (1,4)]
    def shape(y):
        v=y*u//h
        return 2*g.b3(v)-g.b3(v-18*u)-g.b3(v+18*u)
    for tile in (0,1,16,17,18,19):
        for y,w in g.quad(h,tile,9):
            v=shape(y)
            f=v*g.cos_grid(20*y)//u
            cells[0][0]+=4*w*f*g.cosh_grid(y//2)//(u*u)
            e=g.exp_grid(-2*y)
            for row,j in zip(cells,(1,3)):
                row[1]+=2*w*((4*u//3 if tile<2 else 0)*e-f*g.exp_grid(-j*y//2))//(u*(u-e))
                row[3]+=4*w*v*g.cosh_grid(y//10)*(u+g.cos_grid(40*y))//(u*u*u)
    for y,w,chi in g.prime_powers(bank):
        if 2*h<=y<=16*h:
            continue
        z=w*shape(y)*g.cos_grid(20*y)//(u*u)
        for row,sgn in zip(cells,chi):
            row[2]+=z*sgn
    return dict(grid=u,rows=cells)

def build():
    bank = src.extend_bank_lead(9699690)
    obj = src.ExactWeilGrid(9699690,bits=96,fast_log=True)
    result = {'dipoles':dipole_inputs(obj,bank)}
    for order in (1,3):
        _,_,rows = obj.build_compact_bspline_gram(bank,10,order=order,precision=1000000000,
            pole_scale=10000000,**({'diag_sub_unit':0} if order==1 else {}))
        for kind,raw,arch,pole in rows:
            result[f'{kind}_{order}'] = dict(raw=raw,arch=arch,pole=pole or [])
    return json.dumps(result,sort_keys=True,indent=1)+'\n'

if __name__ == '__main__':
    Path('grid_inputs.json').write_text(build())
