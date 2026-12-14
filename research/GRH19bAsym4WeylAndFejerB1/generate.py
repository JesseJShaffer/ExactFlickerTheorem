"""Render the three certificate tables. Run without arguments to verify on-disk text."""
import json
from pathlib import Path
import sys

SURVEY=Path('../v3_45A_GRH_Boxes_Weil_Survey2_Lab')
def load():
    full=json.loads((SURVEY/'receipt_v3_45A.json').read_text())
    return [v for k,v in full.items() if k.startswith('track_')]

def cuts(a):
    lines=['def asymCut : FlagshipKernel → ℕ → AsymCut']
    for t in a['families_18_asymmetric_compression']:
        b,e=t['compressed_boxes_asym4']
        lines.append(f"  | .{t['kernel']}, {t['deg']} => ⟨{b['nLo']}, {b['nHi']}, {b['ppm']}, {e['ppm']}⟩")
    return '\n'.join(lines+['  | _, _ => ⟨0,0,0,0⟩'])

def front_data(a):
    boxes, certificates = [], []
    for t in a['d9_d10_zero_gap_front_covers']:
        d=t['deg']
        for item in t['kernels']:
            kind=item['kernel']
            cells=[]
            for u in item['boxes_optimized']:
                hull=str(list(map(tuple,u['coeff_boxes_S1e12'])))
                nodes=u['p_nodes_Q1e6']
                cells.append(f"    ⟨{u['n_lo']}, {u['n_hi']}, {hull},\n      {nodes}⟩")
            boxes.append(f"  | .{kind}, {d} => [\n"+",\n".join(cells)+"]")
            certificates.append(f"theorem ivt_{kind}_{d} : (extraFront .{kind} {d}).all (validFront {d}) = true := by rfl")
    return '\n'.join(["def extraFront : FlagshipKernel → ℕ → List Front",*boxes,
      "  | _, _ => []","",*certificates])

def projected(raw,pole):
    if not pole:
        return raw
    ix=range(1,len(raw))
    a=pole[0]
    return [[a*a*raw[i][j]-a*pole[i]*raw[0][j]-a*pole[j]*raw[i][0]+pole[i]*pole[j]*raw[0][0]
             for j in ix] for i in ix]


def bareiss(mat):
    rows=[list(row) for row in mat]
    denom=1
    for k in range(len(rows)):
        pivot=rows[k][k]
        assert pivot>0
        for i in range(k+1,len(rows)):
            for j in range(k+1,len(rows)):
                y,rem=divmod(pivot*rows[i][j]-rows[i][k]*rows[k][j],denom)
                assert rem==0
                rows[i][j]=y
        denom=pivot
    return [row[:i+1] for i,row in enumerate(rows)]



KINDS={'zeta':'zeta','chi_-4':'chi4','chi_+12':'chi12','dedekind_Q_i':'gauss','dedekind_Q_sqrt3':'realQuad'}
def grid_data(inputs):
    out=[]
    for order in (3,1):
        for kind,label in KINDS.items():
            name=f"{label}B{order}"
            item=inputs[f'{kind}_{order}']
            raw,pole=item['raw'],item['pole']
            packed=[x for i,row in enumerate(raw) for x in row[:i+1]]
            panel=bareiss(projected(raw,pole))
            text=',\n    '.join(', '.join(map(str,r)) for r in panel)
            out.extend([f"def {name} : GridCert :=",f"  ⟨{packed},",f"   {pole},",
                        f"   [{text}]⟩",f"theorem {name}_ok : checkGrid {name} {len(panel)} = true := by rfl",""])
    return '\n'.join(out)

def validate_tables():
    from build_grids import src
    a,_,_=load()
    samples=next(Path('.').glob('Asym4Exp*.lean')).read_text()
    for deg in range(5,11):
        assert f'  | {deg} => {src.RAT_TEST_NUMS[deg]}' in samples
    for label,s in (('Asym4Exp',cuts(a)),('GRH19bTsch',front_data(a)),
                    ('DirectRHV',grid_data(json.loads(Path('grid_inputs.json').read_text())))):
        if sys.argv[1:]==['--emit']:
            Path('.work',label).write_text(s)
        else:
            assert s in next(Path('.').glob(label+'*.lean')).read_text(),label

if __name__=='__main__':
    validate_tables()
