"""Recover the sealed IVT data and fraction-free panels used by the Lean certificates."""
from extract import DATA, HOME, PIN, load, digest


def front_data(b):
    rows = b['front_bridge_d5_to_d10'][1:4]
    parts, boxes, certificates = [], [], []
    for t in rows:
        d=t['d']
        for i,item in enumerate(t['kernels']):
            kind=item['kernel']
            match=f"  | .{kind}, {d} => "
            idx=6*i+d-5
            parts.append(match+f"grh19b_95box_partitions_18[{idx}]'(by norm_num [grh19b_95box_partitions_18])")
            cells=[]
            for u in item['boxes']:
                hull=str(list(map(tuple,u['coeff_boxes_S1e12'])))
                nodes=u['p_nodes_Q1e6']
                cells.append(f"    ⟨{u['n_lo']}, {u['n_hi']}, {hull},\n      {nodes}⟩")
            boxes.append(match+"[\n"+",\n".join(cells)+"]")
            certificates.append(f"theorem ivt_{kind}_{d} : (fronts .{kind} {d}).all (validFront {d}) = true := by rfl")
    return '\n'.join(["def part : FlagshipKernel → ℕ → PairTailPartition",*parts,
      "  | K, _ => d5Part K","","def fronts : FlagshipKernel → ℕ → List Front",*boxes,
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


def grid_data():
    inputs=load(HOME/'inputs.json')
    out=[]
    for name,kernel in [('zeta510','zeta'),('chi4Lev','chi_-4'),('chi12Lev','chi_+12'),
                        ('gauss510','dedekind_Q_i'),('realQuad510','dedekind_Q_sqrt3'),
                        ('realQuad210','dedekind_Q_sqrt3')]:
        h=210 if name=='realQuad210' else 510510
        row=inputs['matrices'][f'{h}/10/{kernel}']
        raw,pole=row['raw'],row['pole'] or []
        panel=bareiss(projected(raw,pole))
        text=',\n    '.join(', '.join(map(str,r)) for r in panel)
        packed=[v for i,r in enumerate(raw) for v in r[:i+1]]
        out.extend([f"def {name} : GridCert :=",f"  ⟨{packed},",f"   {pole},",
                    f"   [{text}]⟩",f"theorem {name}_ok : checkGrid {name} {len(panel)} = true := by rfl",""])
    return '\n'.join(out)


if __name__ == '__main__':
    assert digest(DATA)==PIN
    obj=load(DATA)
    table=next(v for k,v in obj.items() if k.startswith('probe2'))
    for path,text in [('GRH19bTschirnhausD6To8ZeroGap',front_data(table)),
                      ('DirectRHVPole510510AndDipoleLadder',grid_data())]:
        assert text.strip() in (HOME/(path+'.lean')).read_text()
    print('Exact Lean inputs match the survey boxes and recovered grids.')
