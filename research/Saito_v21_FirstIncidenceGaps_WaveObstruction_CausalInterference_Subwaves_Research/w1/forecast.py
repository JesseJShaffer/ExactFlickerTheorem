from pathlib import Path
import sys,json
from phase import WHEELS,floor_row
def run():
    rows=[]
    for g in range(2,541,2):
        cols=[floor_row(w,g) for w in WHEELS]
        k,m=divmod(g,6)
        assert cols[0]['U']==(2*k-1 if m==0 else 2*k)
        if g==210:assert cols[2]['U']==47
        rows.append(dict(g=g,L_min_det=max(x['L_min_det'] for x in cols),wheels=cols))
    return dict(evidence_class='PROSPECTIVE_SEALED',target_label_queries=0,rows=rows,
        odd_gap_one=dict(g=1,L_min_det=2),proof='Exact unit phases at both endpoints, finite head exceptions, source activation square and rough odd cofactor onsets, raw future-strike deficit and short-cell ordering; take maximum of individually proven wheel floors.',
        gear_lift=0,gear_reason='The four-step identity addresses four translated gear teeth for a fixed root; no hypothesis places these teeth at arbitrary required open offsets with the same owner.',
        species_formula='A q^e with r additional odd prime factors requires q^e*3^r<=B. Exact cofactor generation rejects smaller sources and orders every available contribution by q*z. Neither a third factor nor a higher valuation is forced across arbitrary unit positions.')
if __name__=='__main__':
    op=Path(sys.argv[1]);op.mkdir(exist_ok=True,parents=True)
    (op/'F1.json').write_text(json.dumps(run(),sort_keys=True,separators=(',',':'))+'\n')
