"""Generate cross-topic summaries from the three byte-matched audited receipts."""
from fractions import Fraction
from hashlib import file_digest
import json
import sys

from b7_common import ROOT, write_unified_summary
from b7_exact_log import Q, ceiling, lb

sys.set_int_max_str_digits(0)


def receipt(topic):
    file=ROOT/f'b7_t{topic}_prospective.json'
    with file.open('rb') as stream:
        sha=file_digest(stream,'sha256').hexdigest()
    audit=json.loads((ROOT/f'b7_t{topic}_audit.json').read_bytes())
    assert audit['byte_identical'] and audit['soundness_violations']==0 and sha==audit['prospective_sha256']
    return json.loads(file.read_bytes())['result']


def slope(x,y,e,prev):
    alo,ahi=x
    blo,bhi=y
    if min(alo,blo)<=0:
        return None
    ll=lb(alo,bhi)[0]
    hh=lb(ahi,blo)[1]
    scale=lb(e,prev)
    assert scale[0]>0
    return [min(ll*Q//s for s in scale),max(ceiling(hh*Q,s) for s in scale)]


def fixed(t):
    return str(Fraction(t,Q))


def scaling(r):
    prior={}
    for row in r['single']:
        f=row['family']
        if f in prior:
            old=prior[f]
            b={x['band']:x for x in old['bands']}
            for a in row['bands']:
                band=a['band']
                if band not in b:
                    continue
                for k in ('Vplus','Vplus_guard','D_over_F2','Vhist','Vhist_guard'):
                    t=slope(a[k],b[band][k],row['target'],old['target'])
                    if t:
                        yield {'experiment':'B7-T1-band-exponent','topic':1,'term':k,
                               'scale':row['scale'],'prior_scale':old['scale'],'family':f,
                               'coupling':row['coupling'],'band':band,'exponent_lo':fixed(t[0]),
                               'exponent_hi':fixed(t[1])}
        prior[f]=row


def ratios(r):
    cells={}
    for arm in r['legacy']:
        for cell in arm['cells']:
            cells.setdefault((cell['E0'],cell['stride']),{})[arm['tag']]=cell
    for (E,h),arms in cells.items():
        for kind,n in arms['narrow']['states'].items():
            w=arms['wide']['states'][kind]
            nl,nh=map(Fraction,n['abs_tail_over_main'])
            wl,wh=map(Fraction,w['abs_tail_over_main'])
            yield {'experiment':'B7-T2-tail-contraction','topic':2,'E0':E,'stride':h,
                   'center_kind':kind,'wide_over_narrow_lo':str(wl/nh),
                   'wide_over_narrow_hi':str(wh/nl),'narrow_over_wide_lo':str(nl/wh),
                   'narrow_over_wide_hi':str(nh/wl)}


def cofactor(r):
    for b in r['bands']:
        pi=b['prime_count']
        terms=b['cofactor_terms']
        den=b['cofactor_fixed_scale']
        actual=b['cofactor_floor_comparison']['actual_dense']['total']
        resid=terms['cof_mult_residual']
        L=terms['cof_lower_model']
        P=terms['cof_exact_dense'][0]
        fields={
            'actual_dense':(Fraction(actual,pi),)*2,
            'cof_mult':(Fraction(actual*den-resid[1],pi*den),Fraction(actual*den-resid[0],pi*den)),
            'cof_lower_model':tuple(Fraction(actual*den-P+x,pi*den) for x in L),
            'dense_sparse_gap':(Fraction(pi-actual,pi),)*2,
        }
        for k,(lo,hi) in fields.items():
            yield {'experiment':'B7-T3-H1-calibration','topic':3,'S':b['S'],'term':k,
                   'relative_lo':str(lo),'relative_hi':str(hi)}
        for k,cell in zip(b['u_cof_intervals'],b['cofactor_block_bins']):
            if cell['N']:
                lo,hi=(Fraction(x,den*cell['N']) for x in cell['ref'])
                yield {'experiment':'B7-T3-cofactor-hit-density','topic':3,'S':b['S'],'u_bin':k,
                       'N':cell['N'],'P':cell['P'],'mean_hit_rho_lo':str(lo),'mean_hit_rho_hi':str(hi)}


if __name__=='__main__':
    records=[*scaling(receipt(1)),*ratios(receipt(2)),*cofactor(receipt(3))]
    write_unified_summary([{**r,'soundness_violations':0} for r in records])
