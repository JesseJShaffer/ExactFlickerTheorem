"""Build the cross-track index and classify every claim by the evidence it uses."""
import csv
import gzip
import hashlib
import io
import json
import sys
from fractions import Fraction as Q
from pathlib import Path
from native23 import HERE, OLD, receipt

CATALOG = {
 'T4': ('A post-head bank loses each occupied physical endpoint at most once. The two OMC identities hold on every clipped piece.',
        'A positive reserve for each even target needs control of the placement across all new clips. The whole-sub-half ratio is a comparison model.'),
 'T1': ('T_K-Q_K plus the clipped excess (Q_K-T_K)_+ equals the nonnegative cell floor.',
        'An all-shell result needs a scale-uniform bound on the missed mass or one surviving address for every shell.'),
 'T2': ('The squared centered phase norm obeys the three-stage bilinear variance telescope.',
        'Strict origin certification is sufficient. Adding a conductor changes the phase variance and the loss budget.'),
 'T3-A': ('Integer rectangles certify the Order2K endpoints. A negative pole and a geometric positive tail give an all-depth sign receiver.',
          'The conductor and real parameter are fixed in each all-depth certificate. Monotone gain was tested at the specified finite transitions.'),
 'T3-B': ('Positive scalar rescaling gives lambda(W,D/w)=w lambda(W,D) for w>0. The coercive metric has a width-independent spectral floor and condition cap for the stated shape family.',
          'Uniform signed coercivity needs control of W. A zero-extended Rayleigh vector gives an upper bound at larger fixed-width dimensions.'),
}


def read(name):
    return json.loads((HERE/(name+'.json')).read_bytes())


def digest(p):
    with p.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()


def write_csv(data):
    s=io.StringIO(newline='')
    wr=csv.writer(s,lineterminator='\n')
    wr.writerow(['tier','track','case','measure','value','denominator_or_upper','scope'])
    wr.writerows(data)
    path=HERE/'batch23_summary.csv'
    payload=s.getvalue().encode()
    if '--replay' in sys.argv:
        assert path.read_bytes()==payload
    else:
        path.write_bytes(payload)


def main():
    rows=[]
    def put(track,case,metric,value,den='',scope=''):
        rows.append(['C',track,case,metric,value,den,scope])
    for track,(identity,hypothesis) in CATALOG.items():
        rows.extend([[k,track,'general',description,'','',scope] for k,description,scope in
                     [('A','identity',identity),('B','transfer condition',hypothesis)]])
    g=read('gold23')['rows']
    assert len(g)==360
    for row in g:
        n,org,r,d,A=[row[k] for k in ('n','native','rail','d','A')]
        case=f"{n}!/{'native' if org else 'inherited'}/r{r}/d{d}/A{A}"
        put('T4',case,'prime-pair reserve',row['reserve'])
        assert all(c[4]==row['reserve'] and 0<=c[2]<=c[3] for c in row['charts'])
        for w,m,l,k,_ in row['charts']:put('T4',case,f'saturated occupied bank/cells W={w} mod={m}',l,k)
        a,b=Q(row['post_loss']).as_integer_ratio();put('T4',case,'post-head loss',a,b)
    factors=read('factor_cert23')
    transfers=read('transfers23')['levels']
    assert [len(v['rows']) for v in transfers]==[120]*3
    for v in transfers:assert all(Q(c)<=Q(1,2) for _,c,_ in v['stages'])
    wins=read('winners23')
    assert len(wins['windows'])==len(g)
    w=[r for l in read('widths23')['levels'] for r in l['rows']]
    assert len(w)==450
    bands=[Q('14.51927'),Q('14.51941')]
    widths={}
    for W in sorted({r['W'] for r in w}):
        v=[r for r in w if r['W']==W]
        hits=[Q(t['ratio']) for t in v if t['ratio'] is not None]
        stock=sum(t['sums'][-2] for t in v); supply=sum(t['sums'][-1] for t in v)
        x=dict(zero=len(v)-len(hits),below=sum(a<bands[0] for a in hits),
               inside=sum(bands[0]<=a<=bands[1] for a in hits),above=sum(a>bands[1] for a in hits),
               stock=stock,supply=supply,stock_positive_denominators=sum(t['sums'][-2] for t in v if t['ratio'] is not None))
        assert sum(x[k] for k in ('zero','below','inside','above'))==90
        widths[W]=x
        for k,y in x.items():put('T4',f'centered width {W}',k,y)
    shells=read('legendre23');old={t['S']:t for t in json.loads((OLD/'legendre22.json').read_bytes())['rows']}
    leg={}
    for s,r in sorted(shells.items(),key=lambda i:int(i[0])):
        full=sum(x[0] for x in r['owners']);assert full==sum(x[0] for x in old[int(s)]['owners'])
        leg[s]={}
        for A in (30,60,210,420,840,2310):
            for h in (2,4,8):
                floor=0
                for lane in (1,3):
                    key=f'{A}/{lane}/{h}';cell=r['cells'][key];floor+=cell['floor']
                    T,Q0=r['banks'][f'{lane}/{h}'];hist=cell['hist']
                    assert cell['floor']==T-Q0+sum(k*cnt for k,cnt in hist)
                    put('T1',f'S={s},A={A},lane={lane},screen={h}z','source-only floor / exact',cell['floor'],cell['exact'])
                    for excess,cnt in hist:put('T1',f'S={s},A={A},lane={lane},screen={h}z',f'cells with excess={excess}',cnt)
                leg[s][f'{A}/{h}']=floor
                put('T1',f'S={s},A={A},screen={h}z','combined chiral floor / exact',floor,full)
        leg[s]['exact']=full
    parity=read('parity23')['shells']
    for s,bands in parity.items():
        for lh,band in bands.items():
            lane,h=map(int,lh.split('/'))
            for A,v in band['cells'].items():
                put('T1',f'S={s},A={A},lane={lane},screen={h}z','source-only parity-adjusted floor',v['floor'],shells[s]['owners'][lane//2][0],
                    'same-lane prime denominator')
                put('T1',f'S={s},A={A},lane={lane},screen={h}z','additional parity units',v['extra_units'])
        leg[s]['parity_30_8']=sum(bands[f'{lane}/8']['cells']['30']['floor'] for lane in (1,3))
    twins=read('twins23');channels=twins['channels']
    for ext,size,h,chan,total,nstrict,c1,least,sec in twins['aggregate']:
        case=f'{"added" if ext else "inherited"},size={size},h={h},{channels[chan]}'
        put('T2',case,'strict / total',nstrict,total)
        put('T2',case,'minimum surplus',least)
        put('T2',case,'nonpositive consecutive secants',sec)
    for name,length,expected in twins['blobs']:
        p=HERE/name
        assert p.stat().st_size==length and digest(p)==expected
        with gzip.open(p,'rb') as f:
            while f.read(2**20):pass  # Check the full stream and its terminal CRC.
    si=read('siegel23_order8');sc=read('siegel23_collars')
    for k,(q,r) in zip(si['packet']['ordinary_orders'],si['packet']['endpoint_lower_quotient_remainder'],strict=True):
        put('T3-A',f"D={si['D']},k={k}",'endpoint lower quotient',q,'',f'remainder {r}')
    for v in sc['collars']:
        put('T3-A',f"D={v['D']},sigma={v['sigma']},{v['op']},k={v['k']}",'collar lower/upper numerator',*v['collar'],f"scale {sc['scale']}")
    for v in sc['all_depth_sign']:
        assert v['all_integer_depths_ge_4_negative']
        put('T3-A',f"D={v['D']},sigma={v['sigma']},{v['op']}",'analytic sign begins at k',v['k0'],'','all integers >=4 covered')
    weil=read('weil23');front=read('weil23_frontier')
    grid=weil['rows']+front['measured'];assert weil['unit']==front['unit']
    for r in grid:
        for disc,metrics in r['spectra'].items():
            case=f"{r['model']},M={r['M']},{r['shape']},d={disc}"
            for metric,proof in metrics.items():
                lo,hi=proof.get('intersect_scaled_D',proof['band']);assert 0<lo<=hi
                put('T3-B',case,metric,lo,hi,f"scale {weil['unit']}")
    for r in front['analytic_tail']:
        for disc,proof in r['signed_bounds'].items():
            lo,hi=proof['width_support_bound']
            put('T3-B',f"{r['model']},M={r['M']},{r['shape']},d={disc}",'D/w analytic lower/upper',lo,hi,
                f"scale {weil['unit']}; zero-extended upper witness")
    write_csv(rows)
    numeric=('cellcheck23 coordinates23 factor_cert23 gold23 gold_sheets23 gold_source23 independent23 '
             'legendre23 parity23 siegel23_collars siegel23_order8 transfers23 twins23 weil23 weil23_frontier '
             'weil23_grid weil23_moments weil23_moments_w012 widths23 winners23').split()
    columns=sorted((HERE/'weil23_columns').glob('*.tab'))
    assert len(columns)==28
    payloads=[HERE/(n+'.json') for n in numeric]+[HERE/q[0] for q in twins['blobs']]+columns+[HERE/'batch23_summary.csv']
    local_sources=sorted(p for pat in ('*.py','*.cpp','*.hpp') for p in HERE.glob(pat))
    historical={16:('balls16.py',),18:('interval18.py','screen18.py'),20:('verify_cert.py',),
                21:('mp_spectrum.py','weil_mp.cpp','weil_high_precision.json'),
                22:('legendre22.json','gold22.json','twins22.json','siegel22.json','spot22.py',
                    'verify_siegel22.py','siegel22.py','weil22_pivots.py')}
    inherited=[HERE.parent/f'Codex_GapPlacement_Batch{n}'/name for n,names in historical.items() for name in names]
    for shape in ('Fejer','Hann','B3','Sonine'):
        inherited.extend(OLD/'weil_columns'/f'27720_{m}_{shape}.tab' for m in (256,384,512))
        tag='_fine' if shape=='Hann' else ''
        inherited.append(OLD/'weil_columns'/f'12252240_512_{shape}{tag}.tab')
    sums={str(p.relative_to(HERE)):digest(p) for p in payloads}
    sat=max(Q(c[2],c[3]) for r in g for c in r['charts'] if c[3])
    loss=max(Q(t['post_loss']) for t in g)
    result={'T4':dict(narrow_windows=len(g),chart_rows=sum(len(t['charts']) for t in g),minimum=min(t['reserve'] for t in g),
                 highest_cell_saturation=str(sat),highest_stock_loss=str(loss),prior_stock_loss='15/23',
                 lucas_nodes=len(wins['lucas_nodes']),all_factors_lucas=factors,width_transition=widths),
            'T1':leg,'T2':dict(scales=len(twins['scales']),historical_mass_rows=twins['verified_batch22_carrier_mass_rows'],
                               physical_character_checks=twins['physical_kronecker_tests'],inherited_rough_deficits=len(twins['inherited_rough_failures'])),
            'T3-A':dict(champion=si['D'],selected_order=si['packet']['selected_order'],**sc['counts']),
            'T3-B':dict(positive_shape_character_rows=sum(len(r['spectra']) for r in grid),
                    literal_dimensions_with_outer_bounds=sorted({(r['model'],r['M']) for r in front['analytic_tail']}),
                    finite_outer_sign_unresolved=sum(1 for r in front['analytic_tail'] for v in r['signed_bounds'].values()
                        if v['width_support_bound'][0]<=0<=v['width_support_bound'][1]))}
    receipt('batch23_audit',dict(tiers={'A':{k:v[0] for k,v in CATALOG.items()},'B':{k:v[1] for k,v in CATALOG.items()},'C':result},
             evidence_sha256=sums,local_source_sha256={p.name:digest(p) for p in local_sources},
             key_historical_input_sha256={str(p.relative_to(HERE.parent)):digest(p) for p in inherited},
             summary_data_rows=len(rows),check='python3 -B reproduce.py --check',
             source_stream=dict(bytes=4118054812,sha256='0a8ee704afaafcdf993a8bae829524e485e5d61212b48b9cd71c3b3a2f34b3e5'),
             custody='all persistent products in Batch23; no destination table in T1; factor sheets and chiral ledgers retain physical clipping'))


if __name__=='__main__':main()
