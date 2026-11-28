"""Check the five finite domains, generate the searchable CSV, and hash the numerical receipts."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import product
from math import factorial
from pathlib import Path
import csv
import io
import json
import sys

from common22 import HOME_DIR as BASE, SOURCE_SHA256, receipt

ANCHORS = (210,840,2310,4620,30030,60060)
SHIFTS = (2,24,5040,2310,factorial(11))
NAMES = ('source22','winners22','gold22','legendre22','stock22','twins22','siegel22','weil22','weil22_grid',
         'weil22_refined','legacy22','spot22','cross22','cross22_t1')


def read(name):
    return json.loads((BASE/(name+'.json')).read_bytes())


def key(row):
    return tuple(row[k] for k in ('n','native','rail','d','A'))


def read_historical_model():
    return json.loads((BASE.parent/'Codex_GapPlacement_Batch21'/'shield.json').read_bytes())['model']


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def shell_table(shells):
    def percent(x,n):
        # Nearest hundredth of one percent, with half ties rounded up.
        v=(20000*x+n)//(2*n)
        return f'{v//100}.{v%100:02d}'
    body=['| Shell index | Exact prime count | '+ ' | '.join(f'{a:,}' for a in ANCHORS)+' |',
          '|---:|---:|'+'---:|'*len(ANCHORS)]
    for row in shells:
        cells=[]
        for a,f2,f4,total in row['charts']:
            cells.append(f'{percent(f2,total)} / {percent(f4,total)}')
        body.append(f"| {row['S']:,} | **{row['prime']:,}** | "+' | '.join(cells)+' |')
    return ('Each chart column reports **2z / 4z** capture as percentages of the complete count, '
            'rounded to two decimal places.\n\n'+'\n'.join(body))


def update_report(shells):
    path=BASE/'REPORT_Codex_GapPlacement_Batch22.md'
    start='<!-- BEGIN GENERATED SHELL TABLE -->'
    end='<!-- END GENERATED SHELL TABLE -->'
    before,tail=path.read_text().split(start)
    _,after=tail.split(end)
    rendered=(before+start+'\n'+shell_table(shells)+'\n'+end+after).encode()
    if '--replay' in sys.argv:
        assert path.read_bytes()==rendered
    else:
        path.write_bytes(rendered)


def main():
    tables = {n:read(n) for n in NAMES}
    csvtext = io.StringIO(newline='')
    writer = csv.writer(csvtext, lineterminator='\n')
    writer.writerow(['tier','track','domain','carrier','observable','value','second_value','scale_or_fields'])
    counts = Counter()
    def emit(tier,track,domain,carrier,metric,a,b='',scale=''):
        writer.writerow((tier,track,domain,carrier,metric,a,b,scale))
        counts[tier+'/'+track]+=1
    for t,identity,limit in [
            ('T4','F-a=A*t+r=d*u+rem; W=l+u-T+CC','Condition on the clipped bank before debiting.'),
            ('T1','Proper LPF <= S; per-cell floor=max(0,T_K-Q_K)','Separate the two physical chirality lanes.'),
            ('T2','V=p*sum(x_i^2)-sum(x_i)^2','Compare secants only on increasing positive populations and positive variance.'),
            ('T3-A','One-sided pole=(P(2*sigma)-P(2))/((1-sigma)*P(2))','The scalar crossing is distinct from conductor choice.'),
            ('T3-B','Certified lower pencil W-l*B and upper Rayleigh quotient','Finite positive spectra require a separate uniform coercivity argument.')]:
        emit('A',t,'identity','','formula',identity)
        emit('B',t,'scope','','hypothesis',limit)
    gold = [row for level in tables['gold22']['factorials'] for row in level['rows']]
    stock = {key(row):row for row in tables['stock22']['rows']}
    assert set(stock)==set(product((20,21,22),(False,True),range(0,12,2),SHIFTS,(840,2310)))
    from winners22 import verify
    certified_endpoints=verify(tables['winners22'])
    assert len(gold)==len(stock)==360 and {key(r) for r in gold}==set(stock)
    families={}
    for row in gold:
        n,nat,r,d,A=key(row)
        dom=f'{n}!+{r}+{d}'; name=f'{"sub-half" if nat else "historical"}/A={A}'
        data=stock[key(row)]
        for ledger in row['omc']:
            size,L,U,miss,cc,w=ledger
            assert size>=L>=w and w==L-miss==L+U-size+cc
        assert row['stages'][-1][-1]==sum(row['chiral'])==row['reserve']
        assert sum(x[3] for x in data['banks'])==row['reserve']
        for N,L,U,cc,w in row['stages']:
            assert w==L+U-N+cc
        assert len(row['charts'])==12
        for width,mod,coarse,res,sat,occ in row['charts']:
            assert 0<=sat<occ and 0<=coarse<=res==row['reserve']
            emit('C','T4',dom,name+f'/{width}/mod{mod}','saturated / occupied',sat,occ,'bucket counts')
        emit('C','T4',dom,name,'middle prime pairs',row['reserve'])
        emit('C','T4',dom,name,'stock / wheel-passing top products',row['top'][0],row['top'][2],'counts; undefined ratio when denominator=0')
        agg=families.setdefault(str(int(nat)),{'min_reserve':None,'max_bucket_saturation':'0',
              'max_weighted_loss':'0','model':[0,0,0,0],'rows':0})
        agg['rows']+=1
        agg['min_reserve']=min(agg['min_reserve'] or row['reserve'],row['reserve'])
        agg['max_bucket_saturation']=str(max(Fraction(agg['max_bucket_saturation']),
                                              *(Fraction(c[4],c[5]) for c in row['charts'])))
        agg['max_weighted_loss']=str(max(Fraction(agg['max_weighted_loss']),
                Fraction(sum(v[2] for v in data['banks']),sum(v[1] for v in data['banks']))))
        den=row['top'][2]
        if den:
            ratio=Fraction(row['top'][0],den)
            assert ratio==Fraction(row['top'][3])
            idx=0 if ratio<Fraction('14.51927') else (2 if ratio>Fraction('14.51941') else 1)
        else:idx=3
        agg['model'][idx]+=1

    shells=tables['legendre22']['rows']
    assert [r['S'] for r in shells]==[10**p for p in range(7,12)]
    leg=[]
    for row in shells:
        s=row['S'];owners=row['owners'];p=sum(v[0] for v in owners)
        assert sum(map(sum,owners))==s and all(sum(l)==s//2 for l in owners)
        assert row['tiles'][0][0]==0 and row['tiles'][-1][1]==s
        assert all(t[1]==u[0] for t,u in zip(row['tiles'],row['tiles'][1:]))
        charts=[]
        for A in ANCHORS:
            f2=f4=0
            for lane in (1,3):
                v=row['charts'][f'{A}/{lane}']
                k,total,a,b,h,j,h4,j4=v['sums']
                assert k==(s*s+2*s-1)//A-(s*s+1)//A+1 and total==owners[lane//2][0]
                assert total>=b>=a>=0 and a>=h-j and b>=h4-j4
                assert list(map(Fraction,v['capture']))==[Fraction(a,total),Fraction(b,total),1]
                assert 0<=v['mass'][0]<=v['mass'][1]<=v['mass'][2]
                emit('C','T1',s,f'A={A}/lane{lane}','2z capture',a,total,'prime counts')
                emit('C','T1',s,f'A={A}/lane{lane}','4z capture',b,total,'prime counts')
                emit('C','T1',s,f'A={A}/lane{lane}','complete',total,total,'prime counts')
                f2+=a;f4+=b
            charts.append([A,f2,f4,p])
        leg.append(dict(S=s,prime=p,charts=charts))
    twin=tables['twins22']
    assert twin['scales'][-1]==151 and len(twin['scales'])==26 and len(twin['portfolios'])==27
    for p,ds,stride,scales in twin['portfolios']:
        assert len(scales)==52
        for h,q,stats,*rest in scales:
            for chan,x in zip(twin['channels'],stats,strict=True):
                N,s,V,L,lower,surplus=x
                assert lower-L==surplus and ((s>p*L and (s-p*L)**2>(p-1)*V)==(surplus>0))
                emit('C','T2',f'{h}*{q}^3','/'.join(map(str,ds))+'/'+chan,'phase floor / origin loss',lower,L,'counts')
    assert counts['C/T2']==22464
    sie=tables['siegel22']; assert len(sie['collars'])==240 and len(sie['integer']['cases'])==3
    sig=Counter()
    for row in sie['collars']:
        l,u=row['physical']
        assert l<=u and (u<0 if row['op']!='ordinary' else l==u==0)
        sig['negative' if u<0 else 'zero']+=1
        emit('C','T3-A',f"D={row['D']}/k={row['k']}/{row['target']}",row['op']+'/'+row['sigma'],'one-sided physical collar',l,u,sie['scale'])
    for row in sie['integer']['cases']:
        rec=row['certificate']; assert all(v[0]>0 for v in rec['endpoints'])
        emit('C','T3-A',row['D'],'champion','first non-inert / selected order',row['first'],rec['selected_order'])
    for row in sie['new_adaptive']:
        assert 0<row['tonelli'][0]<=row['tonelli'][1]
        emit('C','T3-A',row['D'],str(row['target']),'positive Tonelli interval',*row['tonelli'],sie['scale'])
    weil=tables['weil22'];ref=tables['weil22_refined'];positive=0
    assert len(weil['frames'])==20
    for row in weil['frames']:
        assert row['sha256']==digest(BASE/'weil_columns'/f"{row['H']}_{row['M']}_{row['shape']}.tab")
        for disc,base in row['spectra'].items():
            which=(row['H'],row['M'],row['shape'],int(disc))==(ref['H'],ref['M'],ref['shape'],ref['discriminant'])
            spectra=ref['spectra'] if which else base
            for metric,band in spectra.items():
                lo,hi=band['band'];assert 0<lo<=hi and band['min_pivot_numerator']>0
                emit('C','T3-B',f"H={row['H']}/M={row['M']}",row['shape']+'/'+disc,metric,lo,hi,weil['eigenvalue_scale'])
            positive+=1
    assert positive==60 and sig=={'negative':180,'zero':60}
    assert tables['source22']['sha256']==SOURCE_SHA256
    verify=tables['cross22']
    assert verify['gold']['gold_sha256']==digest(BASE/'gold22.json') and verify['gold']['prefixes']==36
    assert verify['shell_receipt_sha256']==digest(BASE/'cross22_t1.json')
    out=BASE/'batch22_summary.csv';payload=csvtext.getvalue().encode()
    if '--replay' in sys.argv:
        assert out.read_bytes()==payload
    else:
        out.write_bytes(payload)
    update_report(leg)
    inputs=[BASE/(n+'.json') for n in NAMES]+sorted((BASE/'weil_columns').glob('*.tab'))
    assert len(inputs)==35
    assert len(tables['legacy22']['rows'])==4 and all(len(r['cells'])==12 for r in tables['legacy22']['rows'])
    assert len(tables['cross22_t1']['rows'])==5
    assert sum(v['verified_column_intersections'] for v in weil['frames'])==32768
    assert ref['gram_independent_count']==2048 and ref['sha256']==digest(BASE/'weil_columns'/'12252240_512_Hann_fine.tab')
    oldmodel=read_historical_model()
    for s in oldmodel['safety'][-1:]:
        assert Fraction('14.51927')<=Fraction(s[0],oldmodel['scale'])<=Fraction(s[1],oldmodel['scale'])<=Fraction('14.51941')
    local_sources=sorted(p for p in BASE.iterdir() if p.suffix in {'.py','.cpp','.hpp'})
    hist=BASE.parent
    references={16:['balls16.py'],20:['verify_cert.py','t1.json','laws.json','t3_adaptive.json'],
                21:['cofactor.json','twins.json','twins_mass.json','mellin.json','weil_high_precision.json','weil_mp.cpp','mp_spectrum.py','shield.json']}
    refpaths=[hist/f'Codex_GapPlacement_Batch{k}'/name for k,names in references.items() for name in names]
    receipt('batch22_audit',dict(status='passed',csv=dict(rows_by_tier_and_track=counts,sha256=digest(out)),
        numeric_receipts={str(p.relative_to(BASE)):digest(p) for p in inputs},
        source_files={p.name:digest(p) for p in local_sources},
        reference_inputs={str(p.relative_to(hist)):digest(p) for p in refpaths},
        governance_sha256=digest(BASE.parents[2]/'GEMINI.md'),goldbach=families,shells=leg,
        twins=dict(cases=counts['C/T2'],phase_controls=twin['history']),siegel=dict(collars=sig),
        weil=dict(positive_pencils=positive,metrics_per_pencil=3,mpfr_bits=128,refined_pencils=1),
        independent_prefixes=verify,gold_certified_prime_endpoints=certified_endpoints,method='Independent fresh producer invocations compare serialized bytes; reproduce.py also rebuilds CSV and this audit.'))


if __name__=='__main__':
    main()
