"""M6B exact scan. CLI accepts the raw directory populated by m6_run.py and a JSON destination."""
from collections import Counter
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json
import sys
from growth_controls import rsc_key
from m6_controls import clock_bank, matched, vertical
from m6_run import HERE,parameters

GROUPS=('all','fresh','gap','fresh_gap','relay')
METRIC='live min t fail sum no_X omit_births neither billed curved troughs exact_near near_t exact_wide split_troughs'.split()
DETAIL='S H X P B spill nearB nearSpill born lost priorSpill'.split()


def rung(x):
    k=f=1
    while f*(k+1)<=x:
        k+=1
        f*=k
    return dict(fLog=k,anchor=f,offset=x-f)


def read(case,path,old,counts,bank):
    W,q,p,h,T,z,fresh,slices=case
    U=(T+h)*W-1
    groups={}
    flow={}
    ends={}
    columns=Counter()
    rows=Counter()
    for line in path.read_text().splitlines():
        name,*items=line.split()
        i,j,*x=map(int,items)
        if name=='m':
            e=ends.setdefault(rsc_key(i),[0,0])
            e[0]+=j
            e[1]+=x[0]
        elif name=='f':
            a,b=rsc_key(i),rsc_key(j)
            columns[b]+=x[0]
            rows[a]+=x[0]
            flow.setdefault(a,Counter())[b]+=x[0]
        elif name=='g':
            groups[GROUPS[i]]=dict(n=j,by_y={},totals=dict(zip(['S','H','X','P'],x,strict=True)))
        else:
            assert name=='y'
            g=groups[GROUPS[i]]
            m=dict(zip(METRIC,x[:len(METRIC)],strict=True))
            w=dict(zip(DETAIL,x[len(METRIC):],strict=True))
            top=g['totals']
            assert top['S']+top['X']-top['H']-m['billed']==m['sum']
            assert w['S']+w['X']-w['H']==w['P']+w['B']
            assert m['min']==w['P']-w['spill'] and 0<=m['curved']<=m['billed']
            assert (m['min']>0)==(m['live']==g['n'])==(m['fail']==0)
            assert m['neither']<=m['no_X']<=m['live'] and m['omit_births']<=m['live']
            assert m['min']<=m['exact_near'] and m['min']<=m['exact_wide']
            if w['born'] or w['lost']:
                w['prior_M']=w['P']+w['lost']-w['born']-w['priorSpill']
                assert w['prior_M']+w['born']-w['lost']+w['priorSpill']-w['spill']==m['min']
            m.update(tight=w,wide=m['billed']-m['curved'])
            g['by_y'][j]=m
    phi=sum(b[0] for b in ends.values())//len(slices)
    assert sum(e for _,e in ends.values())==phi*len(slices)
    assert all(rows[a]+e==columns[a]+s for a,(s,e) in ends.items())
    assert sum(rows.values())==phi*sum(b+h-1-max(1,a-1) for a,b in slices)
    assert groups['all']['n']==sum(b-a+1 for a,b in slices)
    assert groups['fresh']['n']==sum(b-max(a,fresh)+1 for a,b in slices)
    for key,g in groups.items():
        table=g['by_y']
        g['y_min']=next(y for y,m in table.items() if m['min']>0)
        g['y_near_exact']=next(y for y,m in table.items() if m['exact_near']>0)
        prev=None
        for y,m in table.items():
            if prev:
                m['released']=prev['billed']-m['billed']
                assert m['released']>=0 and m['live']>=prev['live'] and m['min']>=prev['min']
            prev=m
        assert table[z]['sum']==g['totals']['P']
        if W<30030 and key in ('all','gap','relay'):
            expected=old[W,h][dict(all='all',gap='square_gap',relay='shell_first_marks')[key]]
            assert g['n']==expected['count'] and g['y_min']==expected['y_min']
            for y,m in table.items():
                ref=expected['by_head'][str(y if y<z else max(map(int,expected['by_head'])))]
                assert [m[k] for k in METRIC[:5]]==ref,(W,h,key,y,ref,m)
                counts['sealed_profile_matches']+=1
    if W<30030:
        assert ends==old[W,h]['F47']['ends'] and flow==old[W,h]['F47']['matrix']
        counts['sealed_full_F47_matches']+=1
    g=groups['fresh_gap']
    y=g['y_min']
    before=max(a for a in g['by_y'] if a<y)
    for head in (before,y):
        m=g['by_y'][head]
        a,check=matched(case,head,m['t'],bank,counts)
        assert all(a[k]==m['tight'][k] for k in DETAIL[:8])
        m['equal_cut_control']=check
    counts['wide_prime_balance']+=groups['all']['n']
    counts['indexed_F47_transitions']+=sum(rows.values())
    counts['block_pure_turnover']+=groups['all']['n']-int(slices[0][0]==1)
    return dict(W=W,h=h,q=q,T=T,U=U,z=z,fresh=fresh,slices=slices,phi=phi,
                W_scale=rung(W),U_scale=rung(U),groups=groups,
                indexed=dict(matrix=flow,endpoints=ends),tile_digest=sha256(path.read_bytes()).hexdigest())


def main(directory,out):
    assert __debug__
    reference=json.loads((HERE/'receipt_growth.json').read_text())
    old={(c['W'],c['h']):c for c in reference['results'] if c['range_kind']=='bypass'}
    cases=list(parameters())
    bank=clock_bank(max(isqrt((T+h)*W-1) for W,_,_,h,T,_,_,_ in cases))
    counts=Counter()
    scans=[]
    for case in cases:
        W,_,_,h,*_=case
        d=read(case,directory/f'{W}-{h}.txt',old,counts,bank)
        scans.append(d)
        print(W,h,[(g,d['groups'][g]['y_min'],d['groups'][g]['y_near_exact']) for g in GROUPS],flush=True)
    assert sum(d['T'] for d in scans if d['W']<30030)==2607939
    roots={r for W in (30,210,2310,30030) for r in
           (W,W+1,3*W//2-1,3*W//2,2*W-1,2*W)}
    roots.update((509,510509,510510))
    for d in scans[-2:]:
        g=d['groups']['fresh_gap']
        for y in (37,41,43):
            roots.add(isqrt(g['by_y'][y]['t']*d['W']))
    stacks=[vertical(N,bank,counts) for N in sorted(roots)]
    data=dict(all_checks_ok=True,native_operator_receipts=counts,results=scans,vertical=stacks)
    out.write_text(json.dumps(data,sort_keys=True,separators=(',',':'))+'\n')
    print(counts,flush=True)


if __name__=='__main__':
    main(Path(sys.argv[1]),Path(sys.argv[2]))
