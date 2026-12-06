"""Open the committed prediction and independently account on physical shell addresses."""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import json
import os
import subprocess
from scenario import HERE,BASES,OFFSETS,scores,threshold,encoded
from prices import bit_table

def bins(v):
    assert len(v)==36
    return [v[i:i+3] for i in range(0,36,3)]

def parse(text):
    rows=[]
    for line in text.splitlines():
        tag,*arr=line.split();a=list(map(int,arr))
        if tag=='S':
            row={'n':a[0],'base':a[1],'source_sentinel':a[2], 'evidence_class':'CERTIFIED_FINITE','wings':[],'chiral_pronic':[],'raw':{},'raw_transfer':{}}
            rows.append(row)
        elif tag=='G':row.setdefault('species_groups',[]).append(a[1:]);assert a[0]==len(row['species_groups'])-1
        elif tag=='T':row['full']=bins(a[1:])
        elif tag=='P':row['prime_seeds_j1']=bins(a[1:])
        elif tag=='W':row['wings'].append(bins(a[1:]))
        elif tag=='C':row['chiral_pronic'].append(a[1:])
        elif tag=='R':row['raw'][str(a[0])]={'count':a[1],'classes':a[2:5],'cells':a[5:]}
        elif tag=='B':row['raw'][str(a[0])]['by_j_mod12']=bins(a[1:])
        elif tag=='O':row['raw'][str(a[0])]['first_owners']=[a[i:i+2] for i in range(1,len(a),2)]
        elif tag=='D':row['raw_transfer'][str(a[0])]=a[1:]
        else:raise ValueError(tag)
    return rows

def add(*bs):
    return [[sum(b[i][j] for b in bs) for j in range(3)] for i in range(12)]

def subtract(a,b):
    result=[[x-y for x,y in zip(r,s)] for r,s in zip(a,b)]
    assert all(v>=0 for r in result for v in r)
    return result

def displacement(row,source,t):
    a,lo,hi=scores(row,t); b,x,y=scores(source,t)
    return [str(a-b),str(lo-y),str(hi-x)]

def bilateral(exe):
    targets=sorted({a+delta for a in BASES for t in OFFSETS for delta in ({t-1,t+1} if t%2 else {t,t+2})}|{2_000_000})
    lines=subprocess.check_output([exe],text=True,input=' '.join(map(str,targets))).splitlines()
    out=[]
    for line in lines:
        a=list(map(int,line.split()));assert len(a)==53
        v=[a[i:i+6] for i in range(1,43,6)]
        strict,retained,dyadic,*cells=v
        assert all(sum(c[j] for c in cells)==strict[j] for j in range(6))
        assert retained[5]==dyadic[5] and len(a[43:47])==4
        out.append(dict(E=a[0],rail=f'E{a[0]%12:02d}',strict13=strict,retained13=retained,dyadic_strict=dyadic,dyadic_retained=dyadic,strict_chiral_pronic=cells,strict_E_to_E2_join=a[43:47],diagonal_prime=a[47],whole_strict_E_to_E2_join=a[48:52],next_extra_lower_seed=a[52]))
    lookup={r['E']:r for r in out}
    for r in out:
        joint=r['whole_strict_E_to_E2_join'];E=r['E']
        assert joint[2]+joint[3]==r['strict13'][5] and sum(joint)==r['dyadic_strict'][0]
        if E+2 in lookup:assert joint[1]+joint[3]+r['next_extra_lower_seed']==lookup[E+2]['strict13'][5]
    return out

def compare(pred,post):
    source={(r['n'],r['W']):r for r in pred['shells']}
    rows={r['n']:r for r in post}
    assert len(rows)==2*len(OFFSETS)
    for n,r in sorted(rows.items()):
        a=r['base'];cuts=(30030,60060,65536) if a==BASES[0] else (60060,120120)
        assert add(*r['wings'])==r['full']
        r['cuts']=list(cuts);r['physical_tiles']=[];r['raw_promoted_bins']={}
        for i,(s,mask) in enumerate(zip(r['wings'],r['chiral_pronic'])):
            assert sum(x[0] for x in s)==sum(mask)
        for i,w in enumerate(cuts):
            raw=r['raw'][str(w)]
            assert sum(raw['classes'])==sum(raw['cells'])==sum(k for p,k in raw['first_owners'])==sum(x[0] for x in raw['by_j_mod12'])==raw['count']
            assert raw['classes'][1]==0 and all(p==2 or p%2 for p,v in raw['first_owners'])
            if i:
                previous=str(cuts[i-1]);old=r['raw'][previous]
                moved=subtract(old['by_j_mod12'],raw['by_j_mod12'])
                assert old['count']==sum(r['raw_transfer'][previous])+raw['count']
                assert sum(x[0] for x in moved)==sum(r['raw_transfer'][previous])
                r['raw_promoted_bins'][previous]=moved
            if (n,w) in source:
                pr=source[n,w];assert pr['tail']==add(*r['wings'][i+1:])
                assert pr['raw_incidences']==raw['count'] and pr['ordered_semiprimes']==raw['classes'][2]
            q,sl=divmod(2*n,w);lo=n*n+1
            r['physical_tiles'].append({'anchor':lo,'W':w,'phase':lo%w,'complete':q,'sliver':sl,'sliver_first':lo+q*w})
        assert r['source_sentinel']>=n
    ledger=[]
    for fit in pred['optimizers']:
        a,w=fit['base'],fit['W'];t=Fraction(fit['native_weight']);head=rows[a]
        def parts(r):
            i=r['cuts'].index(w);return [add(*r['wings'][:i+1]),add(*r['wings'][i+1:]),r['full']]
        for d in OFFSETS[1:]:
            target=rows[a+d];q={}
            for name,mix in (('native',Fraction(1)),('parity',Fraction(0)),('v12',Fraction(37,103)),('optimized',t)):
                vals=[displacement(x,y,mix) for x,y in zip(parts(target),parts(head))]
                assert all(Fraction(vals[0][k])+Fraction(vals[1][k])==Fraction(vals[2][k]) for k in range(3))
                q[name]=dict(promoted_head=vals[0],tail=vals[1],conserved=vals[2])
            assert q['optimized']['tail']==fit['scores'][str(d)][3]
            def raw_parts(r):
                old=r['raw'][str(r['cuts'][0])]['by_j_mod12'];new=r['raw'][str(w)]['by_j_mod12']
                return subtract(old,new),new,old
            rv=[displacement(x,y,t) for x,y in zip(raw_parts(target),raw_parts(head))]
            assert all(Fraction(rv[0][k])+Fraction(rv[1][k])==Fraction(rv[2][k]) for k in range(3))
            ledger.append(dict(base=a,W=w,offset=d,values=q,raw_optimized=dict(promoted_raw=rv[0],remaining_raw=rv[1],original_raw=rv[2])))
    return ledger

def generate():
    raw=(HERE/'prospective.json').read_bytes();p=json.loads(raw);table=' '.join(map(str,bit_table()))+'\n'
    with TemporaryDirectory() as temp:
        temp=Path(temp)
        for src,out in [('physical.cpp','phys'),('bilateral.cpp','omc')]:
            subprocess.run(['c++','-std=c++17','-O3','-march=native',str(HERE/src),'-o',str(temp/out)],check=True)
        configs=[(n+t,n) for n in BASES for t in OFFSETS]
        workers=int(os.environ.get('SAITO_TAIL_POST_WORKERS','3'))
        def portion(chunk):
            assert chunk
            inp=table+str(max(n for n,a in chunk))+'\n'+''.join(f'{n} {threshold(n)} {a}\n' for n,a in chunk)
            return parse(subprocess.check_output([temp/'phys'],input=inp,text=True))
        with ThreadPoolExecutor(max_workers=workers) as pool:
            jobs=[pool.submit(portion,configs[i::workers]) for i in range(min(workers,len(configs)))]
            omc=bilateral(temp/'omc');post=sorted((r for job in jobs for r in job.result()),key=lambda r:r['n'])
    ledger=compare(p,post)
    v=dict(evidence_class='CERTIFIED_FINITE',commitment_sha256=sha256(raw).hexdigest(),physical=post,conserved_offsets=ledger,bilateral=omc)
    from normalized import measure
    v['normalized']=measure(p,v)
    return v

def check(v):
    p=json.loads((HERE/'prospective.json').read_text())
    assert sha256((HERE/'prospective.json').read_bytes()).hexdigest()==v['commitment_sha256']
    assert compare(p,v['physical'])==v['conserved_offsets']
    from normalized import measure
    assert measure(p,v)==v['normalized']
    assert len(p['shells'])==30
    for base in BASES:
        assert {x['E']%12 for x in v['bilateral'] if base<=x['E']<=base+10}=={0,2,4,6,8,10}
    control={x['E']:(x['strict13'][5],x['retained13'][5]) for x in v['bilateral']}
    assert control[2000000]==(9719,9720) and control[20000000]==(70730,70730) and control[50000000]==(158467,158467)

if __name__=='__main__':
    opt=argparse.ArgumentParser();opt.add_argument('--check',action='store_true');opt.add_argument('--write',action='store_true');arg=opt.parse_args()
    f=HERE/'receipt.json'
    if arg.check:check(json.loads(f.read_bytes()))
    else:
        v=generate();check(v);s=encoded(v)
        if arg.write:f.write_bytes(s)
        else:assert f.read_bytes()==s
