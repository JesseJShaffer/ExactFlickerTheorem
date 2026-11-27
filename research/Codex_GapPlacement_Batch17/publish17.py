"""Audit the four final byte replays, summarize Tier C and record the runtime allocation."""
from collections import Counter
from fractions import Fraction
from pathlib import Path
import csv,platform,sys
from core17 import *
import gmpy2,mpmath

def main():
    failures=[]
    def check(name,flag):
        if not flag:failures.append(name)
    tracks={};v={};files={}
    for track in ('t3','t1','t2','t4'):
        first,replay=(read(D/f'{track}_{a}.json') for a in ('first','replay'))
        dst=D/(track+'.json');content=dst.read_bytes()
        same=sha(content)==first['sha256']==replay['sha256']
        check(track+' bytes',same)
        check(track+' source equivalence',first['sources']==replay['sources'])
        for path,digest in first['sources'].items():check(path,sha((R/path).read_bytes())==digest)
        check(track+' baseline',bool(old16(track)))
        tracks[track]=dict(byte_identical=same,sha256=sha(content),bytes=len(content),
              cpu=first['cpu']+replay['cpu'],wall=first['wall']+replay['wall'],
              first_receipt=track+'_first.json',replay_receipt=track+'_replay.json')
        v[track]=read(dst);files[track]=[first,replay]
    timeline=[a for t in ('t3','t1','t2','t4') for a in files[t]]
    check('serial active wall',all(a['end']<=b['start'] for a,b in zip(timeline,timeline[1:])))
    check('frozen spec',sha((D/'prospective_batch17_spec.json').read_bytes())==(D/'prospective_batch17_spec.sha256').read_text().split()[0])
    t=v['t3'];rows=t['tower'];cases={a['D'] for a in rows}
    b15=baseline('t5');tight={d for d,h in b15['verified_class_sums']}
    check('all five and tight 27',len(tight)==27 and cases==tight|{163,10343,77683,85507,462883})
    gate_min=Counter()
    for row in rows:
        check('three ordinary conditions',bool(row['gate_K']))
        if row['gate_K']:gate_min[min(row['gate_K'])]+=1
        for c in row['collar']:
            a=Q(1,2)
            for lo,hi,z in c['cells']:
                check('sigma coverage',Q(lo)==a<Q(hi));a=Q(hi)
                if z['signed'] is None:check('undefined ratio',z['px'][0]<=0<=z['px'][1])
            check('sigma upper endpoint',a==1)
        masses=[c['integrated_PX_debit'] for c in row['collar']]
        check('positive kernel mass contraction',all(b[0]<=a[1] for a,b in zip(masses,masses[1:])))
        check('all deep signs',all(c['whole_open_strip_negative'] for c in row['collar'][4:]))
    challenge=next(a for a in rows if a['D']==462883)['collar'][0]
    check('genuine singular ratio',challenge['points']['5/8']['px'][1]<0<challenge['points']['3/4']['px'][0]
          and all(z['ordinary'][0]>0 for lo,hi,z in challenge['cells'] if Q(hi)>Q(5,8) and Q(lo)<Q(3,4)))
    check('Abel independent controls',all(a['cert'] for a in t['theta']['abel'].values()))
    w=t['weil']['rows'];ph=Counter(r['phase'] for r in w)
    check('compact grid',len(w)==33*3*2*2*4 and all(r['C_upper']==0 for r in w if r['H']==12252240))
    check('certified phases',all(r['phase']==('positive' if r['lambda_prefix'][0]>r['C_upper'] else
          'negative_direction' if r['lambda_prefix'][1]<-r['C_upper'] else 'undecided') for r in w))
    s=v['t1']['shells']
    check('increasing support',all(a['g']<b['g'] and a['adaptive']<b['adaptive'] for a,b in zip(s,s[1:])))
    for a in s:
        z=next(w for w in a['widths'] if w['W']==a['adaptive'])
        check('support pincer certified growth',z['active_prime_floor']>=a['target'])
    check('LEG-GUARD-05',next(z for z in s[-1]['widths'] if z['W']==60060)['g']==0)
    q=v['t2']['gate'];check('TP-GUARD-03',all(not a['stable'] for a in v['t2']['adaptive'] if a['alpha']==60))
    check('proper subperiod success and full-period failure',all(i['union_cert']<=0 for i in q) and
          any(v>0 for i in q for c in i['channels'] for m,v in c['cylinder_floors'].items() if int(m)<c['D']))
    r=v['t4']['rows'];check('ratchet and ownership',all(i['new']==i['old']+i['R']-i['B']+i['J']-i['K']
         and i['common']-i['retained']==sum(z for p,z in i['owners']) and all(i['d']%p for p,z in i['owners']) for i in r))
    check('6 rails',set(i[2]['rail'] for i in v['t4']['rails'])==set(range(0,12,2)))
    check('A7 challenge',any(i['retained']==0<i['new'] for i in r))
    groups=dict(t3=['tower17.py','theta17.py','abel17.py','compact17.py','t3run.py'],t1=['t1run.py'],t2=['t2run.py'],t4=['t4run.py','b17_owner.cpp'])
    sloc={t:sum(sum(bool(l.strip()) and not l.lstrip().startswith(('#','//')) for l in (D/p).read_text().splitlines())
                for p in pp) for t,pp in groups.items()}
    shares={k:{t:tracks[t][k]/sum(a[k] for a in tracks.values()) for t in tracks} for k in ('cpu','wall')}
    for k in shares:check(k+' allocation',shares[k]['t3']>=0.50 and shares[k]['t4']<0.25)
    check('engineering implementation share',sloc['t3']>=sum(sloc.values())/2)
    out=[]
    def result(track,topic,scope,values):out.append([track,topic,scope,*values])
    for a in rows:
        result('T3','ordinary and PX',str(a['D']),[min(a['gate_K']),a['ordinary']['optimized'][-1][0],a['PX']['optimized'][-1][0],'K, sufficient ordinary k, sufficient PX k'])
    for d,a in t['theta']['abel'].items():result('T3','independent Abel floor',d,[min(z[2] for z in a['cells']),a['truncation'],len(a['cells']),'nano L(s)/s, T, cells'])
    for (disc,b),rr in __import__('itertools').groupby(sorted(w,key=lambda r:(r['disc'],r['stretch'])),key=lambda r:(r['disc'],r['stretch'])):
        c=Counter(r['phase'] for r in rr);result('T3','compact Weil phases',f'{disc}/{b}',[c['positive'],c['undecided'],c['negative_direction'],'positive, unresolved, certified negative'])
    for a in s:result('T1','terminal support',a['S'],[a['critical'],a['adaptive'],a['g'],'first width, rounded width, active prime cofactors'])
    for a in v['t2']['adaptive']:result('T2','adaptive energy',f"{a['alpha']}/{a['disjoint']}",[a['pair'][0]['best'],a['pair'][1]['best'],a['stable'],'old optimum, new optimum, nonincreasing'])
    for a in q:result('T2','three-conductor union',a['q'],[a['distinct_floor'],a['physical_losses'],a['union_cert'],'distinct floor, clipped union deaths, surplus'])
    for i in r:result('T4','retained stock',f"{i['E']}/{i['W']}/{i['d']}",[i['common'],i['retained'],i['ratio'],'common old winners, retained, blocking ratio'])
    with (D/'batch17_summary.csv').open('w',newline='') as f:
        writer=csv.writer(f);writer.writerow(['track','result','parameters','value_1','value_2','value_3','units_or_meaning']);writer.writerows(out)
    guards={'RH-GUARD-25a/b/c':'full-tail criterion on each span; negative prefix and unresolved enclosures retained',
            'RH-GUARD-27':'single n=1 sufficient dips and separate endpoint hypotheses retained','RH-GUARD-28':'zero denominator tested; independent even reflection falsified',
            'LEG-GUARD-05':'fixed strip repeats g=0 and width-minus-one fails at every threshold','TP-GUARD-03':'all prime cutoffs tested',
            'TP-GUARD-04':'global, CRT-conditioned and observed origin outputs separated',
            'GB-GUARD-12/13/15/16':'moving donor overlap and disjoint LPF replay, all species-restricted wins'}
    audit=dict(batch=17,tracks=tracks,shares=shares,allocation_basis='serial first + fresh replay, CPU including native/compiler children; wall is active measured runner time',
       engineering_basis='new nonblank noncomment track implementation lines as auditable engineering proxy; common harness, reports and historical imports excluded',
       source_lines=sloc,gate_min_K=dict(gate_min),all_later_collar_sign_start={a['D']:next(c['k'] for c in a['collar'] if c['whole_open_strip_negative']) for a in rows},weil_phases=dict(ph),guards=guards,soundness_violations=len(failures),failed_checks=failures,
       scope='Research-level interval and integer receipts. The owning Lean declarations were read; no new Lean compilation.',
       scope_amendments=['Added quarter-width compact controls after unit-width zeta remained inconclusive.','Added family-preserving Abel bin sharpening and whole-strip collar sign certificate.'],
       versions=dict(python=platform.python_version(),numpy=np.__version__,mpmath=mpmath.__version__,gmpy2=gmpy2.version()),
       input_hashes={f'{p.parent.name}/{p.name}':sha(p.read_bytes()) for p in [P/'t5.json',P/'batch15_audit.json',B16/'batch16_audit.json',*[B16/(t+'.json') for t in tracks]]},
       artifacts={p:sha((D/p).read_bytes()) for p in ['prospective_batch17_spec.json','ARITHMETIC_IDENTITIES_Batch17.md','REPORT_Codex_GapPlacement_Batch17.md','batch17_summary.csv','publish17.py']})
    (D/'batch17_audit.json').write_bytes(enc(audit))
    if failures:raise RuntimeError(failures)
    print('shares',shares,'sloc',sloc,'phases',ph)
if __name__=='__main__':main()

