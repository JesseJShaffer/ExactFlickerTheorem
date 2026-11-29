"""Cross-track audit and tiered ledger. Fresh processes regenerate every input receipt."""
from common20 import *
from reproduce import TRACKS
from collections import Counter
from fractions import Fraction as Q
import csv,io
from verify_cert import fundamental,setup,S,X
def publish():
    # Explicit exceptions never disappear under python -O.
    passed=Counter()
    def check(group,condition):
        if not condition:raise AssertionError(group)
        passed[group]+=1
    files={}
    for track,producers in TRACKS.items():
        for name,outputs in producers:
            c=read(HERE/(name+'_custody.json'))
            check('fresh_interpreter_byte_replay',c['first']==c['replay']=={n:digest(HERE/(n+'.json')) for n in outputs})
            files.update(c['first'])
    upstream={}
    for name in ('t1','t2','t4','t3_lean_cert','t3_weil_columns'):
        expected=read(B19/'batch19_audit.json')['tracks'][name]['replay']['sha256']
        check('upstream_custody',digest(B19/(name+'.json'))==expected)
        upstream['B19/'+name]=expected
    for track,name in [('t3','t3'),('t4','t4_fibres')]:
        expected=read(B18/'batch18_audit.json')['tracks'][track]['accepted_runs'][name]['sha256']
        check('upstream_custody',digest(B18/(name+'.json'))==expected)
        upstream['B18/'+name]=expected
    portable=read(HERE/'t3_portable.json')
    check('portable',portable==dict(isolated_stdlib=True,one_unit_debit_mutation_rejected=True,
          verified={'t3_deep_desert_cert':12,'t3_m4_lean_cert':35,'t3_lean_champions_pack':71}))
    records=[]
    def add(tier,track,case,metric,value,scope):
        records.append([tier,track,str(case),metric,value,scope])
    for track,metric,statement in [
        ('T1','two chiral telescopes','b^2 P(b)-sum (2k+1)P(k)'),
        ('T2','one shared phase','physical bitwise union on stride lcm(D_i/p)'),
        ('T3-A','owner partition','UNIT + dyadic + small odd Pven + large prime heads'),
        ('T3-A','finite wheel collar','signed one-sided Mellin functional on divisors of W'),
        ('T3-B','k-free restoration','prefix minus signed omitted depths equals full'),
        ('T4','bucket reserve','sum max(h-v,0) over disjoint buckets and banks')]:
        add('A',track,'identity',metric,statement,'hypotheses and derivations in the identities sheet')
    for track,guard,scope in [('T1','LEG-GUARD-05','frozen head, guarded H1 and actual clipping'),('T2','Gate 4','proper common period and origin loss'),('T3-A','RH-GUARD-28','one-sided Mellin collar'),('T3-A','RH-GUARD-29','fixed-depth obstruction; high-depth boundary separately derived'),('T3-B','RH-GUARD-30','fixed coercive comparison and atomic tail hypothesis'),('T3-B','RH-GUARD-25b','co-scaled Gram conditioning'),('T4','GB-GUARD-18','joint floor zero iff both banks fully saturated')]:
        add('B',track,'boundary',guard,scope,'hypothesis-dependent')
    for r in read(HERE/'t1.json')['rows']:
        S0=r['S'];p,m=[w['prime'] for w in r['windows'][0]]
        check('T1',0<r['predictive_floor']<=r['oracle']==p+m and r['delta4_increment']==p-m)
        check('T1',r['chart_dp'][-1]>=max(r['charts'].values()))
        for window in r['windows']:
            check('T1',all(t['integer_sandwich']==[t['prime']]*2 for t in window))
            N=sum(t['N'] for t in window)
            # Pooled unsigned meter on exactly the same endpoints as the two-lane meter.
            pooled=[N*(1-Q(sum(t['comp'][1-i] for t in window),sum(t['all'][i] for t in window))) for i in (0,1)]
            a=S0*S0+1;b=(S0+1)**2-int(N==S0)
            sandwich=[math.ceil(pooled[0]*Q(a*a,b*b)),math.floor(pooled[1]*Q(b*b,a*a))]
            check('T1',sandwich[0]<=p+m<=sandwich[1])
            add('C','T1',f'{S0}/{N}','pooled unsigned sandwich',sandwich,'same clipped carrier')
        for name,v in [('H1 floor',r['predictive_floor']),('G6 surplus',r['predictive_floor']-1),('pi+',p),('pi-',m),('delta4',p-m),('odd-only shell slots',S0),('through-13 candidates',r['fixed13_candidate_count']),('delta(x/log x)',r['classical_x_over_log_difference']),('unsplit signed quotient bracket',r['unsplit_signed_meter_integer_envelope'])]:
            add('C','T1',S0,name,v,'same open shell')
    owners=read(HERE/'t2_owners.json')['rows']
    for row,r0 in zip(read(HERE/'t2.json')['rows'],owners):
        q=row['q'];check('T2',q==r0['q'] and len(row['records'])==27)
        for r,o in zip(row['records'],r0['origins']):
            p=r['p'];ds=r['conductors'];m=r['stride'];check('T2',all(d//math.gcd(d,m)==p for d in ds))
            for carrier,c in enumerate(r['carriers']):
                V=p*c['t']-c['s']**2
                check('T2',V==c['V'] and (c['surplus']>0)==(c['s']>p*c['loss'] and (c['s']-p*c['loss'])**2>(p-1)*V))
                for k in ['surplus','ratio','eta_C1']:add('C','T2',f'{q}/{ds}/{carrier}',k,c[k],'odd, through-13 and q-rough carriers in order')
            check('T2',sum(r['carriers'][-1]['origin'])-r['carriers'][-1]['loss']==o['winners'])
    for r in read(HERE/'t4.json')['rows']:
        E=r['E'];case=f"{r['n']}!/{E}/{r['A']}/{r['d']}"
        for n,l,u,lw,cc,w in r['omc']:check('T4',lw==l-w and cc==n-l-u+w)
        ret,blk,rel=r['middle'];check('T4',r['omc'][1][-1]==ret+rel+r['crossings'][1])
        for z in r['tiles']:
            for bank,maxwin in zip(z['terms'],(ret,rel)):
                tot,hit,raw,fix,full,t=bank;check('T4',0<=full<=fix<=raw and tot>=hit)
                for coarse,cap,floor,sat,nb,hist in t:
                    check('T4',sum(h*k for h,v,k in hist)==tot-hit and sum(min(h,v)*k for h,v,k in hist)==cap)
                    check('T4',sum(k for h,v,k in hist if v>=h)==sat and sum(k for h,v,k in hist)==nb and 0<=floor<=maxwin)
                check('T4',t[0][2]<=t[1][2]<=t[2][2])
            for k in range(3):
                check('T4',z['joint'][k]==sum(b[-1][k][2] for b in z['terms']))
                add('C','T4',case+f"/{z['tile']}/{z['residue']}",['odd joint','through-13 joint','full Pven joint'][k],z['joint'][k],'repeated middle only')
    shadow=read(HERE/'t4_shadows.json');check('T4',len(shadow)==600)
    for sh,z in zip(shadow,read(HERE/'t4.json')['rows']):
        check('T4',sum(c for l,u,s,c in sh['poly'] if l==u==0)==z['omc'][1][-1])
    laws=read(HERE/'laws.json');check('T3-A',len(laws['critical'])==960)
    for key,v in laws['high_depth_boundaries'].items():add('B','T3-A',key,'high-depth c boundary',v,'normalized debit; worst-medium logarithmic boundary')
    for r in laws['critical']:
        check('T3-A',r['first']>=0 and 0<=r['normalized_J'][0]<=r['normalized_J'][1])
        add('C','T3-A',f"{r['D']}/{r['medium']}/{r['model']}/{r['label']}",'first positive k',r['first'],'specified Euler medium and hypothetical L1')
    src={z['D']:z for z in read(B18/'t3.json')['screen']['records']}
    dip=read(HERE/'t3_dipoles.json');check('T3-A',set(src)<={r['D'] for r in dip})
    for r in dip:
        d=r['D'];check('T3-A',1+r['even']+r['compressed']+r['head']==-d*r['h'])
        check('T3-A',r['even']==(0 if d%8==7 else -2*d*r['h']))
        if d in src:check('T3-A',r['P']==src[d]['P'] and r['h']==src[d]['h'])
        add('C','T3-A',d,'odd-block cancellation',r['cancellation'],'exact disjoint Wave-0')
        add('C','T3-A',d,'fourth power of net odd dipole over UNIT',r['residual_over_UNIT_fourth'],'4*abs(C+P)^4/D')
        credit=abs(r['compressed'])+abs(r['head'])-abs(r['compressed']+r['head'])
        add('C','T3-A',d,'fourth power of cancelled mass over UNIT',str(Q(4*credit**4,d)),'4*credit^4/D')
    for name in ('t3_m4_lean_cert','t3_lean_champions_pack','t3_deep_desert_cert'):
        z=read(HERE/(name+'.json'))
        if z['kind']=='champions':
            check('T3-A',{v['D'] for v in z['records']}==set(src)|{300000007})
            g=z['grh51a'];check('T3-A',len(g['headers'])==71 and g['order2_ray'][-1]>0 and
                  [v['D'] for v in g['order4_only']]==[300000007] and g['order4_only'][0]['F4_minus_4F2_lower']>0)
        for r in z['records']:
            d=r['D'];x,N,tail,mult=setup(d);check('T3-A',fundamental(d) and [r[k] for k in ('xlo','N','tail','mult')]==[x,N,tail,mult])
            for k,v,lo in zip((0,2,4),r['debit'],r['lower']):
                check('T3-A',lo==(2*r['h']*2**k*S*S-mult*(v+tail))//S and lo>0)
                add('C','T3-A',f'{name}/{d}/{k}','endpoint lower numerator',lo,'denominator 2^84')
    for r in read(HERE/'t3_deep_desert.json'):
        check('T3-A',r['best']==sorted(r['all_rows'],key=lambda v:(Q(v[1]**2,v[0]),v[0]))[:3])
    high={(z['frame'],z['shape'],z['M'],z['d']):z for z in read(HERE/'t3_precision.json')['rows']}
    pens=read(HERE/'t3_pencils.json')['rows'];hz=read(HERE/'t3_horizons.json')
    horizons={(z['frame'],z['shape'],z['M'],z['d']):z for z in hz}
    originals={(z['frame'],z['shape'],z['M'],z['d']):z for z in read(HERE/'t3_weil.json')}
    comparisons=read(HERE/'t3_continuation.json')['rows']
    check('T3-B',len(hz)==len(pens)==len(originals)==len(comparisons)==720)
    for z in pens:
        key=(z['frame'],z['shape'],z['M'],z['d']);h=horizons[key];base=originals[key];sc=10**12
        lower,upper=[Q(v,sc) for v in z['intersection']['raw']]
        check('T3-B',any(v[0]>0 for v in z['integer'].values()) or (key in high and high[key]['raw'][0]>0))
        if key in high:
            a,b=[Q(v,10**16) for v in high[key]['raw']]
            lower=max(lower,a);upper=min(upper,b)
        check('T3-B',0<lower<=upper and h['min_H']==[h['permanent_H']]*2 and h['unresolved_earlier_atomic_cuts']==0)
        add('C','T3-B',key,'raw minimum interval',[str(lower),str(upper)],'signed full pencil')
        add('C','T3-B',key,'signed H minimum',1,'full signed continuation')
        add('C','T3-B',key,'zero-tail H minimum',h['permanent_H'],'all prior atomic cuts checked')
        # Coercive comparison transfers the final positive lower bound even at sub-picounit scale.
        check('T3-B',z['gram'][0]>0)
        gramhi=Q(z['gram'][1],sc);dl=max(Q(z['intersection']['mu'][0],sc),lower/gramhi)
        du=Q(z['intersection']['mu'][1],sc);check('T3-B',0<dl<=du)
        add('C','T3-B',key,'Gram minimum interval',[str(dl),str(du)],'signed full pencil')
        # D00=G00<=||G||; supremum of normalized inverse Sobolev symbol <= ((1+rho)/(1-rho))^(2s).
        order={'Fejer':2,'Hann':3,'B3':4,'Sonine':2}[z['shape']]
        whi=gramhi*Q(5,3)**(2*order)
        wl=max(Q(z['intersection']['weighted'][0],sc),lower/whi);wu=Q(z['intersection']['weighted'][1],sc);check('T3-B',0<wl<=wu)
        add('C','T3-B',key,'weighted minimum interval',[str(wl),str(wu)],'signed full pencil')
        head=next((H for H,C,m in base['horizons'] if m>0 or Q(2*C,sc)<lower or H>=h['permanent_H']),None)
        check('T3-B',head is not None);add('C','T3-B',key,'least certified grid head/norm horizon',head,'five-horizon grid')
    check('guards',63%4==3 and 63%9==0 and all(k*k%4==1 for k in range(1,512,2)))
    check('guards',math.gcd(17*17,30030)==1 and 19*17*17<19**3 and (19*17*17)%17==0)
    check('guards',next(z for z in src.values() if z['D']==85507)['P']==37)
    body=io.StringIO(newline='');wr=csv.writer(body,lineterminator='\n');wr.writerow(['tier','track','case','metric','value','scope'])
    wr.writerows(records);stream=body.getvalue().encode();dst=HERE/'batch20_summary.csv'
    if '--replay' in sys.argv:check('ledger',dst.read_bytes()==stream)
    else:dst.write_bytes(stream);check('ledger',dst.read_bytes()==stream)
    for directory,names in [(B19,['common19.py','weil19.py','gold19.py','stress19.py']),
                             (B18,['core18.py','interval18.py','screen18.py','weil_function18.py','fibres18.py','b18_factors.cpp']),
                             (HERE.parent/'Codex_GapPlacement_Batch16',['balls16.py','t2gen.py','t4gen.py'])]:
        for name in names:upstream[str((directory/name).relative_to(HERE.parent))]=digest(directory/name)
    return dict(soundness_violations=0,checks=dict(passed),numeric_receipts=files,upstream_sha256=upstream,
      source_sha256={p.name:digest(p) for pattern in ('*.py','*.cpp') for p in sorted(HERE.glob(pattern))},
      tier_rows=dict(Counter(v[0] for v in records)),
      summary_sha256=digest(dst),coverage={'shells':4,'twin_scales':16,'gold_apertures':600,'gold_tile_configurations':4800,
        'pencils':720,'deep_precision_pencils':len(high),'finite_depth_tests':960},verification='predicate checks and independent byte replays on the declared domains')
if __name__=='__main__':save('batch20_audit.json',publish())
