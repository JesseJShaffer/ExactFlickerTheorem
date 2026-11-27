"""Audit scientific payloads, independent integer witnesses, source custody and finite scope."""
from common19 import *
import csv,io
from collections import Counter
import verify_cert19
from balls16 import *
from sympy import factorint
TRACKS=('t3_ladder','t3_lean_cert','t3_census','t3_stress','t3_weil_columns','t3_weil','t3_spectral_laws','t4','t2','t1')
def count_fund(N):
    root=math.isqrt(N);mu=[1]*(root+1);prime=[True]*(root+1)
    for p in range(2,root+1):
        if prime[p]:
            for j in range(p,root+1,p):mu[j]*=-1;prime[j]=False
            for j in range(p*p,root+1,p*p):mu[j]=0
    def odd(n,j):
        return sum(mu[d]*((n//(d*d)+4-j)//4) for d in range(1,math.isqrt(n)+1,2))
    return odd(N,3)+odd(N//4,1)+odd(N//8,1)+odd(N//8,3)
def prime_cert(n,bank):
    if n==2 or str(n) in bank:return
    fs={int(p):int(e) for p,e in factorint(n-1).items()}
    assert math.prod(p**e for p,e in fs.items())==n-1
    codes=[]
    for p,e in sorted(fs.items()):
        prime_cert(p,bank)
        a=next(a for a in range(2,n) if pow(a,n-1,n)==1 and math.gcd(pow(a,(n-1)//p,n)-1,n)==1)
        codes.append([p,e,a])
    bank[str(n)]=codes
def audit():
    checks=[];rows=[];recs={}
    def ck(test,value):
        if not value:raise ValueError(test)
        checks.append(test)
    def emit(t,name,case,k,value):rows.append([t,name,case,k,value])
    for t in TRACKS:
        a,b=[read(D/f'{t}_{s}.json') for s in ('first','replay')];digest=sha((D/(t+'.json')).read_bytes())
        ck(t+' fresh byte replay',a['pid']!=b['pid'] and a['sha256']==b['sha256']==digest and a['mode']=='first' and b['mode']=='replay')
        recs[t]=dict(first=a,replay=b,byte_identical=True)
    u=read(D/'t3_census.json');p=upstream('t3')['census'];s=read(D/'t3_stress.json');cert=read(D/'t3_lean_cert.json')
    ck('independent squarefree classes',p['count']==count_fund(10**7) and u['count']+p['count']==count_fund(50*10**6))
    ck('block and point signs',u['flagged']==[len(u['details']),0] and len(set(z['D'] for z in u['details']))==len(u['details']) and all(10**7<z['D']<=50*10**6 and 0<z[k][0]<=z[k][1] for z in u['details'] for k in ('M0','M2')))
    ck('portable integer verification',verify_cert19.check(D/'t3_lean_cert.json')==len(cert['records']) and sorted(cert['champions'])==sorted(z['D'] for z in upstream('t3')['screen']['records']))
    ck('ramified desert',any(z['D']==85507 and z['P']==37 and z['split']==61 for z in upstream('t3')['screen']['records']))
    for z in read(D/'t3_ladder.json'):
        ck('crossing '+str(z['m']),0<z['x'][0]<z['x'][1] and z['D'][0]<z['D'][1])
        emit('T3A','crossing',z['m'],'conductor interval',z['D'])
    for z in s['rows']:
        ck(str([z['D'],z['medium'],z['label']]),all(0<=a<=b for k in ('critical','Jmass') for a,b in z[k]) and all(v['first_certified'] is not None for v in z['tests'].values()))
        for k,v in z['tests'].items():emit('T3A','stress',[z['D'],z['medium'],z['label'],k],'first possible / certified',[v['first_possible'],v['first_certified']])
    beyond=s['beyond'];ck('three points beyond Watkins',300000000<beyond['D']<read(D/'t3_ladder.json')[1]['D'][0] and all(beyond['D']%p for p in range(2,math.isqrt(beyond['D'])+1)) and min(beyond['lower'])>0)
    emit('T3A','ordinary census',[p['cap'],u['cap']],'new fields; refine; min refined lower in billionths',[u['count'],u['flagged'],min(z['M0'][0] for z in u['details'])])
    v=read(D/'t3_weil.json');law=read(D/'t3_spectral_laws.json')
    ck('strict decay at every measured doubling',all(t['mu_exponent'][0]>0 for t in law['rates']))
    ck('full Gram symbols',len(law['gram'])==13 and min(z['lower'] for z in law['gram'])>0)
    ck('prescribed spectral grid',len([z for z in v if z['spacing']==4])==360 and len(v)==390 and len(law['rates'])==325)
    old={(z['disc'],z['shape'],z['b'],z['M']):z['full'] for z in upstream('t3')['weil']['frames']}
    for z in v:
        key=[z[k] for k in ('d','shape','b','spacing','M')]
        ck('matrix '+str(key), all(0<z[k][0]<=z[k][1] for k in ('raw','mu','gram')) and all(t['margin']<=z['mu'][1] for t in z['horizons']))
        if z['spacing']==4 and (v0:=old.get((z['d'],z['shape'],z['b'],z['M']))):ck('legacy raw '+str(key),max(v0['lower'],z['raw'][0])<=min(v0['upper'],z['raw'][1]))
        for k in ('mu','raw','symbol'):emit('T3B','full',key,k,z[k])
        for t in z['horizons']:emit('T3B','prefix',key+[t['H']],'whitened lower after norm tail',t['margin'])
    for z in law['rates']:emit('T3B','doubling',z['key']+[z['M']],'mu log2 decline / 1e9',z['mu_exponent'])
    gold=read(D/'t4.json');g=gold['rows'];ck('factorial apertures',len(g)==540 and len({(z['E'],z['A'],z['d']) for z in g})==len(g))
    from gold19 import unpack
    factor_rows={};gpf_owners=[]
    for batch,sections in ((17,upstream('t4_fibres')['segments']),(18,gold['segments18'])):
        for name,meta in sections.items():
            factors,exponents,species=unpack(meta);first=meta['first']
            addresses=first+2*np.arange(meta['n'],dtype=np.int64)
            ck('factor product '+str([batch,name]),np.array_equal((factors**exponents).prod(axis=1),addresses)
               and np.all((exponents==0)==(factors==1)) and np.all((factors[:,1:]==1)|(factors[:,1:]>factors[:,:-1])))
            factor_rows[batch,name]=(first,species==1,factors[:,0],factors.max(axis=1))
    for z in g:
        o,n=z['OMC'];K=z['K'];H=z['H'];B=z['B'];R0=z['R'];J=z['J'];d=z['d'];ten=z['tensor']
        ck('transition '+str([z['E'],z['A'],d]),o[-1]-K==H and H-B+R0+J==n[-1] and sum(x for p,x in z['release_owners'])==R0 and
             all(d%p for p,x in z['release_owners']+z['block_owners']) and all(v<=R0 for v in z['release_floors']) and
             [sum(n for k,n in t) for t in ten[:3]]==[H-B,B,R0] and all(v[3]==v[1]-v[-1] and v[4]==v[0]-v[1]-v[2]+v[-1] for v in (o,n)))
        key=[z['n'],z['E'],z['A'],d]
        n,E,A,d=key;batch=18 if n==18 else 17
        gap=(n-1)*(n-2);first=10081+gap
        a=np.arange(first,10081+z['width'],2,dtype=np.int64)
        def lookup(name,address):
            origin,prime,least,greatest=factor_rows[batch,name]
            ix=(address-origin)//2
            assert np.all(address==origin+2*ix) and ix.min()>=0 and ix.max()<len(prime)
            return prime[ix],least[ix],greatest[ix]
        left=lookup('lower',a)[0];older,ol,og=lookup(f'{n}-0',E-a)
        newer,nl,ng=lookup(f'{n}-{d}',E+d-a)
        release=left & ~older & newer;block=left & older & ~newer
        def counts(labels,mask):return sorted(Counter(map(int,labels[mask])).items())
        rg=counts(og,release);bg=counts(ng,block)
        ck('physical PA and opposite owners '+str(key),
           np.count_nonzero(left&older)==H and np.count_nonzero(release)==R0 and np.count_nonzero(block)==B and
           counts(ol,release)==list(map(tuple,z['release_owners'])) and counts(nl,block)==list(map(tuple,z['block_owners'])) and
           sum(c for _,c in rg)==R0 and sum(c for _,c in bg)==B and
           np.array_equal((E//A-a//A-(a%A>E%A))*A+(E%A-a%A)%A,E-a))
        gpf_owners.append([key,rg,bg])
        emit('T4','balance',key,'H,B,R,J',[H,B,R0,J])
        for i,((y,head,raw,tail),fl) in enumerate(zip(z['caps'],z['release_floors'])):
            emit('T4','pre-outcome cap',key+[y],'head/H; tail/H; total/H; release floor',[ratio(head,H),ratio(tail,H),ratio(head+tail,H),fl])
            u=z['old_tail_union_caps'][i];rh,rr,rt,ru=z['release_caps'][i]
            bank=z['release_bank'];rf=z['release_union_floors'][i]
            ck('distinct quotient cap '+str(key+[y]),
               0<=u<=tail<=raw and B<=head+u<=H and
               0<=ru<=rt<=rr and rf==bank-rh-ru and fl==max(0,bank-rh-rt) and fl<=rf<=R0)
            emit('T4','distinct quotient cap',key+[y],'union tail/H; total/H; old floor; release floor',
                 [ratio(u,H),ratio(head+u,H),H-head-u,rf])
    exhausted=[z for z in g if z['n']<=17 and z['H']==z['B']]
    ck('all historical exhaustions with a prospective release',Counter(z['d'] for z in exhausted)==Counter({2:34,24:2}) and min(z['release_floors'][1] for z in exhausted)>0)
    for d,least in [(2,3),(24,6)]:
        ck('cube cutoff release reserve '+str(d),min(z['release_union_floors'][0] for z in g if z['d']==d and z['H']==z['B'])==least)
    ck('larger shifts through 18!',all(z['caps'][2][1]+z['caps'][2][3]<z['H'] for z in g if z['d'] in (5040,2310,39916800)))
    twin=read(D/'t2.json')
    for z in twin['rows']:
        ck('library maximum '+str(z['q']),z['best']['surplus']==max(r['surplus'] for r in z['records']) and len(z['records'])==twin['candidates'])
        emit('T2','finite scaling',z['q'],'shared variance ratio; successive eta / 1e9',[z['shared_variance_ratio'],z.get('shared_secant_eta')])
        for v in z['records']:
            h=v['p'];s=v['s'];t=v['t'];loss=v['loss'];key=[z['q'],v['pair'],h]
            ck('phase '+str(key),v['floor']<=v['minimum'] and v['surplus']<=v['physical_wins'] and v['variance']==[h*t-s*s,h*h] and
                 (v['surplus']>0)==(s>h*loss and v['discriminant']>0))
            ck('relaxed phases '+str(key), v['relaxed_surplus']<=v['relaxed_minimum']-loss<=v['minimum']-loss)
            emit('T2','matched benchmark',key,'individual; relaxed; synchronized',[v['single_channel_floors'],v['relaxed_surplus'],v['surplus']])
            emit('T2','shared phase',key,'N; variance; signed surplus; eta(c=1)',[z['N'],v['variance'],v['surplus'],v['eta_c1']])
    bank={};shell=read(D/'t1.json')
    for z in shell:
        s=z['S'];prime=s*s+z['offset'];prime_cert(prime,bank)
        a,b,x,u=z['moments'];T=z['T']
        ck('shell '+str(s),s*s<prime<(s+1)**2 and T-a[0]-b[0]+x[0]==z['primes']==T-u[3] and z['prime_floor']==T-z['pincers'][0][1]-z['pincers'][1][1]+z['pincers'][2][0]>0)
        A=z['singleton'];ck('singleton '+str(s),A['optimal']==optimize(A['stages'],T)['optimal']<=min(v['optimal'] for v in z['anchors'])<=z['coarse_one_block'])
        emit('T1','whole shell',s,'singleton optimal; unrestricted one-block cap',[A['optimal'],z['coarse_one_block']])
        for v in z['anchors']:
            ck('whole shell DP '+str([s,v['anchor']]), optimize(v['stages'],T)['optimal']==v['optimal'] and sum(w['raw'] for w in v['stages'])==T-z['primes'])
            emit('T1','whole shell',[s,v['anchor']],'DP cost; actual prime count; certified floor',[v['optimal'],z['primes'],z['prime_floor']])
    with (D/'batch19_summary.csv').open('w',newline='') as out:
        w=csv.writer(out);w.writerow(['track','series','case','quantity','value']);w.writerows(rows)
    sources={p.name:sha(p.read_bytes()) for p in sorted([*D.glob('*.py'),*D.glob('*.cpp'),D/'prospective_batch19.json'])}
    imported={}
    for b,files in [(B18,['batch18_audit.json','t3.json','t4.json','t4_fibres.json','core18.py','interval18.py','boundary18.py','weil_function18.py','fibres18.py','screen18.py','b18_caps.cpp','b18_factors.cpp']),
                    (B16,['balls16.py','t2gen.py','t4gen.py']),(B14,['b14_common.py','t1_prospective.json'])]:
        for f in files:imported[str((b/f).relative_to(R))]=sha((b/f).read_bytes())
    report=dict(byte_identical=True,failed_checks=[],soundness_violations=0,check_count=len(checks),checks_sha256=sha(enc(checks)),tracks=recs,source_sha256=sources,upstream_sha256=imported,primality_certificates=bank,physical_gpf_owner_tables_sha256=sha(enc(gpf_owners)),
                summary_rows=len(rows),summary_sha256=sha((D/'batch19_summary.csv').read_bytes()))
    (D/'batch19_audit.json').write_bytes(enc(report))
    print('passed',len(checks),'checks;',len(rows),'summary rows.')
if __name__=='__main__':audit()

