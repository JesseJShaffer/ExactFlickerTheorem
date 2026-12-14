#!/usr/bin/env python3
"""Independent post-opening EFT audit. Python stdlib only; source-generated physical
sets, with integer bitsets for large Goldbach carriers. Archive used for comparisons."""
import argparse,bisect,collections,gzip,json,math,pathlib,random,struct,zipfile
from math import isqrt
from functools import lru_cache
from fractions import Fraction as F
@lru_cache(None)
def primes(n):
    if n<2:return ()
    b=bytearray(b'\1')*(n+1);b[:2]=b'\0\0'
    for p in range(2,isqrt(n)+1):
        if b[p]:b[p*p::p]=bytes((n-p*p)//p+1)
    return tuple(p for p in range(2,n+1) if b[p])
def root(n,k):
    a,b=0,1<<((n.bit_length()+k-1)//k)
    while b-a>1:
        m=(a+b)//2
        if m**k<=n:a=m
        else:b=m
    return b if b**k<=n else a
def geom(n,i=0):
    w=(min(2*n,4*isqrt(n)+1),root(n*n,3),root(n**3,4),root(n**7,8))[i]
    return max(n*n+1,n*(n+1)-w//2),w
def euclid(a,b):
    while b:a,b=b,a%b
    return abs(a)
def gauss(n,a,w,full=False):
    lo=isqrt((a-1)//2)+1 if full else max(0,n-8);out=set()
    for b in range(lo,n+1):
        b2=b*b
        if b2>=a+w:break
        low=max(1,isqrt(max(0,a-b2-1))+1);high=isqrt(max(0,a+w-1-b2))
        if full:high=min(b,high)
        for k in range(low,high+1):
            x=b2+k*k
            if a<=x<a+w and (b+k)%2 and euclid(b,k)==1:out.add(x)
    return out

def pronic(n,ps,details=False):
    a,w=geom(n);h=root(n**3,8);p4=root(n,4);cap=min(w,n)
    j=bisect.bisect_right(ps,cap);end=bisect.bisect_right(ps,n)
    R=set(range(w))
    for p in ps[:j]:R.difference_update(range((-a)%p,w,p))
    C=collections.Counter();raw4=raw997=0;tail=set()
    bound=max(min(w,h),min(w,p4),min(w,997));small=ps[:bisect.bisect_right(ps,bound)]
    for ix in range(j,end):
        q=ps[ix];offset=(-a)%q
        if offset>=w:continue
        u=(a+offset)//q
        lp=next((p for p in small if u%p==0),bound+1)
        if lp>min(w,h):C[offset]+=1
        raw4+=lp>min(w,p4);raw997+=lp>min(w,997)
        if offset in R:tail.add(offset)
    U=set(C);survivors=R-tail
    assert R&U==tail
    out=dict(N=n,a=a,L=w,h38=h,R=len(R),raw38=sum(C.values()),raw14=raw4,raw997=raw997,union38=len(U),off_medium=len(U-R),exact_tail=len(tail),exact_prime_count=len(survivors),source_budget=len(R)-sum(C.values()),union_budget=len(R)-len(U),masked_budget=len(survivors),multiplicity=dict(collections.Counter(C.values())))
    if details:
        live={a+i for i in survivors};out.update(prime_addresses=sorted(live),Gaussian9_primes=len(gauss(n,a,w)&live),Gaussian_full_primes=len(gauss(n,a,w,True)&live))
    return out

def frame(n,i,ps):
    a,w=geom(n,i);z=isqrt(n);c=root((n+1)**2-1,3)
    odd=set(range(a+(a%2==0),a+w,2));med=collections.Counter();high=collections.Counter();H=odd.copy()
    for p in ps[:bisect.bisect_right(ps,n)]:
        if p==2:continue
        start=max(a,p*p);first=start+(-start)%p
        if first%2==0:first+=p
        hits=set(range(first,a+w,2*p))
        if p<=z:H-=hits
        elif p<=c:med.update(hits)
        else:high.update(hits)
    dead=set(med)|set(high);result={}
    for label,carrier in [('raw',odd),('G_N8',gauss(n,a,w)),('Gaussian_all',gauss(n,a,w,True))]:
        rough=H&carrier;A=sum(med[x] for x in rough);B=sum(high[x] for x in rough);P=sum(med[x]*high[x] for x in rough)
        live=rough-dead;assert len(live)==len(rough)-A-B+P
        chart=[a,*sorted(x for x in live if x>a),a+w];X=sum((y-x)*(y-x-1) for x,y in zip(chart,chart[1:]))
        result[label]=dict(odd_sites=len(carrier),T=len(rough),A=A,B=B,P=P,primes=len(live),Burau_X=X,interior=len(chart)-2,boundary_prime_omitted=int(a in live))
        if label=='Gaussian_all':assert live=={x for x in H-dead if x%4==1}
    return dict(N=n,theta=i,a=a,L=w,sets=result)

def read_archive(path):
    z=zipfile.ZipFile(path);base=z.namelist()[0].split('/')[0]+'/'
    def read(name):return z.read(base+name)
    def obj(name):return json.loads(read(name))
    return read,obj

def w1(path,extend):
    read,obj=read_archive(path);raw=gzip.decompress(read('w1/pronic.i32d.gz'));total=999999
    cols=[]
    for k in range(5):
        b=raw[k*4*total:(k+1)*4*total];inter=bytearray(4*total)
        for j in range(4):inter[j::4]=b[j*total:(j+1)*total]
        vals=[];s=0
        for (x,) in struct.iter_unpack('<i',inter):s+=x;vals.append(s)
        cols.append(vals)
    oldfail={n for n in range(100000,1000001) if cols[0][n-2]<=cols[1][n-2]};oldunion={n for n in range(2,100000) if cols[0][n-2]<=cols[4][n-2]}
    assert len(oldfail)==3415 and len(oldunion)==56
    selected=set(range(2,4097))|oldfail|oldunion|set(random.Random(41026).sample(range(100000,1000001),256))|{846564,133364,109735,3813,94410,63197,1024,4096,16384,65536,262144,1000000}
    ps=primes(max(extend+[1000000]));special={846564,133364,3813,9,1000000};fails=[];union=[];details=[];minimum={};histo=collections.Counter()
    for n in sorted(selected):
        r=pronic(n,ps,n in special);old=[cols[k][n-2] for k in range(5)]
        new=[r[k] for k in ('R','raw38','raw14','raw997','union38')];assert new==old,(n,new,old)
        if n in oldfail:fails.append(r['exact_prime_count'])
        if n in oldunion:union.append(r['exact_prime_count'])
        if n in special:details.append(r)
        for label,ok in [('small_2_4096',n<=4096),('replayed_deep',n>=100000),('legacy_deep_source_failures',n in oldfail),('legacy_low_union_failures',n in oldunion)]:
            if ok and (label not in minimum or r['exact_prime_count']<minimum[label]['exact_prime_count']):minimum[label]=r
        histo[r['off_medium']]+=1
    print('W1 legacy comparisons complete',len(selected),flush=True)
    frameout=[]
    for r in obj('w1/frames.json')['frames']:
        i=('pronic','two_thirds','three_quarters','seven_eighths').index(r['theta']);f=frame(r['N'],i,ps)
        for name in ('raw','G_N8'):
            for k in ('odd_sites','T','A','B','P','primes'):assert f['sets'][name][k]==r['rows'][name][k],(r['N'],name,k,f['sets'][name][k],r['rows'][name][k])
            assert f['sets'][name]['Burau_X']==r['rows'][name]['physical_burau']['exact_X']
        f['legacy_raw_grouped_floor']=r['rows']['raw']['physical_burau']['multi_floor'];frameout.append(f)
    return dict(legacy_rows_decoded=total,independent_pronic_rows=len(selected),legacy_column_matches=5*len(selected),deep_source_failures_replayed=len(fails),deep_source_failures_masked_min=min(fails),deep_source_failures_masked_nonpositive=sum(x<=0 for x in fails),low_union_failures_replayed=len(union),low_union_failures_masked_min=min(union),low_union_failures_masked_nonpositive=sum(x<=0 for x in union),minimums=minimum,off_medium_nonzero_rows=len(selected)-histo[0],special=details,frame_comparisons=frameout,extensions=[pronic(n,ps) for n in extend])

def odd_survivors(top):
    b=bytearray(b'\1')*((top+1)//2);b[0]=0
    for p in primes(isqrt(top)):
        if p==2:continue
        i=p*p//2;b[i::p]=bytes((len(b)-1-i)//p+1)
    return b

def gold_omc(E,b,block=1<<20):
    M=E//2;stop_old=M//2;stop_new=(M+1)//2;old=[0]*6;new=[0]*6;rel=blk=ent=0
    def pieces(i,j,delta):return int.from_bytes(b[i:j],'little'),int.from_bytes(b[M+delta-j:M+delta-i][::-1],'little')
    def add(out,L,U,n):
        l=L.bit_count();u=U.bit_count();w=(L&U).bit_count();d=[n,l,u,l-w,n-l-u+w,w]
        for k in range(6):out[k]+=d[k]
    for i in range(1,stop_old,block):
        j=min(i+block,stop_old);L,U=pieces(i,j,0);_,V=pieces(i,j,1)
        add(old,L,U,j-i);add(new,L,V,j-i);rel+=(L&V&~U).bit_count();blk+=(L&U&~V).bit_count()
    if stop_new>stop_old:
        L,V=pieces(stop_old,stop_new,1);add(new,L,V,stop_new-stop_old);ent=(L&V).bit_count()
    assert new[5]-old[5]==rel-blk+ent
    return dict(E=E,omc=old,next_omc=new,release_block_enter_exit=[rel,blk,ent,0])

def gold(path,extension):
    _,obj=read_archive(path);ref=obj('gt/receipt.json')['goldbach'];targets=sorted(map(int,ref));b=odd_survivors(max(targets+[extension])+2);res=[]
    for E in targets+[extension]:
        r=gold_omc(E,b)
        if str(E) in ref:
            for k in ('omc','next_omc','release_block_enter_exit'):assert r[k]==ref[str(E)][k],(E,k,r[k],ref[str(E)][k])
            r['original_P5_P7_head23']=ref[str(E)]['head23_cellwise_floors'];r['original_head29_P5_P7']=[sum(max(0,-(-c[k]//den)) for c in ref[str(E)]['physical_head_rail_seam_cells'] if c['head']==29) for k,den in [('P5',9),('P7',16)]]
        r['small_prime_header_winners']=[p for p in primes(29) if p>2 and p<E//2 and b[(E-p)//2]]
        r['exact_head29_winners']=r['omc'][5]-len(r['small_prime_header_winners']);res.append(r)
    witnesses=[]
    for p in primes(isqrt(extension)):
        if p<15001:continue
        a=extension-p*p
        if 3<=a<extension//2 and a%2 and b[a//2]:witnesses.append([a,p*p,p])
    return dict(results=res,odd_bitmap_length=len(b),generated_source_horizon=isqrt(max(targets+[extension])+2),original_omc_cells_matched=48,original_step_cells_matched=16,extension_owner_over_15000_count=len(witnesses),extension_owner_witnesses=witnesses[:10])

def power_layers(B,ps):
    sets=[set(),set(),set()]
    for p in ps[:bisect.bisect_right(ps,B)]:
        x=p;e=1
        while x<=B:sets[0 if e==1 else 1 if e%2==0 else 2].add(x);x*=p;e+=1
    assert len(set.union(*sets))==sum(map(len,sets));return sets

def qbox(rows,x):
    lag=[sum(x[i]*x[i+d] for i in range(len(x)-d))*(1 if d==0 else 2) for d in range(len(x))]
    return [sum(k*(r[0] if k>=0 else r[1]) for k,r in zip(lag,rows)),sum(k*(r[1] if k>=0 else r[0]) for k,r in zip(lag,rows))]
def w2(path):
    _,obj=read_archive(path);r=obj('w2/receipt.json');ps=primes(2882880);out=[]
    for B in sorted({f['B'] for f in r['frames']}|{2882880}):
        cnt=list(map(len,power_layers(B,ps)));matching=[f for f in r['frames'] if f['B']==B];assert all(f['layer_counts']==cnt for f in matching)
        out.append(dict(B=B,layers=cnt,frames_matched=len(matching)))
    f=r['matched_v25_spacing_hyperbolic_control'];bad=qbox(f['D'],[1,2,2,1]);assert bad[1]<0
    f=next(f for f in r['frames'] if f['B']==720720 and f['depth']==64 and f['space']=='basis_A');x=f['layer_direction']['vector'];d=qbox(f['D'],x);g=qbox(f['G'],x);rr=[qbox(t,x) for t in f['R_layers']]
    u=[10*d[0]-10*sum(v[1] for v in rr)+82*g[0],10*d[1]-10*sum(v[0] for v in rr)+82*g[1]];assert u[1]<0 and g[0]>0
    odd_fixture={'Toeplitz_lags':[5,4,0],'old_even_sector_scalar':5,'old_odd_sector_scalar':5,'full_determinant':5*(25-32),'negative_direction':[1,-2,1],'quadratic_numerator':5*6-4*8}
    return dict(power_banks=out,negative_filtered_D_1221_ticks=bad,failed_t41_over10_scaled_upper_cone_ticks=u,matrix_grid=r['grid_lag'],odd_dimension_fixture=odd_fixture,scope='Independent set banks and integer Rayleigh on archived certified interval entries; not regenerated analytic quadrature')

def chi(D,p):
    if p==2:return 0 if D%2==0 else (1 if D%8 in (1,7) else -1)
    v=pow((-D)%p,(p-1)//2,p);return 0 if v==0 else 1 if v==1 else -1

def deserts(lo,hi):
    sf=set(range(1,hi+1))
    for p in primes(isqrt(hi)):sf.difference_update(range(p*p,hi+1,p*p))
    pool={d for d in sf if lo<=d<=hi and d%4==3}|{4*m for m in sf if lo<=4*m<=hi and m%4 in (1,2)}
    initial=len(pool);pending=pool;steps=[];ended=[];prime_only=set(primes(hi))&pool
    for p in primes(hi):
        if not pending:break
        nxt={d for d in pending if chi(d,p)==-1};drop=pending-nxt
        if drop:ended.append((p,drop))
        steps.append(dict(p=p,inert_survivors=len(nxt),first_noninert_split=sum(chi(d,p)==1 for d in drop),first_noninert_ramified=sum(chi(d,p)==0 for d in drop)));pending=nxt
    assert not pending
    allc=[];pc=[]
    for p,ds in reversed(ended):
        for D in sorted(ds):
            if len(allc)<10:allc.append((D,p,chi(D,p)))
            if D in prime_only and len(pc)<4:pc.append((D,p,chi(D,p)))
        if len(allc)>=10 and len(pc)>=4:break
    return dict(domain=[lo,hi],fundamental_count=initial,prime_conductors=len(prime_only),stages=steps,top10_all_first_noninert=allc,top4_prime_only=pc)

def class_number(D):
    count=0
    for a in range(1,isqrt(D//3)+1):
        for b in range(-a,a+1):
            if (b+D)%2:continue
            c,r=divmod(b*b+D,4*a)
            if r or c<a or ((abs(b)==a or a==c) and b<0):continue
            if euclid(euclid(a,b),c)==1:count+=1
    return count

def coeff_sets(D,top):
    ords={1:1};px={1:1}
    for p in primes(top):
        ch=chi(D,p);power=p;e=1
        while power<=top:
            o=e+1 if ch==1 else int(ch==0 or e%2==0);c=2 if ch==1 else int(ch==0 and e==1)
            for n in range(1,top//power+1):
                if n%p==0:continue
                if o and n in ords:ords[n*power]=ords[n]*o
                if c and n in px:px[n*power]=px[n]*c
            power*=p;e+=1
    return ords,px

def w3(path):
    _,obj=read_archive(path);r=obj('w3_primeex/receipt.json');d=deserts(100000,1000000);records=[];ps=primes(1000000)
    for D in sorted({x['D'] for x in r['towers']}|{x[0] for x in d['top10_all_first_noninert']}):
        P=next(p for p in ps if chi(D,p)!=-1);o,x=coeff_sets(D,40000);assert not set(x)&set(range(2,P));h=class_number(D);old=next((t for t in r['towers'] if t['D']==D),None)
        if old:
            assert P==old['P_split'] and h==old['class_number'];A=math.lcm(12,P);counts=[[0,0,0],[0,0,0]]
            for n in range(1,20001):
                row=counts[int(n>=A)];row[0]+=1;row[1]+=x.get(n,0);row[2]+=o.get(n,0)
            assert counts==old['physical_addresses']['head_tail_counts_and_weights']
        records.append(dict(D=D,first_noninert=P,chi_at_first=chi(D,P),class_number=h,PX_support_to_40000=len(x),ordinary_support_to_40000=len(o),legacy_20000_counts_match=bool(old),PX_at_first=x[P],first_12_PX_nonunit=sorted(set(x)-{1})[:12]))
    return dict(desert_census=d,coefficient_records=records,scope='Exact arithmetic support and class numbers; no new continuum positivity claims')

def main():
    ap=argparse.ArgumentParser();ap.add_argument('archive',type=pathlib.Path);ap.add_argument('--out',type=pathlib.Path,default=pathlib.Path('results'));ap.add_argument('--section',choices=['w1','w2','w3','gold','all'],default='all');ap.add_argument('--extension-N',nargs='+',type=int,default=[1000001,2000000,10000000,20000000]);ap.add_argument('--extension-E',type=int,default=446185740);a=ap.parse_args();a.out.mkdir(parents=True,exist_ok=True)
    for key,fn in [('w1',lambda:w1(a.archive,a.extension_N)),('w2',lambda:w2(a.archive)),('w3',lambda:w3(a.archive)),('gold',lambda:gold(a.archive,a.extension_E))]:
        if a.section not in (key,'all'):continue
        data=fn();(a.out/(key+'.json')).write_text(json.dumps(data,indent=2,sort_keys=True)+'\n');print(key,'complete',flush=True)
if __name__=='__main__':main()
