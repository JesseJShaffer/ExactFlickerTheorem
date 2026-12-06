"""Compute v19 Wick cutoffs from supported divisor counts without a physical census."""
from common import *
import concurrent.futures as cf
import sys
from math import isqrt

def prime_bank(n):
    live=bytearray(b'\1')*(n+1);live[:2]=b'\0\0'
    for d in range(2,isqrt(n)+1):
        if live[d]:live[d*d::d]=bytes((n-d*d)//d+1)
    return [i for i,ok in enumerate(live) if ok]

@cache
def prices(n,d):
    assert 0<d<=2*n
    lo=n*n;q=2*n;i=lo//d;j=(lo+q)//d;t=(lo+n)//d
    def first(k): return k*(k+1)//2
    def second(k): return k*(k+1)*(2*k+1)//6
    def shift(k): return d*(first(k)-first(i))-lo*(k-i)
    total=shift(j);sq=d*d*(second(j)-second(i))-2*lo*d*(first(j)-first(i))+(j-i)*lo*lo
    return (j-i,n*(2*shift(t)+q*(j-t)-total),q*total-sq)

def shell(case):
    n,w,k=case
    out=subprocess.check_output([binary('reordered_wick'),str(n),str(w),str(k),'0'],text=True)
    indep=subprocess.check_output([binary('independent'),'prefix',str(n),str(w),str(k)],text=True)
    table={}
    for line in out.splitlines():
        fields=line.split()
        if fields[0]=='states':continue
        p,s,a=map(int,fields[:3]);table.setdefault(p,[]).append(a)
    assert [[p,*v]for p,v in table.items()]==[list(map(int,line.split()))for line in indep.splitlines()]
    last=[None]*3;rows=[]
    for p,v in table.items():
        for j,a in enumerate(v):
            if a<=0 and last[j] is None:
                z=p-1;prev=rows[-1][j+1];assert prev>0
                last[j]=dict(shape=NAMES[j],last_positive=prev,first_nonpositive=a,z=z,
                             z_cube_minus_U=z**3-(n*n+2*n),z_cube_minus_Q_square=z**3-(2*n)**2,s_ticks176=ratio_log(2*n,z))
        rows.append([p,*v])
    assert all(last)
    return dict(N=n,W=w,K=k,shapes=last,all_prefix_scores=rows,independently_checked_scores=3*len(rows),target_label_queries=0)

def F5():
    settings={(n,w,9) for n in (1024,4096,8192,16384,32768,65536,131072,262144) for w in (1,6,30)}
    settings|={(n,w,k) for n in (4096,8192,16384) for w in (6,30) for k in (10,11)}
    with cf.ThreadPoolExecutor(2) as ex:rows=list(ex.map(shell,sorted(settings)))
    totals={}
    for w in (6,30):totals[w]={k:sum(s['z']for r in rows if r['W']==w and r['N']in (4096,8192,16384) and r['K']==k for s in r['shapes'])for k in (9,10,11)}
    dump(ROOT/'forecasts/F5.json',dict(id='F5',evidence_class='PROSPECTIVE_SEALED',target_label_queries=0,rows=rows,ablation_totals=totals,ablation_winners={w:max(t,key=lambda k:(t[k],-k))for w,t in totals.items()},shape_names=NAMES,
       wheel_method='All supported fixed-sign inclusion-exclusion masks, pointwise wheel majorants/minorants checked on all divisibility types; K seed reorder, ascending thereafter.',
       threshold={'least_z':6502,'prev_margin':6501**3-524288**2,'next_margin':6502**3-524288**2}))

def ascending(args):
    n,w=args
    hint_file=HERE/'search_hints.json'
    if hint_file.exists():
        hints=json.loads(hint_file.read_bytes())[f'{n}/{w}']
        tape=''.join(f'{a} {b}\n' for a,b in hints)
        raw=subprocess.check_output([binary('chain'),str(n),str(w),'1','950','3'],input=tape,text=True)
    else:
        raw=subprocess.check_output([binary('chain'),str(n),str(w),'1','950','2'],text=True)
    blocks=[];found=[None]*3;previous=0
    for l in raw.splitlines():
        mode,*data=l.split();v=list(map(int,data))
        if mode=='F':
            first=v;assert first==found
            continue
        lo,hi,tip,*val=v
        assert previous+1==lo;previous=hi
        for j in range(3):
            partial,change=val[2*j:2*j+2];assert change>=0
            if found[j] is not None:continue
            if partial+change>0:
                assert lo==hi and change==0 and partial>0
                found[j]=lo
        blocks.append(v)
    assert all(first),(n,w)
    boundaries=[]
    for m in sorted(set(i for M in first for i in (max(1,M-1),M))):
        one=subprocess.check_output([binary('chain'),str(n),str(w),str(m),str(m),'1'],text=True)
        two=subprocess.check_output([binary('independent'),'chain',str(n),str(w),str(m),str(m)],text=True)
        M,last,*v=map(int,one.split());assert [M,*v]==list(map(int,two.split()))
        assert all((v[j]>0 if M==a else v[j]<=0) for j,a in enumerate(first) if M in (a-1,a))
        boundaries.append([M,*v])
    return dict(N=n,W=w,first=first,first_M_over_N=[str(Fraction(m,n))for m in first],
                independent_boundary_scores=boundaries,disjoint_M_block_cover=blocks,
                block_columns='left M,right M,priced prefix, three pairs (upper on origin-horizon tree, allowed added rough mass)',
                target_label_queries=0)
def pure():
    with cf.ThreadPoolExecutor(3) as pool:
        return list(pool.map(ascending,[(n,w)for n in (131072,65536,32768,16384,8192,4096,2048,1024,512,256,128,64) for w in (1,6,30)]))

def read_chen(text):
    rows=[]
    for ln in text.splitlines():
        m,z,stop,tips,*vals=map(int,ln.split())
        assert len(vals)==39
        result=[]
        for j in range(3):
            lo,up,pure,peak,lbest,ubest,first,hits,*cap_counts=vals[13*j:13*j+13]
            assert sum(cap_counts)==tips-1
            assert (hits>0)==(lo>up)
            result.append(dict(L_at_cube_tip=lo,U_at_cube_tip=up,prime_lower=lo-up,
                    pure_terminal=pure,max_positive_ratio_with_nonzero_cap=(str(Fraction(lbest,ubest)) if peak else None),
                    maximizing_z=peak if peak else None,first_positive_z=first if first else None,
                    number_of_positive_tips=hits,cap_selection_counts=cap_counts))
        rows.append(dict(M=m,z_at_first_admissible_prefix=z,terminal_cutoff=stop,admissible_tip_count=tips,shapes=result))
    return rows

def chen_for(pr):
    n,w=pr['N'],pr['W'];hi=max(pr['first'])
    text=subprocess.check_output([binary('chen'),str(n),str(w),'1',str(hi)],text=True)
    rows=read_chen(text)
    assert len(rows)==hi and [r['M']for r in rows]==list(range(1,hi+1))
    first=[next((r['M']for r in rows if r['shapes'][j]['prime_lower']>0),None)for j in range(3)]
    pure=[next((r['M']for r in rows if r['shapes'][j]['pure_terminal']>0),None)for j in range(3)]
    return dict(N=n,W=w,native_pure=pr['first'],K9_pure_first=pure,Chen_first=first,all_M=rows,target_label_queries=0)

def check_quotient_cap(n,m,tips):
    from itertools import combinations
    from math import prod
    small=(2,3,5,7,11,13,17,19);H=(n+m)**2-n*n-1
    for i,(z,*data) in enumerate(tips):
        if i==0:continue
        p=tips[i-1][0]+1
        @cache
        def mass(e):
            assert p*e<=H
            d=p*e;lo=max(n*n,p*p-1);v=[0,0,0]
            for a in range(lo//d+1,(n*n+H)//d+1):
                x=a*d
                if isqrt(x)**2==x:continue
                u=x-n*n
                for j,b in enumerate((1,n*min(u,H-u),u*(H-u))):v[j]+=b
            return v
        best=[data[j*4+1]for j in range(3)]
        def offer(t,den):
            for k,v in enumerate(t):
                assert v>=0
                g=n if k==1 else 1
                best[k]=min(best[k],g*(v//(den*g)))
        for l in range(6):
            wheel=small[:l];W=prod(wheel)
            if W*p>H:break
            def row(e):
                r=[0]*3
                for count in range(l+1):
                    for bits in combinations(wheel,count):
                        t=mass(e*prod(bits))
                        for k,x in enumerate(t):r[k]+=(-1)**count*x
                return r
            total=row(1);offer(total,1);arms=[]
            for q in small[l:]:
                if q>=p or W*p*q>H:break
                atom=row(q);offer([t-a for t,a in zip(total,atom)],1)
                if arms and W*p*q*arms[-1]>H:break
                arms.append(q);a=[sum(vals)for vals in zip(*(row(x) for x in arms))]
                a2=[0]*3
                for x,y in combinations(arms,2):
                    for j,xv in enumerate(row(x*y)):a2[j]+=xv
                offer([3*t-2*v+b for t,v,b in zip(total,a,a2)],3)
                for c,d in [(1,1),(1,2),(2,3),(1,3)]:
                    grad=[d*d*t-2*c*d*v+c*c*(v+2*b) for t,v,b in zip(total,a,a2)]
                    offer(grad,d*d)
        assert best==[data[j*4+2] for j in range(3)]
    return len(tips)-1

def finish(pures,rows):
    selected_row=next(r for r in rows if r['N']==1024 and r['W']==1)
    m=selected_row['Chen_first'][2];assert m<selected_row['native_pure'][2]
    control=[]
    for mm in (m-1,m,m+1):
        raw=subprocess.check_output([binary('chen'),'1024','1',str(mm),str(mm),'details'],text=True)
        tips=[list(map(int,l[4:].split())) for l in raw.splitlines() if l.startswith('tip ')]
        ref=subprocess.check_output([binary('independent'),'chaintips','1024','1','9',str(mm)],text=True)
        byprime=[list(map(int,l.split())) for l in ref.splitlines()]
        bycut={byprime[i+1][0]-1 if i+1<len(byprime)else 1024+mm-1:v[1:] for i,v in enumerate(byprime)}
        for z,*data in tips:
            assert [data[j*4] for j in range(3)]==bycut[z]
        n_caps=check_quotient_cap(1024,mm,tips)
        control.append(dict(N=1024,W=1,M=mm,shape='quadratic',repriced_quotient_slices=n_caps,tip_rows=tips))
    current=selected_row['all_M'][m-1]['shapes'][2]
    for alpha in (Fraction(1,4),Fraction(1,2),Fraction(3,4),Fraction(1)):
        lo,up=current['L_at_cube_tip'],current['U_at_cube_tip']
        assert lo-alpha*up-(1-alpha)*up==lo-up
    dump(ROOT/'forecasts/F6.json',dict(id='F6',evidence_class='PROSPECTIVE_SEALED',target_label_queries=0,shape_names=NAMES,
          ascend_head='all primes through floor(sqrt((N+M)^2-1)); chain open, every internal square excised; Q=(N+M)^2-N^2 in native pure comparator',
          ascending_grid=sorted(pures,key=lambda a:(a['N'],a['W'])),chen_grid=sorted(rows,key=lambda a:(a['N'],a['W'])),
          quotient_horizon='Strict H=(N+M)^2-1-N^2 on both K9 tree and quotient caps. For p>z clip quotient floor at p including excision of p^2. All p*e<=H.',
          cap_legend=['rank-safe K9 first-prime debit','exact quotient wheel','quotient wheel plus prime exclusion','degree-two triangular Geode','rational Selberg Gram square'],
          richert_identity='Every semiprime above z has one smaller prime owner. For alpha in {1/4,1/2,3/4,1}, (L-alpha*U)-(1-alpha)*U=L-U. Numerators are computed on the same support. This owner-linear weighted test has exactly the same surplus.',
          independent_first_compression=control))

def main():
    F5()
    # Interleave the two long chain jobs with one another. All four workers
    # use only the mounted divisor sources and the predeclared index tiling.
    heavy=[(131072,30),(32768,1),(131072,6),(32768,6),(131072,1),(65536,30)]
    grid=heavy+[(n,w)for n in (65536,32768,16384,8192,4096,2048,1024,512,256,128,64)
                     for w in (1,6,30) if (n,w) not in heavy]
    def worker(args):
        n,w=args
        a=ascending(args)
        c=chen_for(a) if 1024<=n<=32768 and w in (1,6) else None
        return a,c
    with cf.ThreadPoolExecutor(4) as ex:results=list(ex.map(worker,grid))
    finish([a for a,c in results],[c for a,c in results if c is not None])
if __name__=='__main__':main()
