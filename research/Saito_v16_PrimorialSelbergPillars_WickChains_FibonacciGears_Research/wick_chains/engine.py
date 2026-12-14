"""Reprice the core and both exterior skirts on exact open-square chains."""
from pathlib import Path
from fractions import Fraction as F
from math import isqrt,prod
from functools import cache
from itertools import accumulate
from collections import defaultdict
import json,os,sys,csv,io
from concurrent.futures import ProcessPoolExecutor
from core import Domain,Data,Window,Center,primes,raw_choice,greedy,scan,closure,treebits,untree,linear_tree

HERE=Path(__file__).resolve().parent
def norm(x):return str(F(x))

@cache
def sos(Q,limit):
    # The full allowed square scale is used at Q=16384. At larger Q this is an inner certificate.
    z=min(isqrt(Q),128,limit)
    ps=primes(z);facts={1:()}
    for p in ps:
        facts.update({d*p:fs+(p,) for d,fs in list(facts.items()) if d*p<=z})
    den=1;phi={d:prod(p-1 for p in fs) for d,fs in facts.items()}
    def lcd(a,b):return a*F(b,a).numerator
    for v in phi.values():den=lcd(den,v)
    G=sum(den//v for v in phi.values())
    root={d:(-1)**len(fs)*d*sum(den//v for j,v in phi.items() if j%d==0) for d,fs in facts.items()}
    assert root[1]==G
    co=defaultdict(int);allfs={};keys=sorted(root)
    for i,d in enumerate(keys):
        for e in keys[:i+1]:
            fs=tuple(sorted(set(facts[d])|set(facts[e])))
            v=prod(fs);assert v<=Q
            co[v]+=root[d]*root[e]*(1 if d==e else 2);allfs[v]=fs
    return root,G,{d:c for d,c in co.items() if c},allfs

def ds(fs):
    a=[1]
    for p in fs:a.extend([v*p for v in a])
    return a

def upper_options(w,dom,Q,ps,parts):
    node=Data(dom,{t:parts[t][1] for t in dom.sub})
    cand=[]
    def finish(name,rows,look):
        cand.append((name,rows,look))
    for name,co in [('wing_tree_raw_select',raw_choice(node)),('wing_tree_wick_select',greedy(node)),('wing_tree_wick_reverse',greedy(node,True))]:
        assert closure(dom,co)
        net,_=scan(node,co)
        finish(name,[F(net[min(i,len(net)-1)],dom.P) for i in range(len(ps))],('tree',co,dom))
    root,g,co,fs=sos(Q,ps[-1]);scale=dom.P*g*g
    V={};groups=defaultdict(list)
    for v in co:
        div=ds(fs[v])
        groups[max(fs[v],default=1)].append((v,div))
        for t in div:
            if t not in V:
                sub=ds([p for p in fs[v] if t%p==0])
                # After proper divisors are processed ds gives an ordered cube traversal.
                V[t]=t*parts[t][1]-sum(V[u] for u in sub if u!=t)
    acc={};total=err=0;rows=[]
    for p in (1,)+ps:
        for v,div in groups[p]:
            inc=co[v]*(dom.P//v)
            total+=inc*parts[1][1]
            for t in div:
                old=acc.get(t,0);new=inc+old;acc[t]=new
                if t>1:err+=(abs(new)-abs(old))*abs(V[t])
        if p!=1:rows.append(F(total+err,scale))
    finish('wing_quadratic_sos',rows,('sos',root,g))
    wheel=1;f=();fees=[];inc=parts[1][1]
    for p in ps:
        if p*wheel<=Q and (not f or f==ps[:len(f)]):
            f+=(p,);wheel*=p
            inc=sum((-1)**sum(u%q==0 for q in f)*parts[u][1] for u in ds(f))
        fees.append(F(inc))
    finish('wing_primorial_exact',fees,('wheel',f))
    return cand

def wing_prices(witness,head,up,parts,Q,limit):
    typ=witness[0];factor={};co={};den=1
    if typ=='tree':
        tree,dom=witness[1:];chosen={1}|{v for q in dom.ps if q<=head for v in dom.groups[q] if v in tree}
        co={d:dom.sign[d] for d in chosen};factor={v:dom.div[v] for v in co}
    elif typ=='wheel':
        ps=[q for q in witness[1] if q<=head]
        for d in ds(ps):
            fs=[q for q in ps if d%q==0]
            co[d]=(-1)**len(fs);factor[d]=ds(fs)
    elif typ=='sos':
        _,g,allco,fs=sos(Q,limit);den=g*g
        co={v:c for v,c in allco.items() if max(fs[v],default=1)<=head}
        factor={v:ds(fs[v]) for v in co}
    if not co:return dict.fromkeys(('main','actual','raw_abs','wick_abs'),'0')
    P=up.P;W=parts[1][1];C={};raw=actual=main=0
    for v,c in co.items():
        inc=c*(P//v)
        assert P%v==0 and v<=Q
        main+=inc*W;raw+=abs(inc)*abs(v*parts[v][1]-W);actual+=c*parts[v][1]
        for t in factor[v]:C[t]=C.get(t,0)+inc
    V={}
    for t in sorted(C):
        # Every squarefree proper divisor occurs in C, including zero coefficients.
        f=[p for p in up.ps if t%p==0]
        V[t]=t*parts[t][1]-sum(V[u] for u in ds(f) if u!=t)
    err=sum(abs(c*V[t]) for t,c in C.items() if t>1)
    assert sum(c*V[t] for t,c in C.items())==P*actual
    return dict(main=str(F(main,P*den)),actual=str(F(actual,den)),raw_abs=str(F(raw,P*den)),wick_abs=str(F(err,P*den)))

def task(griditem):
    n,M,Q,kind=griditem
    limit=min(n+M-1,Q)
    dom=Domain(Q,limit)
    cap=min(isqrt(Q),128,limit)
    up=Domain(Q,cap,True)
    bps=dom.ps
    wheel=1;wf=()
    for p in bps:
        if wheel*p>Q:break
        wf+=(p,);wheel*=p
    root,g,cs,fs=sos(Q,limit)
    need=dom.sub|up.sub|set(ds(wf))|{t for d in cs for t in ds(fs[d])}
    rows=[]
    shapes=[('quintic',r) for r in sorted({max(1,n//k) for k in (8,4,2)})]
    shapes+= [('richardson',r) for _,r in shapes]
    if M==1 and n==8192:shapes += [('W0',0),('W1',0)]
    for name,R in shapes:
        w=Window(n,M,R,name);parts={d:w.parts(d) for d in need}
        data=Data(dom,{d:parts[d][0] for d in dom.sub});neg={d:parts[d][2] for d in dom.sign}
        if R:
            ups=upper_options(w,up,Q,bps,parts)
        else:ups=[('none',[F(0)]*len(bps),('none',))]
        counts={};best=None;best_by={}
        trials=[('raw_dp',raw_choice(data)),('wick_select',greedy(data))]
        if M==1 and n==8192:
            trials.append(('wick_reverse',greedy(data,True)))
        for cname,co in trials:
            assert closure(dom,co)
            vals,sub=scan(data,co,neg)
            for uname,uvals,uc in ups:
                j=next((j for j in range(len(bps)-1,-1,-1)
                       if vals[j]*uvals[j].denominator+dom.P*(sub[j]*uvals[j].denominator-uvals[j].numerator)>0),-1)
                idx=max(0,j)
                z=1 if j<0 else bps[j+1]-1 if j+1<len(bps) else limit
                net=(F(vals[idx],dom.P)+sub[idx]-uvals[idx])/w.peak
                best_by[uname]=max(z,best_by.get(uname,0))
                key=(z,net)
                if not best or key>best[0]:
                    best=(key,cname,co,uname,uc,idx,vals[idx],sub[idx],uvals[idx])
        (z,count),cname,co,uname,uc,idx,base,sub,fee=best
        p=bps[idx]
        def athead(co,dom):return {1}|{d for q in dom.ps if q<=p for d in dom.groups[q] if d in co}
        low=athead(co,dom);u_co=None
        if uc[0]=='tree':u_co=treebits(athead(uc[1],uc[2]))
        elif uc[0]=='wheel':u_co=list(x for x in uc[1] if x<=p)
        elif uc[0]=='sos':u_co={'den':str(uc[2]),'weights':[[d,str(x)] for d,x in sorted(uc[1].items()) if all(q<=p for q in fs.get(d,()))]}
        else:u_co=[]
        signed=sum(dom.sign[d]*parts[d][0] for d in low)
        assert F(base,dom.P)<=signed and (count>0)==(z>1)
        # Expose a matched head so amortized nets compare at fixed difficulty.
        match=min((i for i,q in enumerate(bps) if q>=53),default=0)
        v0,s0=scan(data,co,neg);ug=next(v for un,v,_ in ups if un==uname)
        matchnet=(F(v0[match],dom.P)+s0[match]-ug[match])/w.peak/M
        row={'N':n,'M':M,'Q':Q,'cap':limit,'kind':kind,'window':name,'R':R,'card':w.card,
             'cutoff':z,'witness_head':p,'core_choice':cname,'debit_choice':uname,'cutoffs_by_wing':best_by,
             'lower_support':treebits(low),'upper_witness':u_co,'max_lower_D':max(low),'signed_extended':str(F(signed,w.peak)),
             'extended_lower':str(F(base,dom.P*w.peak)),'negative_credit':str(F(sub,w.peak)),'positive_debit':str(fee/w.peak),
             'net':str(count),'net_per_shell':str(count/M),'matched_head':bps[match],'matched_net_per_shell':str(matchnet),
             'peak':w.peak}
        wing_data={}
        for uname,prices,ucase in ups:
            if name in ('W0','W1') or uname=='wing_tree_wick_reverse':continue
            benchmarks=wing_prices(ucase,p,up,parts,Q,limit)
            for k,v in benchmarks.items():benchmarks[k]=str(F(v)/w.peak)
            charged=F(benchmarks['actual']) if ucase[0]=='wheel' else F(benchmarks['main'])+F(benchmarks['wick_abs'])
            assert charged==prices[idx]/w.peak
            wing_data[uname]=benchmarks
        row['wing_error_by_method_at_witness']=wing_data
        # Full tree supports permit a separate checker to follow every head change.
        row['_trials']={'lower':{tag:treebits(t) for tag,t in trials},
                        'upper':{tag:treebits(u[1]) for tag,_,u in ups if u[0]=='tree'}}
        rows.append(row)
    return rows

def grid():
    out=[]
    for n in (256,1024,4096,8192):
        for M in (1,2,4,8):
            for Q in sorted({2*n,2*M*n+M*(M-1)}):out.append((n,M,Q,'dyadic'))
    fib=[0,1]
    while len(fib)<21:fib.append(sum(fib[-2:]))
    for i in range(10,17):
        for k in ([1,4] if i<=12 else [1]):
            n=fib[i];M=fib[i+k]-n
            assert (n+M)**2-n*n==(fib[i-1]*fib[i+2] if k==1 else 3*fib[i+2]*(fib[i+1]+fib[i+3]))
            for Q in sorted({2*n,2*n*M+M*(M-1)}):out.append((n,M,Q,f'F{i}+{k}'))
    return out

def main():
    results=[]
    with ProcessPoolExecutor(max_workers=int(os.getenv('SAITO_CHAIN_WORKERS','3'))) as pool:
        for rows in pool.map(task,grid()):results.extend(rows)
    trials=[row.pop('_trials') for row in results]
    (HERE/'trials.json').write_text(json.dumps({'evidence_class':'CERTIFIED_FINITE','rows':trials},sort_keys=True,separators=(',',':'))+'\n')
    (HERE/'chains.json').write_text(json.dumps({'evidence_class':'CERTIFIED_FINITE','rows':results},sort_keys=True,separators=(',',':'))+'\n')
    out=io.StringIO(newline='');w=csv.writer(out,lineterminator='\n')
    keys='N M Q kind window R cutoff witness_head core_choice debit_choice net_per_shell matched_head matched_net_per_shell'.split()
    w.writerow(keys)
    for row in results:w.writerow(row[k] for k in keys)
    (HERE/'chains.csv').write_text(out.getvalue())

if __name__=='__main__':main()
