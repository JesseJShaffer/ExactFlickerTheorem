"""Exact physical scan vs a direct prime-owner sum and an independent triple recurrence."""
from hashlib import sha256
from math import prod
import os
from pathlib import Path
from subprocess import check_output
from tempfile import TemporaryDirectory

ROOT=Path(__file__).resolve().parent
PF="N windows positive peak origin square signed_rises active_max positive_thirds positive_cubes signed_distinct eft_off_cubes net".split()
TF="N windows positive matched peak origin square terminal signed_rises eft_on_energy eft_off_energy terminal_energy single_energy net".split()


def power20(n):
    return prod(n for _ in range(20))


def thresholds():
    entries=[]
    for k in range(701):
        a,b,t=0,1<<35,1<<k
        while b>a+1:
            m=(a+b)//2
            if power20(m)<t:
                a=m
            else:
                b=m
        assert power20(a)<t<=power20(b)
        entries.append(b)
    return (' '.join(map(str,entries))+'\n').encode()


def independent(N,frozen,crest):
    X=N*N
    H=N+N
    Y=X+H
    ps=[p for p in frozen(Y//6) if p>N]
    price={p:power20(p).bit_length()-1 for p in ps}
    jumps=[0]+[crest(j)-crest(j-1) for j in range(1,N+1)]
    p_row={k:0 for k in PF}
    t_row={k:0 for k in TF}
    example=None
    for row in (p_row,t_row):
        row.update(N=N,windows=X+1,signed_rises=sum(jumps[u]>0 for p in ps for u in range(6,Y//p+1)))
    for z in range(X+1):
        edge=[0]*(N+1)
        total=off=off_cost=0
        first=second=third=0
        count=0
        for p in ps:
            a=max(5,z//p)
            b=max(5,(z+H)//p)
            assert a<=b<=N
            swing=crest(b)-crest(a)
            v=price[p]*swing
            if v:
                count+=1
                third+=second*v
                second+=first*v
                first+=v
            for u in range(a+1,b+1):
                x=p*u
                s=jumps[u]
                assert s==crest(x)-crest(x-1) and z<x<=z+H
                edge[u]+=s
                off+=s>0
                off_cost+=price[p]*(s>0)
                if example is None and z==X and s:
                    example=dict(N=N,wave=x//30,slot=x%30,address=x,divisor=p,cofactor=u,
                                 tag=s,price=price[p],p_power20=power20(p),left=a,right=b)
        best=0
        for u in range(6,N+1):
            total+=edge[u]
            best=max(total,best)
        b=total+best
        if b>t_row["peak"]:
            t_row.update(peak=b,origin=z)
        if first>p_row["peak"]:
            p_row.update(peak=first,origin=z)
        t_row["positive"]+=b>0
        t_row["matched"]+=b==total
        t_row["eft_on_energy"]+=prod([max(0,b)]*4)
        t_row["eft_off_energy"]+=prod([2*off]*4)
        t_row["single_energy"]+=prod([max(0,total)]*4)
        t_row["terminal_energy"]=16*t_row["single_energy"]
        t_row["net"]+=total
        p_row["positive"]+=first>0
        p_row["active_max"]=max(p_row["active_max"],count)
        p_row["positive_thirds"]+=first>0 and third>0
        p_row["positive_cubes"]+=prod([max(0,first)]*3)
        p_row["signed_distinct"]+=6*third*(first>0)
        p_row["eft_off_cubes"]+=off_cost*off_cost*off_cost
        p_row["net"]+=first
        assert t_row["net"]<=0 and p_row["net"]<=0
    t_row.update(square=b,terminal=total)
    p_row.update(square=first)
    return t_row,p_row,example


def run(frozen,crest):
    targets=[30,60,103,210,1000,2310,4096,8192,16384,30030]
    source={p:sha256((ROOT/p).read_bytes()).hexdigest() for p in ("native_bank.hpp","translate.cpp","price.cpp")}
    work=ROOT/".work"
    work.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=work) as tmp:
        env=dict(os.environ,TMPDIR=str(tmp))
        def scan(code,domain,labels):
            exe=Path(tmp)/code
            check_output(["g++","-std=c++17","-O3","-Wall","-Wextra","-Werror",ROOT/(code+".cpp"),"-o",exe],env=env)
            raw=check_output([exe,*map(str,domain)],env=env,input=thresholds() if code=="price" else b"")
            rows=[dict(zip(labels,map(int,row.split()),strict=True)) for row in raw.splitlines()]
            assert [r["N"] for r in rows]==domain
            return {r["N"]:r for r in rows},sha256(raw).hexdigest()
        t,td=scan("translate",targets,TF)
        p,pd=scan("price",sorted(set(targets).union(range(30,541))),PF)
    assert all(h==sha256((ROOT/f).read_bytes()).hexdigest() for f,h in source.items())
    examples=[]
    for n in (30,60,103):
        a,b,e=independent(n,frozen,crest)
        assert a==t[n] and b==p[n],(a,t[n],b,p[n])
        examples.append(e)
    assert all(t[n]["signed_rises"]==p[n]["signed_rises"] for n in targets)
    assert all(r["windows"]==r["N"]*r["N"]+1 for r in p.values())
    return dict(sources=source,translate_sha256=td,price_sha256=pd,
                variable_cut=[t[n] for n in targets],fixed_price=[p[n] for n in targets],
                independent=examples,price_windows=sum(r["windows"] for r in p.values()),
                small=dict(start=30,end=540,locally_positive=sum(p[n]["positive_thirds"]>0 for n in range(30,541)),
                           aggregate_positive=sum(p[n]["signed_distinct"]>0 for n in range(30,541))))
