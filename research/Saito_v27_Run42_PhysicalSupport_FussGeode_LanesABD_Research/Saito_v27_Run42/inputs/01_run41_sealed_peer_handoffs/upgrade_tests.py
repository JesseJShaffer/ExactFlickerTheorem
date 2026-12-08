"""Run with python3 -B. New tests fixed by FORECAST_PLAN.json."""
import ast
import hashlib
import json
import runpy
import sys
from collections import Counter
from itertools import combinations,product
from pathlib import Path
from upgrade_engine import *

HERE=Path(__file__).resolve().parent
assert sys.dont_write_bytecode

def load(p):return json.loads(HERE.joinpath(p).read_text())
def save(name,data):HERE.joinpath('results',name).write_text(json.dumps(data,sort_keys=True,indent=2)+'\n')
def pronic(N):
    c=N*(N+1);h=2*iroot(N,2)
    return max(N*N+1,c-h),min((N+1)*(N+1),c+h+1)

def checks():
    plan=load('FORECAST_PLAN.json');digest=hashlib.sha256(HERE.joinpath('FORECAST_PLAN.json').read_bytes()).hexdigest()
    assert HERE.joinpath('FORECAST_COMMITMENTS.txt').read_text().split()[0]==digest
    design=plan['design']; bank=SourceBank();hist=load('results/v25_wave.json')
    bank.extend(max(design['selected_N']))
    print('dynamic prime bank',len(bank.sources),bank.covered,flush=True)
    rows=[];match_fields=0
    for old in hist:
        rec,S,own,tail=masked_wave(old['a'],old['a']+old['L'],bank,tuple(h['head'] for h in old['head_rows']),design['withheld_last_source_counts'])
        for a,b in (('R','R'),('prime','actual_masked'),('distinct_masked','distinct_masked_debit'),('raw_masked','raw_masked_debit')):
            assert rec[a]==old[b];match_fields+=1
        for new,prior in zip(rec['heads'],old['head_rows']):
            for a,b in (('head','head'),('raw','raw'),('union','union'),('off','off_carrier'),('raw_floor','raw_floor'),('union_floor','union_floor')):
                assert new[a]==prior[b];match_fields+=1
        rec['shell_N']=old['N'];rec['window']=old['window'];rows.append(rec)
    save('strict_wave_replay.json',dict(rows=rows,fields_equal=match_fields))
    print('historical wave fields',match_fields,flush=True)
    sweeps=[];stats=Counter();min_floor=None;min_exact=None;worst=None
    for N in range(design['contiguous_pronic_N'][0],design['contiguous_pronic_N'][1]+1):
        a,b=pronic(N);h=iroot(ipow(N,3),8)
        rec,S,own,tail=masked_wave(a,b,bank,(h,), (16,))
        raw=rec['heads'][0]['raw_floor'];un=rec['heads'][0]['union_floor'];p=rec['prime']
        stats['shells']+=1;stats['raw_nonpositive']+=int(raw<=0);stats['union_nonpositive']+=int(un<=0);stats['masked_nonpositive']+=int(p<=0)
        stats['removed_duplicate_sources']+=rec['heads'][0]['raw']-rec['heads'][0]['union'];stats['removed_off_carrier']+=rec['heads'][0]['off']
        if min_floor is None or raw<min_floor:min_floor=raw;worst=N
        if min_exact is None or p<min_exact:min_exact=p
        sweeps.append([N,raw,un,p])
    save('contiguous_pronic.json',dict(stats=dict(stats),min_raw=min_floor,min_raw_N=worst,min_exact=min_exact,rows=sweeps))
    print('contiguous pronic',dict(stats),min_floor,min_exact,flush=True)
    local=runpy.run_path(str(HERE.joinpath('kernel_reference','probe_r41_w1_native_wave_burau_ftdm.py')))
    large=[];local_equal=0;factor_count=0;factor_ledger=[]
    for N in design['selected_N']:
        a,b=pronic(N);h=iroot(ipow(N,3),8);rec,S,own,tail=masked_wave(a,b,bank,(h,iroot(N,4),997),design['withheld_last_source_counts']);rec['shell_N']=N
        if N in design['run41_local_control_N']:
            other=local['evaluate_pronic_segment_source_screens'](N,bank.through(max(N,997)))
            for k,l in (('a','a'),('b','b'),('L','L'),('R','R'),('prime','pi_S'),('distinct_masked','disjoint_tail_strikes')):
                assert rec[k]==other[l];local_equal+=1
            for k,hx in (('C_38','h_38'),('C_14','h_14'),('C_997','h_997')):
                r=next(z for z in rec['heads'] if z['head']==other[hx]);assert r['raw']==other[k];local_equal+=1
        if N in design['full_factor_audit_N']:
            A,qs,np=growing_anchor(bank,max(4,N));frows=list(factor_rows(a,b,bank,A,a))
            for x in frows:
                n=x['x'];isprime=x['Omega']==1;assert (n in S)==isprime
                assert isprime or own[n]==x['LPF']
                assert n%(np*A)==n%A+A*((n//A)%np)
                assert n%(np*x['LPF'])==n%x['LPF']+x['LPF']*((n//x['LPF'])%np)
                factor_count+=1
            factor_ledger.append(dict(N=N,a=a,b=b,A=A,anchor_primes=qs,next_prime=np,rows=len(frows),first=frows[0],last=frows[-1],lane_counts=sorted(Counter(x['lane'] for x in frows).items()),factor_sha256=hashlib.sha256(json.dumps(frows,sort_keys=True,separators=(',',':')).encode()).hexdigest()))
        large.append(rec)
    save('extended_wave.json',dict(source_covered=bank.covered,local_fields_equal=local_equal,factor_rows=factor_count,factor_ledger=factor_ledger,rows=large))
    print('extended',local_equal,factor_count,large[-1]['prime'],flush=True)
    U=set(range(design['matching_cells']));sets=[{i for i in U if (m>>i)&1} for m in range(1<<len(U))]
    cases=0;strict=0
    for A,B,C in product(sets,repeat=3):
        groups=[(A,min(2,len(A))),(B,min(2,len(B))),(C,min(1,len(C)))]
        r=occupation_cap(U,groups);expected=min(len(set().union(*(groups[i][0] for i in range(3) if (j>>i)&1)))+sum(groups[i][1] for i in range(3) if not (j>>i)&1) for j in range(8))
        assert r['cap']==expected;cases+=1;strict+=int(r['cap']<min(r['sum_cap'],r['union_cap']))
    fixture=occupation_cap(set(range(10)),[({0,1},2),({0,1},2),(set(range(2,8)),2)])
    g=[({0,1},2),({0,1},2),(set(range(2,8)),2)]
    choices=[[set(c) for k in range(cap+1) for c in combinations(sorted(s),k)] for s,cap in g]
    assert max(len(A|B|C) for A,B,C in product(*choices))==fixture['cap']==4
    save('support_matching.json',dict(exhaustive_cuts=cases,strict_over_min_simple_caps=strict,fixture=fixture,fixture_live=10))
    print('support matching',cases,strict,fixture,flush=True)
    for r in range(design['rank_max']+1):assert u6(r)==(21 if r==0 else u6_credit(r))
    layouts=0
    for d in range(1,design['burau_span_max']+1):
        for k in range(d):
            best=-1
            for c in combinations(range(1,d),k):
                X=d*d-energy((0,*c,d));assert X<=balanced_cap(d,k);best=max(best,X);layouts+=1
            assert best==balanced_cap(d,k)
    mats=0;odd=0
    for n in range(1,design['matrix_dim_max']+1):
        for lags in product(range(-2,3),repeat=n):
            pd=bareiss_pd([[lags[abs(i-j)] for j in range(n)] for i in range(n)])
            assert pd==reflection_pd(lags);mats+=1;odd+=n%2
    assert not reflection_pd((5,4,0));assert bareiss_pd([[5]])
    save('rank_burau_matrix.json',dict(u6_ranks=design['rank_max']+1,u6_rank9=u6(9),u6_rank10=u6(10),u6_rank16=u6(16),burau_layouts=layouts,matrices=mats,odd_matrices=odd,central_coordinate_counterexample=[5,4,0],counterexample_pd=False))
    print('rank/burau/matrix',layouts,mats,odd,flush=True)
    counts=Counter()
    for name in ('upgrade_engine.py','upgrade_tests.py'):
        tr=ast.parse(HERE.joinpath(name).read_text())
        for x in ast.walk(tr):
            if isinstance(x,(ast.Pow,ast.Div)):counts[type(x).__name__]+=1
            if isinstance(x,ast.Constant) and isinstance(x.value,(float,complex)):counts['continuous_literal']+=1
            if isinstance(x,ast.Call):
                f=x.func
                if isinstance(f,ast.Name) and f.id in {'pow','gcd','lcm','float','complex','Fraction'}:counts['banned_call']+=1
            if isinstance(x,ast.Slice) and x.step is not None:counts['stepped_slice']+=1
    assert not counts
    save('UPGRADE_RECEIPT.json',dict(plan_sha256=digest,strict_ast=dict(counts),status='finite tests passed',compiled_lean=False,universal_closure=False))

if __name__=='__main__':checks()
