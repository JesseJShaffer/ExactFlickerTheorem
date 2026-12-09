#!/usr/bin/env python3
"""Post-forecast independent reference verification. Reference sieves and
physical iteration occur only here, never in the prospective producer."""
from pathlib import Path
from collections import Counter,defaultdict
from math import isqrt
from importlib.util import spec_from_file_location,module_from_spec
import json,hashlib,argparse
D=Path(__file__).resolve().parent

def read(n):return json.loads((D/n).read_text())
def dump(n,x):(D/n).write_text(json.dumps(x,indent=2,sort_keys=True)+'\n')
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def sieve(B):
    C=bytearray(B+1);C[:2]=b'\1\1'
    for p in range(2,isqrt(B)+1):
        if not C[p]:C[p*p:B+1:p]=b'\1'*((B-p*p)//p+1)
    return C

def segmented(L,B,bank):
    C=bytearray(B-L+1)
    for p in bank:
        if p*p>B:break
        start=max(p*p,((L+p-1)//p)*p)
        if start<=B:C[start-L::p]=b'\1'*((B-start)//p+1)
    if L<=1:
        for x in range(max(0,L),min(1,B)+1):C[x-L]=1
    return C

def main():
    # Forecast files are already saved. Freeze SHA identities before any reference query.
    paths=sorted(p for p in D.glob('*FORECAST.json') if p.name!='HANDOFF_RECEIPT_FORECAST.json')
    hashes={p.name:sha(p) for p in paths};dump('FROZEN_FORECAST_SHA256.json',hashes)
    s=Counter();details={};mainmax=0
    for p in paths:
        f=json.loads(p.read_text())
        if f['schema'] in ('PG5_STRUCTURAL_SUBWAVE','PG5_CACHED_PROFILE_CONTROL'):
            mainmax=max(mainmax,*[(c['K']+1)*c['A']+c['delta'] for c in f['cases']])
    C=sieve(max(mainmax,(3934+1)**2));s['reference_limit']=len(C)-1
    def witness(A,d,l,u,W,flag,tag):
        assert W and len(W)==len(set(W)) and all(0<=a<A for a in W)
        for j in range(l,u+1):
            assert any(not flag(A*j+d+a) for a in W),(tag,A,d,j,W)
            s['subset_frame_witness_checks']+=1
    for p in paths:
        f=json.loads(p.read_text());tag=f['schema'];before=s.copy()
        if tag in ('PG5_STRUCTURAL_SUBWAVE','PG5_CACHED_PROFILE_CONTROL'):
            for c in f['cases']:
                A,d=c['A'],c['delta'];nextl=c['start']
                for b in c['accepted']:
                    assert b['l']==nextl and b['u']-b['l']+1>=4;nextl=b['u']+1
                    assert b['structural']['clock']<= (b['u']-b['l']+1)//4
                    assert all((b['u']-r)//b['structural']['clock']-(b['l']-1-r)//b['structural']['clock']>=4 for r in range(b['structural']['clock']))
                    for W in b['witness_subsets']:
                        assert c['diameter_cap'] is None or max(W)-min(W)<=c['diameter_cap'];witness(A,d,b['l'],b['u'],W,lambda x:C[x],tag)
                    for j in range(b['l'],b['u']+1):
                        assert A-sum(C[A*j+d:A*(j+1)+d])>=b['rank_floor'];s['full_frame_rank_checks']+=1
                assert nextl==c['K']+1
        elif tag=='PG5_MATCHED_ROW_COMPRESSION':
            for b in f['cases']:
                for W in b['r4_witnesses']:witness(b['A'],b['delta'],b['l'],b['u'],W,lambda x:C[x],tag)
                if b['structural_proof']:witness(b['A'],b['delta'],b['l'],b['u'],b['structural_proof']['witness'],lambda x:C[x],tag)
        elif tag=='PG5_FRAME_INVARIANT_CUT':
            for c in f['cases']:
                A,d,l,u,m,n=[c[k] for k in ('A','delta','l','u','left_mod','right_mod')];H=[a for a in range(A) if all((d+a)%p for p in range(2,A+1) if A%p==0 and not C[p])]
                assert len(H)==c['head_slots'] and A%m==A%n==0
                for side,mod in [('left',m),('right',n)]:
                    for r,ws in c[side+'_witnesses'].items():
                        W=[a for w in ws for a in w['witness']];assert len(W)==len(set(W)) and all((d+a)%mod==int(r) for a in W)
                        for w in ws:witness(A,d,l,u,w['witness'],lambda x:C[x],tag)
                for j in range(l,u+1):
                    occ=[a for a in H if C[A*j+d+a]];assert len(occ)<=c['cut_cap']
                    for side,mod in [('left',m),('right',n)]:
                        for r,cap in c[side+'_caps'].items():assert sum((d+a)%mod==int(r) for a in occ)<=cap;s['fiber_capacity_checks']+=1
                    s['physical_cut_checks']+=1
        elif tag=='PG5_TRANSFER_CONTROL':
            for c in f['cases']:
                A,d,l,u,j=[c[k] for k in ('A','delta','l','u','j0')];L=A*l+d;B=A*(u+1)+d-1
                small=sieve(isqrt(B));bank=[p for p in range(2,len(small)) if not small[p]];F=segmented(L,B,bank)
                for W in c['witness_subsets']:
                    assert c['physical_target'][0]<=A*j+d+min(W)<=A*j+d+max(W)<=c['physical_target'][1]
                    witness(A,d,l,u,W,lambda x:F[x-L],tag);s['transfer_target_checks']+=1
                s['transfer_reference_window_positions']+=len(F)
        elif tag=='PG5_CARRY_AWARE_PHASE':
            for c in f['certificates']:witness(c['A'],c['delta'],c['l'],c['u'],c['W'],lambda x:C[x],tag)
            a,b=f['common_placement_interval']
            for N in range(a,b+1):
                ok=False
                for c in f['certificates']:
                    A,d,W=c['A'],c['delta'],c['W'];j=(N*N+1-d-min(W)+A-1)//A
                    if c['l']<=j<=c['u'] and N*N<A*j+d+min(W) and A*j+d+max(W)<=N*N+2*N:
                        assert any(not C[A*j+d+x] for x in W);ok=True;break
                assert ok;s['joint_phase_shell_checks']+=1
            assert not C[41] and not C[59] and C[49] and C[51]
            s['cyclic_negative_controls']+=1
        elif tag=='PG5_SUBWAVE_HANDOFF':
            prior=read(f['prior_source'])
            for a,b in f['merged_coverage']:
                for N in range(a,b+1):
                    ok=False
                    for z in f['intervals']:
                        A,d,W=z['A'],z['delta'],z['W'];j=max(z['l'],(N*N+1-d-min(W)+A-1)//A)
                        if j<=z['u'] and N*N<A*j+d+min(W) and A*j+d+max(W)<=N*N+2*N:
                            assert any(not C[A*j+d+x] for x in W);ok=True;break
                    if not ok:
                        for z in prior['intervals']:
                            if z['N_min']<=N<=z['N_max']:
                                A=z['A'];start,d=min((((N*N+1-p['delta']+A-1)//A)*A+p['delta'],p['delta']) for p in z['active_phases'])
                                K=next(p['K'] for p in z['active_phases'] if p['delta']==d);assert 1<=(start-d)//A<=K and N*N<start and start+A<=(N+1)**2
                                assert 0 in C[start:start+A];ok=True;break
                    assert ok,(N,'no valid receiver');s['continuous_shell_receiving_checks']+=1
        elif tag=='PG5_MARKED_FIBER_RANK':
            A,d,l,u=f['A'],f['delta'],f['l'],f['u'];sets=[]
            for side in f['sides']:
                W=side['witness_subsets'];flat=[a for w in W for a in w];assert len(flat)==len(set(flat));sets.append(set(flat))
                for w in W:witness(A,d,l,u,w,lambda x:C[x],tag)
            assert not sets[0]&sets[1]
            for j in range(l,u+1):
                assert sum(not C[A*j+d+a] for a in sets[0]|sets[1])>=f['rank']['rank_floor'];s['marked_rank_checks']+=1
        elif tag=='PG5_SINGLETON_COARSENED_CONTROL':
            for c in f['cases']:
                if c['proof']:witness(c['A'],c['delta'],c['l'],c['u'],c['proof']['witness'],lambda x:C[x],tag)
        details[p.name]={k:s[k]-before[k] for k in s if s[k]!=before[k]}
    # Independent valuation-law controls (same arm and mirrored arm), including
    # zero difference via divisibility rather than a valuation of zero.
    def val(x,p):
        e=0
        while x%p==0:e+=1;x//=p
        return e
    for E in [120,210,840,1680,518400]:
        for a in range(3, min(E//2,75),2):
            for b in range(3,min(E//2,75),2):
                for p in (3,5,7,11,13):
                    for y in (b,E-b):
                        e,f=val(a,p),val(y,p);g=p**min(e,f)
                        assert (y-a)%g==0
                        if e!=f:assert (y-a)%(g*p)!=0
                        s['valuation_coupling_controls']+=1
    assert hashes=={p.name:sha(p) for p in paths}
    dump('VERIFICATION_RECEIPT.json',dict(schema='PG5_POST_OPEN_VERIFICATION',all_pass=True,checks=dict(s),per_file=details,forecast_hashes=hashes))
    print(dict(s))
if __name__=='__main__':main()
