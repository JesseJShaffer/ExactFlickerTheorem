#!/usr/bin/env python3
"""5UP Stage 11: generalized physical-cell + owner-time cofactor capacity.

MATHEMATICS (for every integer S>=33):
  I_S=(S^2,(S+1)^2), B=(S+1)^2-1, z=floor(cuberoot(B)).
  T(J)={n in J: no prime <=z divides n}.
  q runs over the primes z<q<=S. For W with prime factors <=S,
  C_W(q,J)={r>S: q*r in J, gcd(r,W)=1}.
  M_W(J)=|T(J)|-sum_q |C_W(q,J)| <= #primes in J.
  M_W(J_left U J_right)=M_W(J_left)+M_W(J_right).

Thus M_W(J)>0 certifies a prime in J. Repeated dyadic subdivision
constructs a witness from any strictly positive cell, without using a
primality oracle to select the cell or witness.

The owner-time margin releases unused cofactor capacity, independently:
  M_{j+1}(J)-M_j(J)=U_q(J)-D_q(J)>=0.

These general identities do not *by themselves* assert that an initial
positive cell or a positive bounded-depth release exists for all S.
No unproved all-S premise, user-defined axiom, floating-point arithmetic,
cofactor-primality filter, or prior prime-gap witness is used in selection.

The S-limited finite sweep below is a stress test of a fully parameterized
certificate algorithm, not an all-S existence theorem.
"""
from __future__ import annotations

import argparse
import csv
import importlib.util
import json
from array import array
from dataclasses import dataclass
from functools import lru_cache
from math import gcd, isqrt
from pathlib import Path
from collections import Counter

ROOT=Path(__file__).resolve().parent
NATIVE=ROOT/'5UP_FirstIncidence_ExactOwner_Research_v1.py'
WHEELS={2:2,6:3,30:5,210:7,2310:11,30030:13,510510:17}


def icbrt(n:int)->int:
    if n<0:raise ValueError('nonnegative cube-root argument required')
    lo,hi=0,1
    while hi**3<=n:hi*=2
    while hi-lo>1:
        m=(lo+hi)//2
        if m**3<=n:lo=m
        else:hi=m
    return lo


def prime_sources(limit:int)->list[int]:
    if not NATIVE.is_file():
        raise FileNotFoundError(f'Missing project-native P(n+1) source: {NATIVE}')
    spec=importlib.util.spec_from_file_location('fiveup_stage11_spatial_native',NATIVE)
    mod=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    ps=mod.wave_primes_through(limit)
    if any(ps[i]>=ps[i+1] for i in range(len(ps)-1)):
        raise AssertionError('Expected strictly increasing P(n+1) prime list')
    return ps


@lru_cache(maxsize=16)
def coprime_residues(W:int)->bytearray:
    if W not in WHEELS:raise ValueError(f'unsupported wheel: {W}')
    return bytearray(int(gcd(a,W)==1) for a in range(W))


def q_cofactor_interval(S:int,A:int,B:int,q:int)->tuple[int,int]:
    return max(S+1,(A+q-1)//q),B//q


@dataclass
class Field:
    S:int
    A:int
    B:int
    z:int
    ps:list[int]
    rough:bytearray
    pressure:dict[int,array]
    prefixes:dict[int,array]

    @property
    def size(self)->int:return self.B-self.A+1

    def local_margin(self,W:int,lo:int,hi:int)->int:
        """Half-open offsets [lo,hi), grounded in physical cells."""
        if not (0<=lo<hi<=self.size):raise ValueError('invalid cell')
        pre=self.prefixes[W]
        return pre[hi]-pre[lo]

    def initial_margin(self,W:int)->int:
        return self.local_margin(W,0,self.size)


def build_field(S:int,ps:list[int],wheels:tuple[int,...])->Field:
    if S<33:raise ValueError('Stage 11 finite prefix handles S <= 32')
    if not ps or ps[0]!=2 or ps[-1]<S:
        raise ValueError('Require a complete ordered prime source through S')
    if any(W not in WHEELS or WHEELS[W]>S for W in wheels):
        raise ValueError('All wheel prime factors must be <= S')
    A=S*S+1;B=(S+1)**2-1;z=icbrt(B)
    L=B-A+1
    rough=bytearray(b'\x01')*L
    # Complete cube-root rough sieve. This is *not* a full primality sieve:
    # every higher-owner semiprime is still present until the next stage.
    for p in ps:
        if p>z:break
        first=max(p*p,((A+p-1)//p)*p)
        if first<=B:
            rough[first-A::p]=b'\x00'*((B-first)//p+1)
    pressure={W:array('I',[0])*L for W in wheels}
    masks={W:coprime_residues(W) for W in wheels}
    # Prospective r positions: no check whether r or q*r is prime.
    for q in ps:
        if q<=z:continue
        if q>S:break
        rlo,rhi=q_cofactor_interval(S,A,B,q)
        for r in range(rlo,rhi+1):
            idx=q*r-A
            for W in wheels:
                if masks[W][r%W]:pressure[W][idx]+=1
    prefixes={}
    for W in wheels:
        pre=array('q',[0])*(L+1)
        val=0
        for i in range(L):
            val+=rough[i]-pressure[W][i]
            pre[i+1]=val
        prefixes[W]=pre
    return Field(S,A,B,z,ps,rough,pressure,prefixes)


def first_positive_dyadic(field:Field,W:int,max_depth:int,
                          min_cell_width:int)->dict|None:
    """Fixed dyadic partition; choose first positive cell in the coarsest tier."""
    L=field.size
    for depth in range(max_depth+1):
        bins=1<<depth
        if L//bins<min_cell_width:
            break
        for k in range(bins):
            a=(k*L)//bins
            b=((k+1)*L)//bins
            if b<=a:continue
            m=field.local_margin(W,a,b)
            if m>0:
                return {'depth':depth,'bins':bins,'cell_index':k,
                        'lo_offset':a,'hi_offset_exclusive':b,
                        'physical_lo':field.A+a,
                        'physical_hi':field.A+b-1,
                        'cell_width':b-a,'margin':m}
    return None


def descend_to_witness(field:Field,W:int,cell:dict)->tuple[int,list[dict]]:
    """Construct n in positive cell by exact integer additivity alone."""
    a=cell['lo_offset'];b=cell['hi_offset_exclusive']
    assert field.local_margin(W,a,b)>0
    tree=[]
    while b-a>1:
        mid=(a+b)//2
        left=field.local_margin(W,a,mid)
        right=field.local_margin(W,mid,b)
        if left+right!=field.local_margin(W,a,b):
            raise AssertionError('additive interval margin violated')
        # The leftmost positive child is chosen without primality data.
        if left>0:a,b,choice=a,mid,'left'
        elif right>0:a,b,choice=mid,b,'right'
        else:raise AssertionError('positive margin lost by bisection')
        tree.append({'choose':choice,'left_margin':left,'right_margin':right,
                     'interval_lo':field.A+a,'interval_hi':field.A+b-1})
    if field.local_margin(W,a,b)!=1 or field.rough[a]!=1 or field.pressure[W][a]!=0:
        raise AssertionError('non-prime singleton or malformed capacity')
    return field.A+a,tree


def owner_release(field:Field,W:int,max_steps:int,
                  lo_offset:int=0,hi_offset_exclusive:int|None=None)->dict:
    """Any-cell ordered temporal margin; defaults to the full square shell.

    This supplies the second axis of the generalized space/time capacity grid.
    Its shadow closures are local to the chosen cell and never inspect whether
    any *cofactor* is prime.
    """
    if hi_offset_exclusive is None:hi_offset_exclusive=field.size
    a=lo_offset;b=hi_offset_exclusive
    if not (0<=a<b<=field.size):raise ValueError('invalid owner cell')
    L=field.A+a;U=field.A+b-1
    margin=field.local_margin(W,a,b)
    if margin>0:return {'steps':0,'margin':margin,'cutoff':field.z,'credits':0,'closed':0}
    if max_steps<=0:return {'steps':None,'margin':margin,'cutoff':None,'credits':0,'closed':0}
    mask=field.rough[a:b].copy()
    cr=coprime_residues(W)
    released=0;closed_total=0
    events=[]
    for q in field.ps:
        if q<=field.z:continue
        if q>field.S:break
        rlo,rhi=max(field.S+1,(L+q-1)//q),U//q
        cap=sum(cr[r%W] for r in range(rlo,rhi+1))
        first=max(q*q,((L+q-1)//q)*q)
        closed=0
        for n in range(first,U+1,q):
            idx=n-L
            if mask[idx]:
                mask[idx]=0;closed+=1
        credit=cap-closed
        if credit<0:raise AssertionError('cell cofactor cap smaller than closures')
        margin+=credit;released+=credit;closed_total+=closed
        events.append({'q':q,'cap':cap,'closed':closed,'credit':credit,
                       'margin':margin})
        if margin>0:
            return {'steps':len(events),'margin':margin,'cutoff':q,
                    'credits':released,'closed':closed_total,'events':events}
        if len(events)>=max_steps:break
    return {'steps':None,'margin':margin,'cutoff':None,
            'credits':released,'closed':closed_total,'events':events}


def field_after_owner_steps(field:Field,W:int,steps:int)->Field:
    """Exact residual-void field after an owner prefix, without primality tests.

    All cells can then be certified/bisected at that later owner stage. This is
    the genuinely two-parameter spatial x temporal capacity construction.
    """
    if steps<0:raise ValueError('negative owner depth')
    mask=field.rough.copy()
    rest=array('I',field.pressure[W])
    cr=coprime_residues(W)
    done=0
    for q in field.ps:
        if q<=field.z:continue
        if q>field.S:break
        if done>=steps:break
        first=max(q*q,((field.A+q-1)//q)*q)
        for n in range(first,field.B+1,q):
            mask[n-field.A]=0
        rlo,rhi=q_cofactor_interval(field.S,field.A,field.B,q)
        for r in range(rlo,rhi+1):
            if cr[r%W]:
                j=q*r-field.A
                if rest[j]<1:raise AssertionError('prospective owner cap underflow')
                rest[j]-=1
        done+=1
    if done!=steps:raise ValueError('requested owner depth exceeds available owners')
    pre=array('q',[0])*(field.size+1)
    val=0
    for i in range(field.size):
        val+=mask[i]-rest[i]
        pre[i+1]=val
    return Field(field.S,field.A,field.B,field.z,field.ps,
                 mask,{W:rest},{W:pre})


def independent_prime_oracle(n:int,ps:list[int]|None=None)->bool:
    """Audit only. Independent 6k±1 trial division, not native source primes."""
    if n<2:return False
    if n%2==0:return n==2
    if n%3==0:return n==3
    for d in range(5,isqrt(n)+1,6):
        if n%d==0 or n%(d+2)==0:return False
    return True


def shell_row(field:Field,W:int,max_depth:int,min_width:int,
              owner_limit:int,audit:bool,save_tree:bool=False)->dict:
    c=first_positive_dyadic(field,W,max_depth,min_width)
    w=None;tree=[]
    if c is not None:
        w,tree=descend_to_witness(field,W,c)
        if audit and not independent_prime_oracle(w,field.ps):
            raise AssertionError(f'witness oracle disagrees at S={field.S}, n={w}')
    rel=owner_release(field,W,owner_limit) if owner_limit else None
    cell_rough=(sum(field.rough[c['lo_offset']:c['hi_offset_exclusive']]) if c else None)
    cell_capacity=(sum(field.pressure[W][c['lo_offset']:c['hi_offset_exclusive']]) if c else None)
    if c and cell_rough-cell_capacity!=c['margin']:
        raise AssertionError('local certificate decomposed count mismatch')
    temporal_witness=None
    temporal_tree=[]
    if save_tree and rel and rel['steps'] is not None and rel['steps']>0:
        staged_field=field_after_owner_steps(field,W,rel['steps'])
        if staged_field.initial_margin(W)!=rel['margin']:
            raise AssertionError('full-shell temporal/spatial field margins disagree')
        root_cell=first_positive_dyadic(staged_field,W,0,1)
        temporal_witness,temporal_tree=descend_to_witness(staged_field,W,root_cell)
        if audit and not independent_prime_oracle(temporal_witness,field.ps):
            raise AssertionError('temporal certificate witness disagrees with audit')
    row={'S':field.S,'W':W,'z':field.z,
         'A':field.A,'B':field.B,
         'initial_rough_voids':field.rough.count(1),
         'prospective_capacity':sum(field.pressure[W]),
         'global_margin':field.initial_margin(W),
         'certified_by_spatial':int(c is not None),
         'first_positive_depth':c['depth'] if c else None,
         'first_positive_cell_width':c['cell_width'] if c else None,
         'first_positive_cell_margin':c['margin'] if c else None,
         'first_positive_cell_rough_count':cell_rough,
         'first_positive_cell_cofactor_capacity':cell_capacity,
         'first_positive_cell_lo':c['physical_lo'] if c else None,
         'first_positive_cell_hi':c['physical_hi'] if c else None,
         'constructed_witness':w,
         'constructed_witness_mod4':w%4 if w is not None else None,
         'constructed_witness_prime_subfamily':(
             {1:'P_R1',5:'P_R5',7:'P_R7',11:'P_R11'}.get(w%12,'P_Lower')
             if w is not None else None),
         'temporal_steps_to_positive':rel['steps'] if rel else None,
         'temporal_cutoff':rel['cutoff'] if rel else None,
         'temporal_margin':rel['margin'] if rel else None}
    if save_tree:
        row['bisection_tree']=tree
        row['release_events']=rel.get('events',[]) if rel else []
    return row


def write_csv(out:Path,rows:list[dict]):
    if not rows:return
    out.parent.mkdir(parents=True,exist_ok=True)
    cols=list(dict.fromkeys(k for r in rows for k in r.keys() if k not in ('bisection_tree','release_events','temporal_bisection_tree')))
    with out.open('w',newline='',encoding='utf-8') as f:
        writer=csv.DictWriter(f,cols);writer.writeheader()
        for r in rows:writer.writerow({k:r.get(k) for k in cols})


def run(args)->dict:
    if args.range_start<33 or args.range_end<args.range_start:
        raise ValueError('Require 33 <= start <= end')
    if args.max_depth<0 or args.owner_limit<0 or args.min_cell_width<1:
        raise ValueError('Nonnegative depths/limits and positive cell width required')
    requested=sorted(set(range(args.range_start,args.range_end+1))|set(args.focus_shells))
    if requested[0]<33:raise ValueError('Focus shell must be >=33')
    wheels=tuple(dict.fromkeys(args.wheels))
    if any(W not in WHEELS for W in wheels):raise ValueError('unsupported wheel')
    ps=prime_sources(requested[-1]+40)
    rows=[];focus=[]
    for S in requested:
        eligible=tuple(W for W in wheels if WHEELS[W]<=S)
        field=build_field(S,ps,eligible)
        for W in eligible:
            row=shell_row(field,W,args.max_depth,args.min_cell_width,
                          args.owner_limit,args.audit_witness,S in args.focus_shells)
            rows.append(row)
            if S in args.focus_shells:focus.append(row)
    rows_in_range=[r for r in rows if args.range_start<=r['S']<=args.range_end]
    stats=[]
    for W in wheels:
        rr=[r for r in rows_in_range if r['W']==W]
        if not rr:continue
        hist=Counter(str(r['first_positive_depth']) if r['first_positive_depth'] is not None
                     else 'unresolved' for r in rr)
        stats.append({'W':W,'tested':len(rr),
                      'global_positive':sum(r['global_margin']>0 for r in rr),
                      'spatial_positive':sum(r['certified_by_spatial'] for r in rr),
                      'temporal_positive':sum(r['temporal_steps_to_positive'] is not None for r in rr)
                          if args.owner_limit else None,
                      'min_global_margin':min(r['global_margin'] for r in rr),
                      'depth_histogram':dict(sorted(hist.items()))})
    summary={'version':'0.2',
             'method':'generalized deterministic local cofactor upper bounds + additivity + owner releases',
             'range':[args.range_start,args.range_end],
             'focus_shells':args.focus_shells,
             'max_dyadic_depth':args.max_depth,
             'min_initial_cell_width':args.min_cell_width,
             'owner_stage_limit':args.owner_limit,
             'wheel_statistics':stats,
             'proof_status':{'all_S_local_capacity_inequality':'mathematical implication from Stage11 exact partition',
                             'additive_bisection':'exact integer identity',
                             'universal_positive_cell_existence':'not established'},
             'oracle_policy':'optional audit only; no primality checks in margin or witness selection'}
    args.out_dir.mkdir(parents=True,exist_ok=True)
    write_csv(args.out_dir/'spatial_temporal_capacity_rows.csv',rows)
    (args.out_dir/'focus_certificates.json').write_text(json.dumps(focus,indent=2),encoding='utf-8')
    (args.out_dir/'summary.json').write_text(json.dumps(summary,indent=2),encoding='utf-8')
    return summary


def main():
    ap=argparse.ArgumentParser(description='Stage11 generalized physical-cell/owner-time capacity certificates')
    ap.add_argument('--range-start',type=int,default=5001)
    ap.add_argument('--range-end',type=int,default=5100)
    ap.add_argument('--focus-shells',nargs='*',type=int,default=[6715,6900,9489,10000,20000,30000,50000])
    ap.add_argument('--wheels',nargs='+',type=int,default=[210,2310,30030])
    ap.add_argument('--max-depth',type=int,default=8)
    ap.add_argument('--min-cell-width',type=int,default=64,
                    help='Minimum width for FIRST positive cell (descent to singleton follows certificate)')
    ap.add_argument('--owner-limit',type=int,default=16)
    ap.add_argument('--audit-witness',action='store_true')
    ap.add_argument('--out-dir',type=Path,default=Path('stage11_spatial_temporal_v0_2_results'))
    args=ap.parse_args()
    summary=run(args)
    print(json.dumps(summary,indent=2))
    print('Results:',args.out_dir)

if __name__=='__main__':main()
