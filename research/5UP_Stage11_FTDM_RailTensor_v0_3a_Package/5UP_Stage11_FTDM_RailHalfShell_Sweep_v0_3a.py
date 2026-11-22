#!/usr/bin/env python3
"""Stage 11 W210: no post-cube owner releases, positive rail-or-half certificate.

Input frontier CSV is optional: it accelerates repeated audits by selecting only
shells whose previously computed FULL-shell W210 capacity margin was <=0.
All selected difficult shells are recomputed from scratch using only the exact
cube-root rough sieve and the periodic FTDM/cofactor rail-prefix formula.
The shell's prime coordinates, full BP2 owner hits, and prime counts are NOT
read or used for constructing these positive certificates.
"""
from __future__ import annotations
import argparse, csv, importlib.util, json, sys
from collections import Counter
from pathlib import Path

HERE=Path(__file__).resolve().parent
SRC=HERE/'5UP_Stage11_FTDM_RailTensor_Capacity_v0_3a.py'

def load_rail():
    spec=importlib.util.spec_from_file_location('fiveup_v03a_rail_sweep_parent',SRC)
    mod=importlib.util.module_from_spec(spec);sys.modules[spec.name]=mod;spec.loader.exec_module(mod)
    return mod


def raw_shell_rail_certificate(S:int,W:int,ps:list[int],max_depth:int=1):
    m=load_rail();base=m.load_ftdm().load_base()
    A=S*S+1;B=(S+1)**2-1;z=base.icbrt(B);L=B-A+1
    rough=bytearray(b'\x01')*L
    for p in ps:
        if p>z:break
        first=max(p*p,((A+p-1)//p)*p)
        if first<=B:rough[first-A::p]=b'\x00'*((B-first)//p+1)
    sources=[q for q in ps if z<q<=S]
    def margin_vector(a,b):
        Rc=Counter()
        for i in range(a,b):
            if rough[i]:Rc[(A+i)%12]+=1
        caps={u:sum(m.rail_cofactor_floor_cap(S,A+a,A+b-1,q,W,u) for q in sources)
              for u in m.RAILS}
        return {u:Rc[u]-caps[u] for u in m.RAILS},sum(Rc.values())-sum(caps.values())
    whole,global_m=margin_vector(0,L)
    chosen=None
    for u in m.RAILS:
        if whole[u]>0:
            chosen={'depth':0,'cell_index':0,'cell_lo':A,'cell_hi':B,
                    'certified_rail':f'P_R{u}','lower_margin':whole[u]};break
    half_details={}
    if chosen is None and max_depth>0:
        for depth in range(1,max_depth+1):
            bins=1<<depth
            for c in range(bins):
                a=c*L//bins;b=(c+1)*L//bins
                v,cm=margin_vector(a,b)
                if depth==1:half_details[f'half_{c}']=v
                for u in m.RAILS:
                    if v[u]>0:
                        chosen={'depth':depth,'cell_index':c,'cell_lo':A+a,'cell_hi':A+b-1,
                                'certified_rail':f'P_R{u}','lower_margin':v[u]};break
                if chosen:break
            if chosen:break
    return {'S':S,'z':z,'global_margin':global_m,
            'P_R1_margin':whole[1],'P_R5_margin':whole[5],
            'P_R7_margin':whole[7],'P_R11_margin':whole[11],
            'best_whole_rail_margin':max(whole.values()),
            'certification_stage':('whole_rail' if chosen and chosen['depth']==0
                                   else 'rail_subcell' if chosen else 'inconclusive'),
            'depth':chosen['depth'] if chosen else None,
            'cell_index':chosen['cell_index'] if chosen else None,
            'cell_lo':chosen['cell_lo'] if chosen else None,
            'cell_hi':chosen['cell_hi'] if chosen else None,
            'certified_rail':chosen['certified_rail'] if chosen else None,
            'certified_margin':chosen['lower_margin'] if chosen else None},half_details


def run(wheel:int,frontier_csv:Path|None,shells:list[int],max_depth:int,out_dir:Path):
    m=load_rail();base=m.load_ftdm().load_base()
    if wheel not in base.WHEELS or wheel%6:
        raise ValueError('Wheel must be one of project-supported multiples of 6')
    if frontier_csv:
        allrows=list(csv.DictReader(frontier_csv.open(newline='')))
        targets=[int(x['S']) for x in allrows if int(x['initial_margin'])<=0]
        pass_prior=sum(int(x['initial_margin'])>0 for x in allrows)
        prior_by_shell={int(x['S']):int(x['initial_margin']) for x in allrows}
    else:
        targets=shells;pass_prior=0;prior_by_shell={}
    if not targets and not pass_prior:raise ValueError('No shells to investigate')
    maxS=max(targets) if targets else 33
    ps=base.prime_sources(maxS+100)
    results=[];half_details=[]
    for S in targets:
        if S<33 or base.WHEELS[wheel]>S:raise ValueError('Invalid square shell/wheel horizon')
        row,halves=raw_shell_rail_certificate(S,wheel,ps,max_depth)
        if S in prior_by_shell and row['global_margin']!=prior_by_shell[S]:
            raise AssertionError(f'Independent frontier mismatch at S={S}')
        results.append(row)
        if row['depth'] and row['depth']>=1:
            for half,v in halves.items():
                half_details.append({'S':S,'half':half,**{f'P_R{k}':v[k] for k in m.RAILS}})
    out_dir.mkdir(parents=True,exist_ok=True)
    if results:
        with (out_dir/'ftdm_rail_rescue_certificates.csv').open('w',newline='') as f:
            w=csv.DictWriter(f,fieldnames=list(results[0]));w.writeheader();w.writerows(results)
    if half_details:
        with (out_dir/'ftdm_unresolved_rail_halves.csv').open('w',newline='') as f:
            w=csv.DictWriter(f,fieldnames=list(half_details[0]));w.writeheader();w.writerows(half_details)
    hist=dict(Counter(str(x['depth']) for x in results))
    report={'W':wheel,'tested_shells_recomputed':len(results),'prior_full_shell_positives':pass_prior,
            'rail_whole_positive':sum(x['depth']==0 for x in results),
            'rail_positive_after_subdivision':sum(x['depth'] is not None and x['depth']>0 for x in results),
            'inconclusive':sum(x['depth'] is None for x in results),
            'max_depth_allowed':max_depth,'depth_distribution':hist,
            'total_shells_accounted':pass_prior+len(results),
            'source':'exact cube-root rough and modulo12 wheel × cofactor periodic prefix, no prime-label queries'}
    (out_dir/'ftdm_rail_rescue_summary.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))
    return report


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--wheel',type=int,default=210)
    p.add_argument('--frontier-csv',type=Path,default=None)
    p.add_argument('--shells',type=int,nargs='+',default=[6715,9489,10000,8529])
    p.add_argument('--max-depth',type=int,default=1)
    p.add_argument('--out-dir',type=Path,default=Path('stage11_ftdm_rail_rescue'))
    a=p.parse_args();run(a.wheel,a.frontier_csv,a.shells,a.max_depth,a.out_dir)
if __name__=='__main__':main()
