"""Reconstruct selected scores physically and audit all candidate trees at every head change."""
from pathlib import Path
from fractions import Fraction as F
import json,sys,subprocess,tempfile
from hashlib import sha256
from core import untree
from engine import sos
HERE=Path(__file__).resolve().parent

def main():
    rows=json.loads((HERE/'chains.json').read_bytes())['rows'];trials=json.loads((HERE/'trials.json').read_bytes())['rows']
    lines=[str(len(rows))];assert len(rows)==len(trials)==290
    for q,trial in zip(rows,trials):
        n,m,Q,cap,R=(q[k] for k in ('N','M','Q','cap','R'))
        h=q['witness_head'];name=q['window'];form={'W0':0,'quintic':1,'richardson':2,'W1':3}[name]
        lines.append(f'{n} {m} {Q} {cap} {R} {form} {h}')
        lines.append(f"{len(trial['lower'])} {len(trial['upper'])}")
        for sense in ('lower','upper'):
            for tag,code in sorted(trial[sense].items()):
                t=sorted(untree(code));win=int(tag==q['core_choice' if sense=='lower' else 'debit_choice'])
                lines.append(' '.join(map(str,[win,len(t),*t])))
        if q['debit_choice']=='none':lines.append('0')
        elif q['debit_choice']=='wing_primorial_exact':
            wheel=q['upper_witness'];lines.append(' '.join(map(str,[len(wheel),*wheel])))
        else:
            assert q['debit_choice'].startswith('wing_tree');lines.append('-1')
        if R:
            rr,den,_,fs=sos(Q,cap);root=[(d,v) for d,v in rr.items() if max(fs[d],default=1)<=h]
        else:root=[(1,1)];den=1
        lines.append(f'{len(root)} {den}');lines.extend(f'{d} {v}' for d,v in root)
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'slots'
        subprocess.run(['c++','-std=c++17','-O3',str(HERE/'slots.cpp'),'-lgmpxx','-lgmp','-o',str(exe)],check=True)
        result=subprocess.run([str(exe)],input='\n'.join(lines)+'\n',capture_output=True,text=True,check=True)
    out=[];tot=[0]*5
    data=result.stdout.splitlines();assert len(data)==len(rows)
    for q,v in zip(rows,data):
        checks,tree_slots,length,card,wing,ext,core,credit,fee,sosfee,den=map(int,v.split())
        for i,x in enumerate((checks,tree_slots,length,card,wing)):tot[i]+=x
        H=q['peak'];assert card==q['card'] and F(ext,H)==F(q['signed_extended']) and F(credit,H)==F(q['negative_credit'])
        price=F(q['positive_debit']);assert F(fee,H)<=price
        assert F(q['extended_lower'])<=F(ext,H) and F(q['net'])<=F(ext+credit-fee,H)<=F(core,H)
        if q['R']:
            s=q['wing_error_by_method_at_witness']
            assert F(sosfee,H*den)==F(s['wing_quadratic_sos']['actual'])
            assert F(fee,H)==F(s[q['debit_choice']]['actual'])
        out.append(dict(N=q['N'],M=q['M'],R=q['R'],Q=q['Q'],window=q['window'],head=q['witness_head'],
                    rank_change_inequalities=checks,per_tree_final_slot_checks=tree_slots,slots=length,core_slots=card,
                    exterior_slots=wing,actual_corrected_debit=str(F(ext+credit-fee,H)),core_lower_polynomial_sum=str(F(core,H))))
    a,b,c,d,e=tot
    summary=(f'The independent segmented physical sweep checked {c:,} address occurrences across all 290 configurations. '
             f'These include {d:,} open-core and {e:,} exterior slot occurrences, with internal square seams checked separately. '
             f'It checked {a:,} pointwise inequalities at prime-rank changes for all saved lower and upper trees and {b:,} final-head slot inequalities. '
             'The selected signed debit was verified at every core and skirt address. Independently accumulated Selberg squares on the exterior reproduced the signed prime-progression prices.')
    (HERE/'physical.json').write_text(json.dumps(dict(evidence_class='CERTIFIED_FINITE',summary_text=summary,rows=out,totals=tot),
                            sort_keys=True,separators=(',',':'))+'\n')
if __name__=='__main__':main()
