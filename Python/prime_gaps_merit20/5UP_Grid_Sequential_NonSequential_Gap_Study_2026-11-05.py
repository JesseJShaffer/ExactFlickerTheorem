#!/usr/bin/env python3
"""5UP Full/Prime Modular Grid: factorial diagonal and prime-gap rail-cover analysis.

Default source is the independently factorized 71-event exact-species JSON from
5UP_Prime_Record_Gap_ExactSpecies_71_Events_2026-11-05.json.
Pure standard library. No modifications to Lean kernels or source inputs.
"""
import argparse
import collections
import json
import math
from pathlib import Path

WHEELS = (2, 6, 30, 210, 2310)


def stage(a, b, w):
    nodes = [a] + [x for x in range(a+2, b, 2) if math.gcd(x, w) == 1] + [b]
    steps = [y-x for x,y in zip(nodes,nodes[1:])]
    assert sum(steps) == b-a
    return {'wheel':w, 'interior_survivors':len(nodes)-2, 'steps':steps,
            'max_step':max(steps), 'step_energy':sum(s*s for s in steps)}


def owners(row):
    return sorted({o['LPF'] for o in row})


def seq_slots(row, prime):
    return [i for i, obj in enumerate(row, 1) if obj['n']%prime == 0]


def event_record(event, row):
    a,b,g = event['left_prime'],event['right_prime'],event['gap']
    k = max(0,g//2 - 1) if a>2 else 0
    assert b-a==g and len(row)==k
    for i,obj in enumerate(row,1):
        x=a+2*i
        assert obj['n']==x and obj['LPF']==obj['signature'][0][0]
        assert x % obj['LPF']==0 and obj['LPF'] < x
        assert math.prod(p**v for p,v in obj['signature'])==x
    op=owners(row)
    stages=[stage(a,b,w) for w in WHEELS]
    return {
        'event':event['event'], 'record':event['record'],'type':event['type'],
        'left_prime':a,'right_prime':b,'prime_step':g,'odd_interior_count':k,
        'least_complete_prime_cutoff':max(op,default=None),
        'owner_prime_count':len(op), 'owner_primes':op,
        'LPF_word':[obj['LPF'] for obj in row],
        'q3_slot_coverage':sum(obj['LPF']==3 for obj in row),
        'q5_slot_coverage':sum(obj['LPF']==5 for obj in row),
        'q7_slot_coverage':sum(obj['LPF']==7 for obj in row),
        'square_source_population':sum(obj['j']>0 for obj in row),
        'cube_source_population':sum(obj['l']>0 for obj in row),
        'shared_source_population':sum(obj['s']>0 for obj in row),
        'q_square_depth_positions':sum(any(v>=2 for _,v in obj['signature']) for obj in row),
        'q_cube_depth_positions':sum(any(v>=3 for _,v in obj['signature']) for obj in row),
        'square_absorber_pseudo_rank1':sum(obj['pseudo_model_B_rho']==1 for obj in row),
        'wheel_stages':stages,
        'final_step_energy':g*g,
        'residual_rail_slots':{str(q):seq_slots(row,q) for q in op},
    }


def compare(f,e):
    assert f['prime_step']==e['prime_step']
    shift=e['left_prime']-f['left_prime']
    m={str(w): shift%w==0 for w in (3,5,7,6,30,210,2310)}
    return {
        'gap':e['prime_step'], 'record':e['record'],'left_first':f['left_prime'],
        'left_repeat':e['left_prime'],'shift':shift,'same_phase':m,
        'same_LPF_slots':sum(x==y for x,y in zip(f['LPF_word'],e['LPF_word'])),
        'odd_slots':e['odd_interior_count'],
        'same_210_step_code':f['wheel_stages'][3]['steps']==e['wheel_stages'][3]['steps'],
    }


def fmt(v):
    return f'{v:,}'


def build(source):
    data=json.loads(source.read_text())
    by=collections.defaultdict(list)
    for row in data['composite_detail']:
        by[row['event']].append(row)
    events=[event_record(e,by[e['event']]) for e in data['summary_events']]
    first={e['record']:e for e in events if e['type']=='new'}
    repeats=[compare(first[e['record']],e) for e in events if e['type']=='repeat']
    assert len(events)==71 and len(repeats)==21
    assert sum(e['odd_interior_count'] for e in events)==6533
    assert [e['left_prime'] for e in events if e['record']==10]==[1327,8467]
    assert [e['prime_step'] for e in events if e['record']==11]==[36]*3
    assert sum(r['same_phase']['210'] for r in repeats)==1
    assert sum(r['same_phase']['30'] for r in repeats)==5
    assert sum(r['same_phase']['6'] for r in repeats)==13

    # Factorial diagonal: all modulus t zero and LPF(n!+t)==LPF(t).
    F=math.factorial(7)
    def least_factor(n):
        for d in range(2,math.isqrt(n)+1):
            if n%d==0:return d
        return n
    factorial=[{'offset':t, 'value':F+t, 'row_divisor':t,
                'quotient':(F+t)//t,'remainder':(F+t)%t,
                'LPF':least_factor(F+t),'LPF_offset':least_factor(t)}
               for t in range(2,8)]
    assert all(x['remainder']==0 and x['LPF']==x['LPF_offset'] for x in factorial)

    focus={}
    for left in (113,293,317,1129,1327,8467,9551,12853,14107,1357201,1561919):
        e=next(e for e in events if e['left_prime']==left)
        row=by[e['event']]
        focus[str(left)]={
            'left':left,'right':e['right_prime'],'gap':e['prime_step'],
            'odd_slots':[{'j':i,'x':obj['n'],'LPF':obj['LPF'],
                          'RSC':[obj[k] for k in ('k','j','l','s')],
                          'prime_factor_exponents':obj['signature'],
                          'prime_square_depths':[p for p,v in obj['signature'] if v>=2]}
                         for i,obj in enumerate(row,1)],
            'rows':{str(q):seq_slots(row,q) for q in (3,5,7,11,13,17,19,23,29,31,37,43,61,73,79,103) if seq_slots(row,q)},
            'wheel210_steps':e['wheel_stages'][3]['steps'],
        }
    assert focus['1327']['wheel210_steps']==focus['8467']['wheel210_steps']==[4,2,6,4,6,8,4]
    # all small primes completely cover the 13-number interval 114..126
    assert all(math.gcd(x,2310)>1 for x in range(114,127))
    assert math.gcd(113,2310)==math.gcd(127,2310)==1

    result={
        'schema':'5UP_FullGrid_FactorialDiagonal_vs_CompositeRailPrimeGap',
        'version':'1.0','data_basis':'71 record/repeat gap events, 6533 odd interior composites',
        'domain_notes':[
           'Full Modular Signature at (X,d): quotient=X//d, residual=X%d.',
           'Factorial n! produces zero on diagonal row d=t at x=n!+t for 2<=t<=n.',
           'Prime row q of an odd gap (a,b): slot j is zero iff j == -a*(2^-1) modulo q.',
           'Least complete prime cutoff is max of all interior LPF owners.',
           'For q odd, q^2 divides x exactly when x%q=0 and (x//q)%q=0.',
           'Wheels pin prime endpoints and retain only interior positions coprime to W.',
           'Matching phases of gap copies require their start displacement divisible by W.',
           'Same final gap length does not require a shared low-wheel phase.',
           'Prime-gap endpoints are independently prime; CRT covering supplies compositeness of the interior.'
        ],
        'factorial_7':{'anchor':F,'rows':factorial},
        'prime_record_events':events,
        'repeat_phase_comparisons':repeats,
        'repeat_phase_counts':{str(w):sum(r['same_phase'][str(w)] for r in repeats) for w in (3,5,7,6,30,210,2310)},
        'focus':focus,
    }
    return result


def make_markdown(d):
    ev=d['prime_record_events']; focus=d['focus']; rep=d['repeat_phase_comparisons']
    lines=[]
    add=lines.append
    add('# 5UP Full Modular Grid — Factorial Diagonal vs Non-Sequential Prime-Gap Rail Covers')
    add('')
    add('**Analysis date:** 2026-11-05. Computed from the 71-event exact-species dataset. This is an exact finite computation and an arithmetic theorem proposal, not a Lean-kernel build. No existing project files modified.')
    add('')
    add('## 1. Coordinate rule and two forms of zero')
    add('')
    add('For grid x=X and modulus y=d>=2, `Q_d(X)=X//d` and `r_d(X)=X%d`. A factorial `F=n!` gives `(F+t)%t=0` for all `2<=t<=n`. Its first-owner sequence is also exact: `LPF(F+t)=LPF(t)`. This is the full-modulus diagonal, not merely a prime-only wheel.')
    add('')
    add('For a consecutive odd prime pair `a<b`, put `x_j=a+2j` at `j=1..K`, where `K=(b-a)/2-1`. For an odd prime q, the zero row is `j ≡ -a*inverse(2,q) (mod q)`. Let `Z_q(j)` be its indicator; the composite coverage certificate is `OR_{q<=sqrt(b)} Z_q(j)=1` at all interior slots, with proper owner `LPF(x_j)` selecting one prime per slot. The first complete sieve cutoff is `max_j LPF(x_j)`.')
    add('')
    add('A CRT selection of row phases yields a composite-covering interval; separately prime endpoints give an actual consecutive-prime gap. Square/cube digit depth distinguishes species on the same zero row: `q^2|X iff X%q=0 and (X//q)%q=0`.')
    add('')
    add('## 2. Factorial example at 7!')
    add('')
    add('| Offset t | X=5040+t | Full grid zero row d | Quotient | First owner LPF(X) |')
    add('|---:|---:|---:|---:|---:|')
    for z in d['factorial_7']['rows']:
        add(f"| {z['offset']} | {fmt(z['value'])} | {z['row_divisor']} | {z['quotient']} | {z['LPF']} |")
    add('')
    add('## 3. Non-sequential complete small-wheel cover: 113 → 127')
    add('')
    add('Every one of 114..126 is divisible by 2,3,5,7, or 11. The two endpoints are prime. The odd-slot LPF word is `[5,3,7,11,3,5]`; the first complete prime cutoff is 11 and the 2310-wheel interior survivor count is zero.')
    add('')
    add('| j | x=113+2j | First owner | Indexed (P,SQ,C,shared) |')
    add('|---:|---:|---:|---|')
    for x in focus['113']['odd_slots']:
        add(f"| {x['j']} | {x['x']} | {x['LPF']} | {tuple(x['RSC'])} |")
    add('')
    add('## 4. Modulo-210 phase lock: both gaps of 34')
    add('')
    add('The translation is `8467-1327=7140=34*210`. Hence corresponding residues mod 3, 5 and 7 agree at every offset. Both stage-210 retained step words are `[4,2,6,4,6,8,4]` and sum to 34. After removing six remaining interior wheel survivors, seven steps coalesce into one step 34.')
    add('')
    add('| q row | 1327..1361 zero slots j | 8467..8501 zero slots j |')
    add('|---:|---|---|')
    for q in (3,5,7,11,13,17,19,23,29,31,37,43,61):
        l=focus['1327']['rows'].get(str(q),[])
        r=focus['8467']['rows'].get(str(q),[])
        if l or r:add(f'| {q} | {l} | {r} |')
    add('')
    add('The LPF words agree at 11/16 slots, RSC indexes at 9/16, and pseudo-square rank-B at 14/16. In the common q=3 row, 1329=3*443 while 8469=3^2*941; in q=7, 1337=7*191 while 8477=7^2*173. The depth-2 quotient-residue flag distinguishes them.')
    add('')
    add('## 5. Same gap length from genuinely different low-phase configurations')
    add('')
    add('The 36-gaps 9551..9587, 12853..12889 and 14107..14143 have different mod-210 phases and different owner/species depths. For q=3 the first interval strikes slots [2,5,8,11,14,17], whereas the latter two strike [1,4,7,10,13,16]. Their gap lengths are equal because the union of all prime-factor rows still covers all 17 odd interior slots.')
    add('')
    add('## 6. Selected exact event diagnostics')
    add('')
    add('| Gap | Prime interval | New/repeat | Odd slots | Distinct LPF owners | Complete cutoff q | After 210: survivors | After 2310 | SQ / C populations |')
    add('|---:|---|---|---:|---:|---:|---:|---:|---|')
    for e in ev:
        if e['left_prime'] not in (113,293,317,887,1129,1327,8467,9551,12853,14107,15683,19609,25471,1357201,1561919): continue
        s=e['wheel_stages']
        add(f"| {e['prime_step']} | {fmt(e['left_prime'])}–{fmt(e['right_prime'])} | {e['type']} | {e['odd_interior_count']} | {e['owner_prime_count']} | {e['least_complete_prime_cutoff']} | {s[3]['interior_survivors']} | {s[4]['interior_survivors']} | {e['square_source_population']} / {e['cube_source_population']} |")
    add('')
    add('## 7. Phase recurrence over all 21 repeated-record events')
    add('')
    add('| Matched wheel or prime phase | Repeated events sharing the original phase |')
    add('|---|---:|')
    for w in (6,5,7,30,210,2310):add(f"| {w} | {d['repeat_phase_counts'][str(w)]} / 21 |")
    add('')
    add('Exactly one first-to-repeat comparison matches modulo 210: the two gap-34 intervals. Five share modulo 30. Thirteen share modulo 6. All stages are exact arithmetic phase comparisons, not null-model significance tests.')
    add('')
    add('## 8. Research interpretation and formalization targets')
    add('')
    add('1. **Full-modulus diagonal theorem:** `t|n!`, and `LPF(n!+t)=LPF(t)` on `2<=t<=n`. Maintain distinct Full vs Prime Modular Signature conventions.')
    add('2. **Prime-zero rail lemma:** for odd q, `q | (a+2j)` iff `j ≡ -a*(2^-1) mod q`. Product/CRT creates a periodic joint mask.')
    add('3. **Complete owner-cover theorem:** for consecutive primes `a<b`, every odd interior slot has exactly one LPF owner and `sum_q owner_card(q)=K`. A finite cutoff q suffices iff it is at least the maximum actual LPF owner.')
    add('4. **Grid-depth/RSC bridge:** `q^2|X` iff the first two radix-q grid digits vanish, similarly q^3; index RSC exponents from this depth.')
    add('5. **Wheel-word translation lemma:** starts differing by a multiple of W yield the same mod-W residue and step masks at matching offsets.')
    add('6. **Burau timing/coalescence:** after a wheel stage, each removed survivor merges adjacent steps; preserve total span, update energy by `2ab`. Do not identify this coalescence energy with signed braid-crossing energy.')
    add('7. **Gap prediction distinction:** a CRT covering of a finite interval ensures composite interiors; prime endpoints are a separate arithmetic condition. A record gap requires comparison against all preceding consecutive-prime gaps.')
    add('')
    add('## 9. Complete event table')
    add('')
    add('| Event | Gap | Prime interval | Type | K | Max LPF | LPF source count | 210 survivor slots | SQ | C |')
    add('|---:|---:|---|---|---:|---:|---:|---:|---:|---:|')
    for e in ev:
        add(f"| {e['event']} | {e['prime_step']} | {fmt(e['left_prime'])}–{fmt(e['right_prime'])} | {e['type']} | {e['odd_interior_count']} | {e['least_complete_prime_cutoff'] or '—'} | {e['owner_prime_count']} | {e['wheel_stages'][3]['interior_survivors']} | {e['square_source_population']} | {e['cube_source_population']} |")
    add('')
    add('**Sources:** local crosswalk JSON; project notes `ModuloPromptsv2.txt`, `FactorialLighthouse.txt` and `5UP_NewKernel_Species_Catalan_Placement_Burau_TDM_Review_2026-11-05.md`; OEIS A049300 and A048669 for primorial-wheel / Jacobsthal context.')
    return '\n'.join(lines)+'\n'


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--source',type=Path,default=Path(__file__).parent/'5UP_Prime_Record_Gap_ExactSpecies_71_Events_2026-11-05.json')
    ap.add_argument('--out-dir',type=Path,default=Path(__file__).parent)
    args=ap.parse_args();args.out_dir.mkdir(parents=True,exist_ok=True)
    result=build(args.source)
    base='5UP_Grid_Sequential_NonSequential_Gap_Crosswalk_2026-11-05'
    out_json=args.out_dir/(base+'.json');out_md=args.out_dir/(base+'.md')
    out_json.write_text(json.dumps(result,indent=2)+'\n')
    out_md.write_text(make_markdown(result))
    print('created:',out_md,'bytes',out_md.stat().st_size)
    print('created:',out_json,'bytes',out_json.stat().st_size)
    print('events:',len(result['prime_record_events']),'repeats:',len(result['repeat_phase_comparisons']),'phase counts:',result['repeat_phase_counts'])

if __name__=='__main__':main()
