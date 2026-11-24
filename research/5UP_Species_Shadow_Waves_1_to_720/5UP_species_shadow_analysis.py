from pathlib import Path
from collections import Counter, defaultdict
from itertools import groupby
import csv, json, math, statistics

root=Path('/mnt/data/5UP_Species_Shadow_Waves_1_to_720')
root.mkdir(parents=True,exist_ok=True)

def factors(n):
    if n<2:return []
    out=[]; t=n
    for p in range(2,math.isqrt(t)+1):
        if t%p==0:
            e=0
            while t%p==0: e+=1;t//=p
            out.append((p,e))
    if t>1:out.append((t,1))
    assert math.prod(p**e for p,e in out)==n
    return out

def cat(n):
    fac=factors(n)
    if n==1:return 'ONE'
    if len(fac)==1 and fac[0][1]==1:return 'P-A'
    if len(fac)==1:
        e=fac[0][1]
        return {2:'SQ-A(p²)',3:'C-A(p³)'}.get(e,'PRIME_POWER(p^'+str(e)+')')
    if len(fac)==2 and all(e==1 for p,e in fac):return 'P-2_distinct'
    if all(e==1 for p,e in fac):return 'P-'+str(len(fac))+'_squarefree'
    return 'P-'+str(len(fac))+'_mixed_power'

def fmt(n):
    fac=factors(n)
    if not fac:return '1'
    return '*'.join(str(p)+(('^'+str(e)) if e>1 else '') for p,e in fac)

def label(n):
    c=cat(n)
    if c=='P-A':return 'P'
    if c=='ONE':return '·'
    if c=='SQ-A(p²)':return 'S2'
    if c=='C-A(p³)':return 'C3'
    if c.startswith('PRIME_POWER'):return 'P'+str(factors(n)[0][1])
    if c=='P-2_distinct':return 'P2'
    if c.startswith('P-3'):return 'P3' if 'squarefree' in c else 'M3'
    if 'mixed' in c:return 'MX'+str(len(factors(n)))
    return 'P'+str(len(factors(n)))

def ids(n):
    return set(p for p,e in factors(n)) if cat(n) not in ('P-A','ONE') else set()

def data(n):
    fac=factors(n)
    return dict(n=n,bit=int(cat(n)=='P-A'),species=cat(n),short=label(n),factorization=fmt(n),lp=factors(n)[0][0] if cat(n) not in ('ONE','P-A') else '',gp=fac[-1][0] if cat(n) not in ('ONE','P-A') else '',contributors=len(fac),omega=sum(e for p,e in fac),powers=';'.join(f'{p}^{e}' for p,e in fac),proper_square_guard_strikes=sum(p*p<=n for p,e in fac if n!=p),collision_excess=max(0,sum(p*p<=n for p,e in fac if n!=p)-1))

W=[]; detail=[]; trans=[]; rows24=[]
for i in range(120):
    start=6*i+1;a=start;b=start+4
    l,r=data(a),data(b)
    wave=''.join('1' if cat(n)=='P-A' else '0' for n in range(start,start+6))
    assert (wave=='011010' if i==0 else wave in ('100010','100000','000010','000000'))
    status=''.join('P' if v['bit'] else ('_' if v['species']=='ONE' else 'C') for v in (l,r))
    W.append(dict(wave=i+1,start=start,end=start+5,bitmap_6=wave,rail_status=status,left_n=a,left_bit=l['bit'],left_species=l['species'],left_code=l['short'],left_factor=l['factorization'],left_lpf=l['lp'],left_gpf=l['gp'],left_omega=l['omega'],left_distinct=l['contributors'],left_guarded_strikes=l['proper_square_guard_strikes'],left_collision_excess=l['collision_excess'],right_n=b,right_bit=r['bit'],right_species=r['species'],right_code=r['short'],right_factor=r['factorization'],right_lpf=r['lp'],right_gpf=r['gp'],right_omega=r['omega'],right_distinct=r['contributors'],right_guarded_strikes=r['proper_square_guard_strikes'],right_collision_excess=r['collision_excess'],all_shadow=(status=='CC'),prime_count=l['bit']+r['bit']+int(i==0 and 2 in range(start,start+6))+int(i==0 and 3 in range(start,start+6)),same_owner_overlap=','.join(map(str,ids(a)&ids(b)))))
    for rail,d in (('1_mod_6',l),('5_mod_6',r)):
        detail.append(dict(wave=i+1,range=f'{start}-{start+5}',rail=rail,**d))
    if i:
        prev=W[-2]
        trans.append(dict(from_wave=i,to_wave=i+1,from_status=prev['rail_status'],to_status=status,from_bitmap=prev['bitmap_6'],to_bitmap=wave,left_transition=prev['left_species']+' -> '+l['species'],right_transition=prev['right_species']+' -> '+r['species'],left_prime_change=l['bit']-prev['left_bit'],right_prime_change=r['bit']-prev['right_bit'],left_same_prime_owner=(set(p for p,e in factors(prev['left_n'])) & set(p for p,e in factors(a))),right_same_prime_owner=(set(p for p,e in factors(prev['right_n'])) & set(p for p,e in factors(b))),both_shadow_before_and_after=(prev['all_shadow'] and status=='CC')))

assert sum(w['prime_count'] for w in W)==128
assert sum(w['prime_count'] for w in W[1:])==125
assert all(not w['same_owner_overlap'] for w in W)
assert all(not t['left_same_prime_owner'] and not t['right_same_prime_owner'] for t in trans)

for z in range(30):
    sub=W[z*4:(z+1)*4]
    n0=24*z+1
    c=Counter(x['rail_status'] for x in sub)
    r_squares=[]; r_cubes=[]
    for w in sub:
        for n in (w['left_n'],w['right_n']):
            if cat(n)=='SQ-A(p²)':r_squares.append(n)
            if cat(n)=='C-A(p³)':r_cubes.append(n)
    rows24.append(dict(row=z+1,start=n0,end=n0+23,bitmap_24=' '.join(w['bitmap_6'] for w in sub),species_rail_pairs=' | '.join(w['left_code']+'/'+w['right_code'] for w in sub),prime_count=sum(w['prime_count'] for w in sub),dark_waves=c['CC'],both_prime_waves=c['PP'],left_only_waves=c['PC'],right_only_waves=c['CP'],squares=','.join(map(str,r_squares)),cubes=','.join(map(str,r_cubes))))

# independent explicit bit check against previously generated 24-row bitmap
source=Path('/mnt/data/5UP_Prime_Bitmap_1_to_720_24_Number_Rows.csv')
with source.open() as f: old=list(csv.DictReader(f))
assert len(old)==30
for a,b in zip(old,rows24):
    assert int(a['start'])==b['start']
    assert a['bitmap_24']==b['bitmap_24'],(a['start'],a['bitmap_24'],b['bitmap_24'])
    assert int(a['prime_count'])==b['prime_count']

comps=[d for d in detail if d['species'] not in ('P-A','ONE')]
species_counts=Counter(d['species'] for d in comps)
status=Counter(w['rail_status'] for w in W)
cc=[w for w in W if w['all_shadow']]
transitions=Counter((x['from_status'],x['to_status']) for x in trans)
owner_pairs=Counter(tuple(sorted((int(w['left_lpf']),int(w['right_lpf'])))) for w in cc)
powdark=[w for w in cc if 'SQ-A' in (w['left_species'],w['right_species']) or 'C-A' in (w['left_species'],w['right_species']) or w['left_species'].startswith('PRIME_POWER') or w['right_species'].startswith('PRIME_POWER')]

def dump(path,arr):
    if not arr:return
    with (root/path).open('w',newline='',encoding='utf8') as f:
        writer=csv.DictWriter(f,fieldnames=list(arr[0]));writer.writeheader()
        for r in arr:
            writer.writerow({k:(','.join(map(str,v)) if isinstance(v,set) else v) for k,v in r.items()})

dump('all_120_six_slot_waves_species_and_owners.csv',W)
dump('all_240_rail_positions_exact_factors.csv',detail)
dump('all_complete_shadow_waves.csv',cc)
dump('all_119_consecutive_wave_transitions.csv',trans)
dump('all_30_twentyfour_slot_rows_species.csv',rows24)
summary=dict(primes_total=sum(w['prime_count'] for w in W),prime_rails_high=126,rail_composites=len(comps),species_counts=dict(species_counts),status_counts=dict(status),complete_shadow_waves=len(cc),squares=[d['n'] for d in comps if d['species']=='SQ-A(p²)'],cubes=[d['n'] for d in comps if d['species']=='C-A(p³)'],other_prime_powers=[d['n'] for d in comps if d['species'].startswith('PRIME_POWER')],cc_with_powers=len(powdark),cc_guarded_strike_patterns={str(k):v for k,v in Counter((w['left_guarded_strikes'],w['right_guarded_strikes']) for w in cc).items()},cc_owner_pairs={str(k):v for k,v in owner_pairs.items()},transition_counts={str(k):v for k,v in transitions.items()})
(root/'computed_summary.json').write_text(json.dumps(summary,indent=2),encoding='utf8')

print('SUMMARY')
print(json.dumps({k:v for k,v in summary.items() if k not in ('cc_owner_pairs','transition_counts','all_shadow_sequences')},indent=2))
print('CC WAVE FACTORISATIONS:')
for w in cc:print(f"wave {w['wave']:3} {w['start']:3}-{w['end']:3}   {w['left_n']}={w['left_factor']} [{w['left_code']}]   {w['right_n']}={w['right_factor']} [{w['right_code']}]")
print('CC guarded strike patterns:',Counter((w['left_guarded_strikes'],w['right_guarded_strikes']) for w in cc))
print('Transitions:')
print(transitions)
print('Files:',*[str(x) for x in root.iterdir()],sep='\n')
