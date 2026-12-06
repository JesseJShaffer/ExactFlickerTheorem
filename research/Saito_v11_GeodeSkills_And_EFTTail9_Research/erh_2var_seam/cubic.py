"""Directed integer mass census on the exact distinct P-2 oriented carrier."""
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
import json,subprocess,sys,tempfile
from discrete import character,locate

HERE=Path(__file__).resolve().parent
S=1<<54
DISPLAY=10**14
def interval(a,b):
    return [a.numerator*DISPLAY//a.denominator,-(-b.numerator*DISPLAY//b.denominator)]

def analyze(d,exe,entire=False):
    end=128*d*d
    request=[f'{d} {int(entire)} {end}']
    request.extend(f'{character(r,d)} {int(character(r*r-1,d)>=0)}' for r in range(d))
    raw=subprocess.check_output([str(exe)],input='\n'.join(request),text=True)
    cells=[];witnesses=[];prime_classes=[]
    for line in raw.splitlines():
        typ,*fields=line.split();a=list(map(int,fields))
        if typ=='H':dd,full,top,bank,count,frames=a;assert dd==d and bool(full)==entire
        elif typ=='P':assert a[0]==len(cells);cells.append(a[1:])
        elif typ=='A':prime_classes.append(a)
        elif typ=='W':
            key,p,q=a;assert d*d<p<q and p*q<=d**6
            lifts=[]
            for h in (-1,1):
                for l in (-1,1):
                    for b in (-1,1):lifts.append([h,l,b,*locate(h*l*b*p*q,p,30*d)])
            witnesses.append([key,p,q,lifts])
    assert len(cells)==16 and len(witnesses)==16
    assert isqrt(top)<=bank and count>0
    def mass(sign,index):
        off=2 if sign==1 else 0
        return F(sum(cells[4*j+k][index] for j in range(off,off+2) for k in range(off,off+2)),S*S)
    p0,p1=mass(1,1),mass(1,2);i0,i1=mass(-1,1),mass(-1,2)
    raw_hits=sum(a[0] for a in cells)
    same_count=sum(cells[4*j+k][0] for j in range(4) for k in range(4) if j//2==k//2)
    split_count=sum(a[1] for a in prime_classes if a[0]>=2)
    split_ticks=sum(a[2] for a in prime_classes if a[0]>=2)
    return dict(D=d,evidence_class='complete_census',census_scope='full_oriented_cubic_carrier' if entire else 'explicit_128D2_factor_prefix',
                full_pair_census=entire,full_carrier_covered=entire,physical_product_cap=d**6,
                factor_prefix=top,max_target=top,prime_bank_max=bank,carrier_count=count,
                required_prime_root=isqrt(top),actual_max_source_prime=bank,prime_bank_coverage_endpoint=bank,
                source_frames=frames,axis='physical_m',peeled_stride=7,rank_upper_bound=1,
                first_owner_split=dict(scope='enumerated_distinct_prime_pairs',raw_hits=raw_hits,
                                      earlier_owner=0,LPF_eq_q_composite_cofactor=0,LPF_eq_q_prime_cofactor=raw_hits),
                split_mass_ticks=interval(p0,p1),inert_mass_ticks=interval(i0,i1),
                ratio_ticks=interval((p0-i1)/(p0+i1),(p1-i0)/(p1+i0)),
                same_character_pairs=same_count,chiral_cells=cells,prime_classes=prime_classes,physical_octants=witnesses,
                norm_union_from_complete_split_bank=dict(evidence_class='complete_census',
                    physical_interval=[d*d+1,top],unique_split_primes=split_count,
                    harmonic_interval=[str(F(split_ticks,S)),str(F(split_ticks+split_count,S))],
                    coverage='exact_reduced_form_union_identity',coordinates_individually_enumerated=False,
                    complete_split_prime_bank=True,uniform_Omega_one_claim=False))

def generate():
    rows=[]
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'cubic'
        subprocess.run(['c++','-std=c++17','-O3',str(HERE/'cubic_sweep.cpp'),'-o',str(exe)],check=True)
        for d in (643,):
            row=analyze(d,exe,True);rows.append(row)
            if '--write' in sys.argv:
                (HERE/'cubic_progress.json').write_text(json.dumps(rows,separators=(',',':'))+'\n')
            print('Finished cubic carrier',d,'prime addresses',row['carrier_count'],'full',row['full_pair_census'],flush=True)
    return dict(evidence_class='complete_census',dyadic_scale=S,display_ticks=DISPLAY,
                census_counts_only_no_uniform_orientation_claim=True,rows=rows)

if __name__=='__main__':
    result=generate();dest=HERE/'cubic_receipt.json'
    if '--write' in sys.argv:
        dest.write_text(json.dumps(result,separators=(',',':'))+'\n')
        (HERE/'cubic_progress.json').unlink(missing_ok=True)
    else:assert result==json.loads(dest.read_text())
