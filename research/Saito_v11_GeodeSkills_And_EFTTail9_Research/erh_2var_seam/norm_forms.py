"""Two-variable norm ellipses, unique prime values, and directed harmonic mass."""
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
import json,subprocess,sys,tempfile
from discrete import character,locate,prime_source_list

HERE=Path(__file__).resolve().parent
S=1<<54
FLOORS=(F(87165,2000000),F(36671,1000000))

def forms(D):
    assert D%4==3 and all(D%(p*p) for p in prime_source_list(isqrt(D)))
    all_forms=[]
    for a in range(1,isqrt(D//3)+1):
        for b in range(-a,a+1):
            if (b*b+D)%(4*a):continue
            c=(b*b+D)//(4*a)
            if a>c or ((abs(b)==a or a==c) and b<0):continue
            all_forms.append((a,b,c))
    folded=[f for f in all_forms if f[1]>=0]
    assert folded and folded[0]==(1,1,(D+1)//4)
    return all_forms,folded

def interval(count,ticks):return [str(F(ticks,S)),str(F(ticks+count,S))]

def analyze(D,upper,label,exe):
    all_forms,folded=forms(D)
    request=[f'{D} {upper} {len(folded)}']+[' '.join(map(str,f)) for f in folded]+[str(character(r,D)) for r in range(D)]
    raw=subprocess.check_output([str(exe)],input='\n'.join(request),text=True)
    form_rows=[];witnesses=[];rails=[]
    for line in raw.splitlines():
        kind,*parts=line.split();v=list(map(int,parts))
        if kind=='H':d,Y,top,bank,prime_count,tiles,coordinates,missing=v;assert d==D and top==upper
        elif kind=='F':
            fi,geometric,prime_events,distinct_y,max_y,*cells=v
            assert fi==len(form_rows) and len(cells)==8 and distinct_y>1
            count=sum(cells[k] for k in (0,4));ticks=sum(cells[k] for k in (1,5))
            deep_count=sum(cells[k] for k in (2,6));deep_ticks=sum(cells[k] for k in (3,7))
            form_rows.append(dict(evidence_class='complete_census',form=list(folded[fi]),
                                  geometric_events=geometric,prime_representation_events=prime_events,
                                  distinct_prime_values=count,harmonic_interval=interval(count,ticks),
                                  y_ge2_unique_primes=deep_count,y_ge2_harmonic_interval=interval(deep_count,deep_ticks),
                                  distinct_y_with_prime_value=distinct_y,max_prime_y=max_y,chiral_cells=cells))
        elif kind=='W':
            fi,ch,p,x,y,p2,x2,y2=v;a,b,c=folded[fi]
            for pp,xx,yy in ((p,x,y),(p2,x2,y2)):
                assert a*xx*xx+b*xx*yy+c*yy*yy==pp and D*D<pp<=upper
                assert xx!=0 and yy!=0 and character(pp,D)==1
                locate(pp,D,30*D)
            assert y2>=2
            witnesses.append(v)
        elif kind=='S':rails.append(v)
    assert len(form_rows)==len(folded) and len(rails)==2 and missing==0
    assert isqrt(upper)<=bank and prime_count>0
    total_count=sum(v[1] for v in rails);total_ticks=sum(v[2] for v in rails)
    deep_count=sum(v[3] for v in rails);deep_ticks=sum(v[4] for v in rails)
    assert total_count==sum(v[5] for v in rails) and total_ticks==sum(v[6] for v in rails)
    assert total_count==sum(f['distinct_prime_values'] for f in form_rows)
    assert deep_count==sum(f['y_ge2_unique_primes'] for f in form_rows)
    octants=[]
    for w in witnesses[:2]:
        p=w[2];lifts=[]
        for h in (-1,1):
            for l in (-1,1):
                for b in (-1,1):lifts.append([h,l,b,*locate(h*l*b*p,D,30*D)])
        octants.append(dict(prime=p,chiral=w[1],lifts=lifts))
    lower=D*D+1;length=upper-lower+1;A=30*D
    return dict(evidence_class='complete_census',D=D,window_policy=label,physical_interval=[lower,upper],
                rough_head=D*D,upper_below_D4=upper<=D**4,axis='physical_m',
                phase_anchored=dict(lo=lower,lo_mod_A=lower%A,A=A,full_periods=length//A,sliver_width=length%A),
                max_target=upper,prime_bank_max=bank,carrier_count=prime_count,physical_tiles=tiles,coordinate_checks=coordinates,
                required_prime_root=isqrt(upper),actual_max_source_prime=bank,prime_bank_coverage_endpoint=bank,
                reduced_form_count=len(all_forms),full_reduced_catalog=[list(f) for f in all_forms],
                inverse_pairs_folded=True,inverse_folded_classes_disjoint_on_census=True,
                forms=form_rows,physical_witnesses=witnesses,physical_octants=octants,chiral_union=rails,
                unique_split_primes=total_count,H_seam_interval=interval(total_count,total_ticks),
                y_ge2_unique_primes=deep_count,H_y_ge2_interval=interval(deep_count,deep_ticks),
                principal_H_interval=form_rows[0]['harmonic_interval'],missing_split_primes=missing,
                compared_floors=[str(t) for t in FLOORS],
                union_exceeds_floors=[F(total_ticks,S)>t for t in FLOORS],
                y_ge2_exceeds_floors=[F(deep_ticks,S)>t for t in FLOORS],
                principal_exceeds_floors=[F(form_rows[0]['harmonic_interval'][0])>t for t in FLOORS],
                uniform_positive_harmonic_mass_proved=False)

def generate():
    rows=[]
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'norm';subprocess.run(['c++','-std=c++17','-O3',str(HERE/'norm_forms.cpp'),'-o',str(exe)],check=True)
        for D in (163,427,643,1007,1483,2683,4027,5923):
            rows.append(analyze(D,D*D*isqrt(D),'D2_floor_sqrtD',exe))
            print('Two-variable norm ellipse',D,rows[-1]['H_seam_interval'],flush=True)
        rows.append(analyze(643,643**3,'D3',exe))
        print('Deeper two-variable norm ellipse643',rows[-1]['H_seam_interval'],flush=True)
    return dict(evidence_class='complete_census',dyadic_unit=S,rows=rows,
                two_independent_integer_coordinates=True,prime_values_deduplicated=True,
                no_uniform_Omega_one_claim=True)

if __name__=='__main__':
    r=generate();p=HERE/'norm_receipt.json'
    if '--write' in sys.argv:p.write_text(json.dumps(r,separators=(',',':'))+'\n')
    else:assert r==json.loads(p.read_text())
