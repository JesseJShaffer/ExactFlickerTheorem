"""Seal exact supported Wick and universal-Geode prices. No target-address labels."""
import concurrent.futures
import json
import os
from fractions import Fraction
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
NATIVE = ['uniform', 'tent_times_N', 'quadratic']
CAT = ['catalan', 'quadratic_catalan', 'unit_lane']

def dump(path, obj):
    path.write_text(json.dumps(obj, sort_keys=True, separators=(',', ':')) + '\n')

def parse(line):
    prefix, *raw = line.split()
    assert prefix == 'row'
    n,m,w,b,r,z,tip,h,scale,*v=map(int,raw)
    assert len(v)==57
    shapes={}
    for j,name in enumerate(NATIVE if b==1 else CAT):
        lo,up,tree,*t=v[11*j:11*j+11]
        total, *p=v[33+8*j:33+8*j+8]
        assert sum(t[5:])==up and sum(p[4:])==total and up<=total
        weights_max = (1,n*(h//2),(h//2)*((h+1)//2)) if b==1 else (
            Fraction(scale,(n*n+1)**2), Fraction(scale*(h//2)*((h+1)//2),(n*n+1)**2),1)
        inv_scale = 1 if b==1 or j==2 else scale
        surplus=lo-up
        count=max(0,-(-Fraction(surplus)//weights_max[j]))
        cat_lb=None
        if b!=1 and count:
            cat_lb=Fraction(count,(n*n+h)**2)
            if j==0:cat_lb=max(cat_lb,Fraction(surplus,scale))
            if j==1:cat_lb=max(cat_lb,Fraction(surplus,scale*((h//2)*((h+1)//2))))
        shapes[name]={'L_wick':lo,'U_owner':up,'U_pure_geode':total,
           'surplus':surplus,'Wick_terminal':tree,'positive_count':count,
           'Catalan_mass_floor':str(cat_lb or 0),'tick_denominator':inv_scale,
           'owner_winners_Buchstab_wheel_U2_U4_U6':t[:5],'owner_bands':t[5:],
           'pure_winners_wheel_U2_U4_U6':p[:4],'pure_bands':p[4:]}
    return {'N':n,'M':m,'W':w,'lane_modulus':b,'lane_residue':r%b,
            'H':h,'max_period':h//b*b,'track':'strict_raw','z_requested':z,
            'prefix_through':tip,'shapes':shapes}

def atlas(exe, job):
    n,w,mode,z=job
    end=1 if z else -max(80, n//12+100)
    result=subprocess.run([exe,str(n),str(w),str(mode),'1',str(end),str(z),'0'],stdout=subprocess.PIPE,check=True,text=True)
    rows=[parse(line) for line in result.stdout.splitlines()]
    first={nm:next((r['M'] for r in rows if r['shapes'][nm]['surplus']>0),None)
           for nm in rows[0]['shapes']}
    if not z:assert all(first.values()),(job,first,len(rows))
    return {'N':n,'W':w,'mode':['unweighted','odd','plus','minus'][mode],
            'specific_cutoff':z,'first_positive_M':first,'rows':rows}

def main(out):
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'chain'
        subprocess.run(['g++','-O3','-std=c++17',str(HERE/'chain.cpp'),'-o',str(exe)],check=True)
        native=[(n,w,0,0) for n in (32768,16384,8192,4096,2048,1024) for w in (1,6)]
        weighted=[(n,1,1,0) for n in (8192,4096,2048,1024)]
        lanes=[(n,1,mode,0) for n in (4096,2048,1024,512) for mode in (2,3)]
        meter=[(262144,1,mode,z) for z in (6546,6550) for mode in (0,1,2,3)]
        jobs=native+weighted+lanes+meter
        with concurrent.futures.ThreadPoolExecutor(2) as pool:
            values=dict(zip(jobs,pool.map(lambda j:atlas(exe,j),jobs)))
        common={'target_label_queries':0,'evidence_class':'PROSPECTIVE_SEALED',
                'square_cutoff':'N+M-1; every interior square excised','K':9,
                'weight_scale':'unsigned and quadratic Catalan S=N^4*65536; signed source coefficients use outward pointwise rounding',
                'owner_pricing':'minimum of K9 negative debit and independently valid even Geodes / exact quotient wheels; both upper bounds retained',
                'bands':'p<=H/30; H/30<p<=H/6; H/6<p, all at most square cutoff',
                'period':'Every queried progression has period <=H. max_period is an upper bound. B=2/4 explicitly included for unsigned/chiral weights.',
                'tie_order':'K9 debit, exact wheel, U2/U4/U6; latter ties by increasing menu order'}
        dump(out/'F5.json',dict(common,unweighted=[values[j] for j in native],catalan=[values[j] for j in weighted]))
        dump(out/'F6.json',dict(common,chiral=[values[j] for j in lanes],meter=[values[j] for j in meter]))
if __name__=='__main__':
    main(Path(sys.argv[1]))
