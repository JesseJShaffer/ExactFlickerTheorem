"""Recompute each finite model ceiling with an independent C++128 receiver."""
import argparse,json,subprocess,tempfile
from fractions import Fraction as F
from pathlib import Path
here=Path(__file__).resolve().parent

def run():
    primary=json.loads((here/'ceilings.json').read_text())
    mixes=json.loads((here/'mixing.json').read_text())['mixing']
    keys={}
    for rec in primary['families']+primary['mixtures']:
        n=rec['family'];key=n if n[0].isalpha() else 'mix'+str(int(F(n)*100))
        keys[key]=rec
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'check128'
        subprocess.run(['c++','-O2','-std=c++17',str(here/'ceilings128.cpp'),'-l:libmpfr.so.6','-lgmpxx','-lgmp','-o',str(exe)],check=True)
        input_data=''.join(f"{int(100*F(r['a']))} {r['mu_lower_ticks']}\n" for r in mixes)
        strs=subprocess.check_output([str(exe)],input=input_data,text=True).splitlines()
    out=[]
    for line in strs:
        k,m,c,l,h=line.split()
        l,h=int(l),int(h);primary_floor=keys[k]['average_split' if m=='1' else 'all_split']['central' if c=='1' else 'pair']['integer_floor']
        # Charge the entire secondary interval width away from both floor boundaries.
        assert (l-(h-l))//10**6==(h+(h-l))//10**6==primary_floor,(line,primary_floor)
        out.append(dict(ray=k,supply_multiplicity=int(m),target_multiplicity=int(c),outward_ceiling_times_million=[l,h],charged_floor=primary_floor))
    assert len(out)==48
    return {'precision_bits':128,'secondary_enclosure_full_width_charged':True,'rows':out}
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('output',type=Path,nargs='?',default=here/'ceilings128.json');a=p.parse_args()
    a.output.write_text(json.dumps(run(),sort_keys=True,indent=2)+'\n')
