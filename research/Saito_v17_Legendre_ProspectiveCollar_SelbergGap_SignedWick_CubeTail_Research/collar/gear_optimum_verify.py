"""Rebuild directed cap brackets, using stored laws and exhaustive column pricing."""
from gear_optimum import geometry,metrics,dual_bd
from post_budget import *
def run():
    seal();out=[]
    for f in sorted((BASE/'gear_optimum_witnesses').glob('*.json')):
        z=json.loads(f.read_text())
        a,b,keys,g,hs,pr,bl,bh=geometry(z['N'],z['W'],z['universe'],z['parameter'],z['family'])
        m={int(k):j for j,k in enumerate(keys)}
        laws=[{m[int(s)]:Fraction(v) for s,v in z[lab].items()} for lab in ['law_lo','law_hi']]
        (al,ah,c0),(hl,hh,c1)=[metrics(a,b,g,hs,pr,law) for law in laws]
        assert ah<bl<=bh<hl
        ub=max(t+(s-t)*v for t,s in zip(c0,c1) for v in (Fraction(bl-ah,hh-ah),Fraction(bh-al,hl-al)))
        dual=({int(i):int(s) for i,s in z['y_ticks140'].items()},int(z['rho_ticks140']),list(map(int,z['band_ticks140'])))
        lb,_=dual_bd(a,b,g,hs,pr,bl,bh,dual,False);assert lb<=ub
        assert lb*QLOG//1==int(z['lower_ticks66']) and -(-ub*QLOG//1)==int(z['upper_ticks66'])
        out.append({k:z[k] for k in ['N','W','universe','parameter','family','lower_ticks66','upper_ticks66']})
    (BASE/'gear_optimum_results.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print('gear_optimum',len(out),'one_tick',sum(int(o['upper_ticks66'])-int(o['lower_ticks66'])<=1 for o in out))
if __name__=='__main__':run()
