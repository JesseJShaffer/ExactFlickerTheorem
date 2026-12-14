"""Joint split-prime product lock, actual nonzero translated rails and proper carry."""
import json,subprocess,tempfile,sys
from pathlib import Path
from fractions import Fraction as F
HERE=Path(__file__).resolve().parent
def contrast(cells):
    (pl,pu),(ml,mu)=cells
    if pl+ml==0:return None
    return [F(pl-mu,pl+mu)*10**9//1,-((-F(pu-ml,pu+ml)*10**9)//1)]
def run():
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'peel'
        subprocess.run(['c++','-std=c++17','-O3',str(HERE/'peel.cpp'),'-o',str(exe)],check=True)
        raw=subprocess.check_output([str(exe)],text=True)
    rows=[]
    for line in raw.splitlines():
        t,*v=line.split();v=list(map(int,v))
        if t=='D':
            D,A,s,ext,bank,np=v;Y=D*D;r=dict(D=D,original=A,peeled=s,extended=ext,small=(s<D),
                prime_count=np,full_carrier=True,prefix_cap_used=False,max_target=2*Y,prime_bank_max=bank,
                full_factor_superwaves=max(0,2*Y//ext-(-(-Y//ext))),bands=[],witnesses=[])
            rows.append(r)
        elif t=='C':
            cut,*cells=v;table=[cells[j:j+3] for j in range(0,len(cells),3)]
            r['bands'].append([cut,table])
        else:
            tag,a,b,T,sh,slot,co,rem=v;x=a*b
            assert x==T*ext+sh*A+slot==a*co+rem and co==b and rem==0
            lifts=[]
            for sa in (-1,1):
                for sb in (-1,1):
                    for sheet in (-1,1):
                        value=sheet*sa*sb*x;tt,rr=divmod(value,A);T2,ss=divmod(tt,s)
                        assert ext*T2+A*ss+rr==value==sheet*(sa*a)*(sb*b)
                        lifts.append([sheet*sa*sb,sa,sb,T2,ss,rr])
            r['witnesses'].append([v,lifts])
    for row in rows:
        slots=len(row['bands'][0][1])//16
        totals=[[sum(b[1][j][i] for b in row['bands']) for i in range(3)] for j in range(slots*16)]
        def select(rs,lane=None):
            sets=[[totals[r*16+q*4+c] for r in rs for c in range(4) if lane is None or lane==c//2] for q in (0,2)]
            masses=[[sum(s[i] for s in group) for i in (1,2)] for group in sets]
            return dict(pairs=sum(s[0] for group in sets for s in group),T_over_C_billionths=contrast(masses))
        row['zero_rail']=select([0]);row['whole']=select(range(slots))
        row['translated_rails']=[select([r]) for r in range(slots)]
        row['whole_chiral']=[select(range(slots),i) for i in range(2)]
        if row['small']:assert row['zero_rail']['pairs']==0
        elif row['zero_rail']['pairs']:assert contrast([[1,1],[0,0]])==row['zero_rail']['T_over_C_billionths']
    for d in set(r['D'] for r in rows):
        a,b=[r for r in rows if r['D']==d];assert a['whole']==b['whole']
    return dict(reciprocal_scale=2**44,encoding='band upper inclusive; j=16*peeled_residue+4*(quadrant Q1..Q4 zero-indexed)+2*lower_chiral+upper_chiral; [n,lo,hi]; large peel residue compresses nonzero',rows=rows)
if __name__=='__main__':
    out=run();dest=HERE/'receipt.json'
    if '--write' in sys.argv:dest.write_text(json.dumps(out,separators=(',',':'))+'\n')
    else:assert out==json.loads(dest.read_text())
    print('Fourteen full triangles and translated split-prime rails replayed.')
