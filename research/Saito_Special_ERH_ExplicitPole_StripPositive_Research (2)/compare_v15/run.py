"""Compare original pole-killed certificates and the new finite-prefix bounds."""
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile
from fractions import Fraction as F
from hashlib import sha256
import json,sys,csv,io
from mpmath import iv
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
sys.path.insert(0,str(ROOT/'pole_engine'))
from optimize import Context,number,box,exact_end
GRID=(163,427,643,1007,1187,1307,1451,1619,1723)
CS=tuple(map(F,('1/8','1/4','1/2','3/4','1','3/2','2')))
def legacy():
    path=HERE/'v14_native_receipt.json'
    assert sha256(path.read_bytes()).hexdigest()=='2d6e6ed0a9ecbd6379b03299d32d89e7ef4cd97758b82f1d42a5b45fe4f03c46'
    earlier=json.loads(path.read_bytes())
    with ZipFile(ROOT/'mission/Saito_ERH_Special_Companion_Bundle.zip') as z, TemporaryDirectory() as tmp:
        later=json.loads(z.read('v15_weil_cross/receipt.json'))
        p=Path(tmp)/'interval_pencil.py'
        p.write_bytes(z.read('v15_weil_cross/interval_pencil.py'))
        sys.path.insert(0,tmp)
        from interval_pencil import add,rayleigh,sector
        out={}
        for r in later['rows']:
            for q in r['charged']:
                out[r['D'],F(q['c'])]=('v15 archived',q['minimum'])
        for r in earlier['rows'][:3]:
            d=r['D']; s=earlier['matrix_denominator']
            old={F(q['c']):q['minimum'] for q in r['real_pair_tests']}
            f=r['single_packet_channel_forms']['quadratic']
            for c in CS:
                logd=iv.ln(d);h=logd/36;x=number(F(1,2))-number(c)/logd;t=h*x/2
                g=h*(x*x-number(F(1,4)))*((iv.exp(t)-iv.exp(-t))/(2*t))**4*(iv.exp(45*h*x)+iv.exp(-45*h*x))
                lags=[box(g*g*(iv.exp(j*h*x)+iv.exp(-j*h*x)),s) for j in range(15)]
                m=add(f['W'],lags,-1)
                rows=[rayleigh(sector(m,k),sector(f['D0'],k),bits=24) for k in (True,False)]
                q=[min(w[j] for w in rows) for j in range(2)]
                if c in old:assert q==old[c],(d,c,q,old[c])
                assert (q[0]>0) or (q[1]<0)
                out[d,c]=('v14 archived' if c in old else 'v14 lags repriced',q)
        return out

def main():
    old=legacy()
    base=json.loads((ROOT/'pole_engine/operators.json').read_bytes())
    idx={(r['D'],r['theta2']):r for r in base['rows']}
    rows=[]
    for d in GRID:
        for h in (4,6):
            ctx=Context(d,h)
            opts={}
            for fam in ('K1','K2','K3'):
                if (d,h) in idx:
                    q=idx[d,h][fam]['pair'];s,m=F(q['sigma']),q['mix']
                else:
                    s,m=ctx.propose(fam)
                opts[fam]=(s,m)
            for c in CS:
                b=1-number(c)/ctx.logD
                orig,interval=old[d,c]
                row=dict(D=d,theta2=h,X=d**(h//2),c=str(c),legacy_source=orig,legacy_minimum_times_2p24=interval,
                         pole_killed_conditional_crossing=bool(interval[1]<0),explicit={})
                for fam,(s,m) in opts.items():
                    gap=ctx.target(s,b,m,2)-ctx.detail(s,m)
                    row['explicit'][fam]=dict(sigma=str(s),mix=str(m),gap_times_1e12=box(gap,10**12),
                                               pair_excluded=bool(gap.a>0))
                rows.append(row)
    (HERE/'comparison.json').write_text(json.dumps(dict(evidence_class='CERTIFIED_FINITE',rows=rows),sort_keys=True,separators=(',',':'))+'\n')
    out=io.StringIO(newline='');w=csv.writer(out,lineterminator='\n')
    w.writerow(['D','X','c','legacy_source','legacy_lo_times_2pow24','legacy_hi_times_2pow24','conditional_crossing','K1_exclusion','K2_exclusion','K3_exclusion'])
    for q in rows:
        w.writerow([q['D'],q['X'],q['c'],q['legacy_source'],*q['legacy_minimum_times_2p24'],int(q['pole_killed_conditional_crossing']),*[int(v['pair_excluded']) for v in q['explicit'].values()]])
    (HERE/'comparison.csv').write_text(out.getvalue())

if __name__=='__main__':main()
