"""Matched-population sliver errors on the physical shell and each reciprocal window."""
from fractions import Fraction as F
from pathlib import Path
from math import isqrt
import sys,subprocess,tempfile,json
from prices import bit_table,BITS,W
HERE=Path(__file__).resolve().parent
def generate():
    args=[(n,isqrt(isqrt(isqrt(n**9))),w,v) for n,w,v in ((1000000,210,2310),(1000001,210,2310),(6000000,2310,30030),(6000001,2310,30030))]
    data=' '.join(map(str,bit_table()))+'\n'+'\n'.join(' '.join(map(str,t)) for t in args)
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'tiles';subprocess.run(['c++','-O3','-std=c++17',str(HERE/'tiles.cpp'),'-o',str(exe)],check=True)
        lines=subprocess.check_output([str(exe)],input=data,text=True).splitlines()
        subprocess.run(['c++','-O3','-std=c++17',str(HERE/'alias.cpp'),'-o',str(exe)],check=True)
        alias_input=''.join(f'{n} {w} {v} {z}\n' for n,z,w,v in args)
        diagnostic=[list(map(int,line.split())) for line in subprocess.check_output([str(exe)],input=alias_input,text=True).splitlines()]
    shells=[];out=None;bykey={}
    for line in lines:
        if line.startswith('M'):
            n,w,v,z,count,j1,rest=map(int,line.split()[1:])
            out=dict(evidence_class='complete_census',N=n,W=w,W_next=v,threshold=z,carrier_count=count,j1=j1,no_late=rest,rows=[],slivers=[])
            assert n*n>v**3 and isqrt(n*n+2*n)<=n and count>0;shells.append(out)
        else:out['rows'].append(list(map(int,line.split())))
    for block in shells:
        n,w,v=(block[k] for k in ('N','W','W_next'));rows=block['rows'];sums={}
        for axis in (0,1):
            for k in (0,1):
                for cutoff in (0,1,2,3):
                    a=[t for t in rows if t[:2]==[axis,k] and t[2]>=cutoff]
                    whole=sum(t[-3] for t in a)
                    if not cutoff:assert whole==block['carrier_count']
                    b=[t for t in a if t[6]==0]
                    def price(wt):
                        l=sum(min(wt[t[5]]*t[-2],wt[t[5]]*t[-1]) for t in b)
                        u=sum(max(wt[t[5]]*t[-2],wt[t[5]]*t[-1]) for t in b)
                        return [l,u]
                    native=price(W);joint=price([66*(1 if r%2==0 else -1)+37*W[r] for r in range(6)])
                    item=dict(evidence_class='complete_census',axis=axis,period=w if k==0 else 2*v,j_strictly_above=(1,w,v,2*v)[cutoff],total=whole,
                              lost=sum(t[-3] for t in b),lost_signed_native_unit=sum(t[-3]*W[t[5]] for t in b),
                              lost_native_price_ticks=native,lost_joint_price_ticks_over_103=joint)
                    sums[axis,k,cutoff]=item;block['slivers'].append(item)
        for cut in range(4):
            assert sums[0,0,cut]['total']==sums[1,1,cut]['total']
            for axis in (0,1):assert sums[axis,0,cut]['lost']<=sums[axis,1,cut]['lost']
        bykey[n]=block
    joins=[]
    for n in (1000000,6000000):
        r,s=bykey[n],bykey[n+1];dd=[]
        for a,b in zip(r['slivers'],s['slivers']):
            lo,hi=a['lost_native_price_ticks'];l,h=b['lost_native_price_ticks']
            dd.append([a['axis'],a['period'],a['j_strictly_above'],b['lost']-a['lost'],l-hi,h-lo])
        joins.append(dd)
    return dict(evidence_class='complete_census',unit_density_discrepancy_rows=diagnostic,price_ticks_per_bit=BITS,shells=shells,adjacent_shell_sliver_differences=joins)
if __name__=='__main__':
    r=generate();p=HERE/'receipt.json'
    if '--write' in sys.argv:p.write_text(json.dumps(r,separators=(',',':'))+'\n')
    else:assert r==json.loads(p.read_text())
    print('Two wheel handoffs, four complete shells and adjacent joins on physical and reciprocal axes.')
