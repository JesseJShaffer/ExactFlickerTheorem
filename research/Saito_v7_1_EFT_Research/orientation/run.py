import argparse,json,subprocess,tempfile
from fractions import Fraction as F
from pathlib import Path
HERE=Path(__file__).resolve().parent
def build():
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'triangle'
        subprocess.run(['c++','-O3','-std=c++17',str(HERE/'triangle.cpp'),'-o',str(exe)],check=True)
        out=subprocess.check_output([str(exe)],text=True)
    rows=[]
    for line in out.splitlines():
        tag,*args=line.split();a=list(map(int,args))
        if tag=='D':
            d,anchor,np,bank=a;row=dict(D=d,A=anchor,prime_count=np,max_raster_target=2*d*d,prime_bank_max=bank,
                bands=[],witnesses={});rows.append(row)
        elif tag=='C':
            cut,*v=a;cells=[v[j:j+3] for j in range(0,len(v),3)]
            assert len(cells)==64
            row['bands'].append(dict(upper=cut,cells=cells))
        elif tag=='S':
            j,*v=a;row['witnesses'][str(j)]=v
    for row in rows:
        pairs=[0]*4; signed=[]
        for band in row['bands']:
            for j,(n,lo,hi) in enumerate(band['cells']):
                s,t=divmod(j,8);q=([0,3],[1,2])[s//4][t//4]
                pairs[q]+=n
            group={}
            for j,(n,lo,hi) in enumerate(band['cells']):
                s,t=divmod(j,8)
                if s//4!=t//4:continue
                key=(s%4,t%4);group.setdefault(key,[[0,0],[0,0]])[s//4]=[lo,hi]
            for key,((pl,pu),(ml,mu)) in group.items():
                if pl+ml:
                    signed.append((F(pl-mu,pl+mu),F(pu-ml,pu+ml),band['upper'],key))
        row.update(quadrant_counts=pairs,exact_matched_pairs=pairs[0]+pairs[2],pre_sign_pairs=sum(pairs),
                   full_carrier=True,prefix_cap_used=False,interval='D^2<a<b<=2D^2; owner gate chi(a^2-1)>=0',
                   finite_nonempty_cells_t_over_c_range_millionths=[min(x[0] for x in signed)*10**6//1,-((-max(x[1] for x in signed)*10**6)//1)])
        octants={}
        for key,(a,b,t,r,cof,rem) in row['witnesses'].items():
            A=row['A'];x=a*b
            ta,ra=divmod(a,A);tb,rb=divmod(b,A)
            assert (t,r)==(A*ta*tb+ta*rb+ra*tb+ra*rb//A,(ra*rb)%A)
            assert rem==0 and cof==b and (1+x*x)-(a*a+b*b)==(a*a-1)*(b*b-1)>0
            for sign_a in (-1,1):
                for sign_b in (-1,1):
                    for sheet in (-1,1):
                        sx=sheet*sign_a*sign_b
                        xt,xr=divmod(sx*x,A)
                        assert A*xt+xr==sx*x and sx*x==sheet*(sign_a*a)*(sign_b*b)
                        code=''.join('+' if v>0 else '-' for v in (sx,sign_a,sign_b))
                        octants[code]=dict(sheet=sheet,witness_bucket=key,grid=[xt,xr],owner=sign_a*a,cofactor=sign_b*b)
        row['signed_lift_examples']=octants
        assert len(octants)==8
        # Physical harmonic sum and two chiral owner lanes. Sum all unaltered cells.
        def grouped(which):
            z=[[0,0],[0,0]]
            for band in row['bands']:
                for j,(n,lo,hi) in enumerate(band['cells']):
                    a,b=divmod(j,8)
                    if a//4==b//4 and (which is None or a%4//2==which):
                        z[a//4][0]+=lo;z[a//4][1]+=hi
            (l,u),(v,w)=z
            return [F(l-w,l+w)*10**9//1,-((-F(u-v,u+v)*10**9)//1)]
        row['physical_harmonic_contrast_billionths']={k:grouped(g) for k,g in [('all',None),('W+',0),('W-',1)]}
        assert pairs[0] and pairs[2] and sum(pairs)<=row['prime_count']*(row['prime_count']-1)//2
    return dict(scale=2**44,rows=rows,encoding='j=8*kind(a)+kind(b); kind(p)=4*[chi(p)<0]+2*[p=3 mod 4]+(p div A mod 2); cells=(count,harmonic lower ticks squared,harmonic upper ticks squared)')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');o=p.parse_args()
    r=build();f=HERE/'receipt.json'
    if o.write:f.write_text(json.dumps(r,separators=(',',':'))+'\n')
    else:assert r==json.loads(f.read_text())
    print('Seven complete anchored triangles, chiral harmonic cells and witnessed cofactor addresses replayed.')
