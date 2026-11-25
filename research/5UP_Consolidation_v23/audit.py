"""Reanalyse existing receipts only; no primality generation or upper bitmap scan."""
import argparse,base64,csv,hashlib,json,math,zlib
from pathlib import Path
from array import array
from fractions import Fraction
from decimal import Decimal, localcontext

M=10**12

def ceildiv(a,b):return -(-a//b)
def inv(n,f):
    lo,hi=0,1
    while f(hi)<n:hi*=2
    while lo<hi:
        x=(lo+hi)//2
        if f(x)>=n:hi=x
        else:lo=x+1
    return lo

def save(path,rows):
    with path.open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--batch5',type=Path,required=True);ap.add_argument('--shift',type=Path,required=True);ap.add_argument('--out',type=Path,default=Path(__file__).parent);a=ap.parse_args();a.out.mkdir(exist_ok=True,parents=True)
    rows=[]
    src=json.loads(a.batch5.read_text())['result'];assert src['profiles_columns']==['p','guarded_U','unguarded_U']
    for rec in src['target_rows']:
        n,E,U,W=map(int,(rec['F'],rec['target'],rec['U'],rec['W'])); assert n>0 and W==n-U and rec['P2']==rec['P3']==0
        d=rec['profiles']; raw=zlib.decompress(base64.b64decode(d['data']));assert hashlib.sha256(raw).hexdigest()==d['raw_sha256'];assert d['dtype']=='<i8' and d['shape'][1]==3
        import struct
        prof=list(struct.iter_unpack('<qqq',raw));assert len(prof)==d['shape'][0] and sum(h for p,h,_ in prof)==U
        B_lo=B_hi=V_lo=V_hi=pos_hi=0;res=0
        for p,h,_ in prof:
            if E%p==0:res+=h;continue
            B_lo+=M//(p-1);B_hi+=ceildiv(M,p-1)
            x=max(0,(p-1)*h-n);den=n*n*(p-1);V_lo+=M*x*x//den;V_hi+=ceildiv(M*x*x,den);pos_hi+=ceildiv(M*x,n*(p-1))
        rad=B_hi*V_hi;root=math.isqrt(rad)+(math.isqrt(rad)**2<rad)
        R=n-res-(n*(B_hi+root))//M
        assert R<=W
        # Failure would require E_plus >= ((1-res/n)-B)^2/B.
        assert M*(n-res)>n*B_hi
        need=Fraction((M*(n-res)-n*B_hi)**2,M*n*n*B_hi)
        rows.append(dict(scale=rec['scale'],E=E,family=rec['family'],n=n,U=U,W=W,resonant_debit=res,B_lo=B_lo,B_hi=B_hi,Vplus_lo=V_lo,Vplus_hi=V_hi,positive_discrepancy_hi=pos_hi,den=M,required_failure_energy_lo=str(need),strict_energy_certificate=int(R>0),reserve_floor=R,floor_fraction=f'{R/n:.10f}',actual_fraction=f'{W/n:.10f}'))
    save(a.out/'cubic_energy_reanalysis.csv',rows)
    shift=[]
    for r in csv.DictReader(a.shift.open()):
        N,E,depth,p,b,m,k=map(int,(r['N'],r['E0'],r['depth'],r['p'],r['b'],r['shift_targets'],r['all_odd_targets']));assert b<2*p
        # T=3+u+v from earlier binary targets, T>3b and b>=3, so at least one u or v>b.
        prev=inv(m,lambda x:2*x+x*(x+1)//2+x*(x+1)*(x+2)//6);new=inv(m,lambda x:x+x*(x+1)//2)
        prevall=inv(k,lambda x:(b-2)*x+((b-1)//2)*x*(x+1)//2+x*(x+1)*(x+2)//6)
        newall=inv(k,lambda x:((b-1)//2)*x+x*(x+1)//2)
        assert prev==int(r['shift_supply']) and prevall==int(r['all_odd_supply'])
        shift.append(dict(N=N,E=E,depth=depth,p=p,b=b,shift_targets=m,old_shift_floor=prev,inductive_shift_floor=new,all_odd_targets=k,old_all_floor=prevall,inductive_all_floor=newall))
    save(a.out/'inductive_supply.csv',shift)
    for scale in sorted({r['scale'] for r in rows}):
        s=[r for r in rows if r['scale']==scale];print(scale,'Bmax',max(r['B_hi'] for r in s)/M,'Vmax',max(r['Vplus_hi'] for r in s)/M,'floor',min(float(r['floor_fraction']) for r in s),'actual',min(float(r['actual_fraction']) for r in s),'required',min(float(Fraction(r['required_failure_energy_lo'])) for r in s))
    for N in sorted({r['N'] for r in shift}):
        s=[r for r in shift if r['N']==N];print(N,'supply',[(k,min(r[k] for r in s),max(r[k] for r in s)) for k in ('old_shift_floor','inductive_shift_floor','old_all_floor','inductive_all_floor')])
    print('rows',len(rows),len(shift),'positive',sum(r['strict_energy_certificate'] for r in rows),'resonant max',max(r['resonant_debit'] for r in rows))
if __name__=='__main__':main()
