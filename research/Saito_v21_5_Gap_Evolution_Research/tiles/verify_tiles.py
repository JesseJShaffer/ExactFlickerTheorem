"""Independent small-tile reconstruction followed by a physical holdout check."""
import argparse, csv, io, json, subprocess
from math import gcd, isqrt, prod
from pathlib import Path

def read(text):
    lines=text.strip().splitlines()
    summary={k:int(v) for k,v in next(csv.DictReader(lines[:2])).items()}
    rows={int(r['g']):int(r['floor']) for r in csv.DictReader(lines[2:])}
    return summary, rows

def prime(n):
    return n>=2 and all(n%k for k in range(2,isqrt(n)+1))

def direct(binary):
    cases=0
    for H,head,cell,step in [(1029,7,32,16),(2048,13,64,32),(3097,19,48,16)]:
        summary,computed=read(subprocess.check_output([binary,str(H),str(head),str(cell),str(step),'60'],text=True))
        head_product=prod(p for p in range(2,head+1) if prime(p))
        live=[x for x in range(2,H+1) if gcd(x,head_product)==1 or (x<=head and prime(x))]
        costs={}
        for x in live:
            costs[x]=sum(x%q==0 for q in range(head+1,isqrt(x)+1) if prime(q))
        forcing=[]
        for lo in range(0,H-cell+2,step):
            pts=[x for x in live if lo<=x<lo+cell]
            C=sum(costs[x] for x in pts)
            for j in range(len(pts)-C): forcing.append((pts[j],pts[j+C]))
        assert len(forcing)==summary['certificate_intervals']
        assert all(any(prime(n) for n in range(a,b+1)) for a,b in forcing)
        eligible=set(live)
        for g,expected in computed.items():
            f=next((x for x in live if x+g<=H and x+g in eligible and not any(x<a<=b<x+g for a,b in forcing)), H-g+1)
            assert f==expected, (H,g,expected,f)
            cases+=1
    return cases

def main(binary,tables):
    out={}
    for p in tables:
        summary,rs=read(p.read_text()); H=summary['H']
        # Independent opened census; produced floor files are its only inputs.
        odd=bytearray([1])*((H+1)//2)
        odd[0]=0
        for q in range(3,isqrt(H)+1,2):
            if odd[q//2]:
                start=q*q//2
                odd[start::q]=bytes((len(odd)-1-start)//q+1)
        last=2;first={};count=1
        for i,v in enumerate(odd):
            if v:
                n=2*i+1;first.setdefault(n-last,last);last=n;count+=1
        assert all(rs.get(g,0)<=p for g,p in first.items())
        assert max(first)<=summary['upper_gap_completed']
        out[str(H)]={'prime_count':count,'true_maximum_gap':max(first),'tile_ceiling':summary['upper_gap_completed'],
                     'observed_widths':len(first),'floor_violations':0}
    return {'small_exact_width_checks':direct(binary),'post_opening_censuses':out}

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('binary');parser.add_argument('output',type=Path);parser.add_argument('tables',type=Path,nargs='+')
    args=parser.parse_args()
    args.output.write_text(json.dumps(main(args.binary,args.tables),indent=2,sort_keys=True)+'\n')
