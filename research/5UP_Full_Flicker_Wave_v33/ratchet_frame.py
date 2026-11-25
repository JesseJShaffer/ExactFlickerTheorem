#!/usr/bin/env python3
"""Exact A.7 extremis frame: six interleaved +12 streams inside actual
H+2..H+Delta, a in [Delta,W-Delta), W=(N-1)!, W<=H.
No current upper PA input to certificate. Independent audit after producer.
"""
from calendar_capacity import *

def main():
    start=time.monotonic();P=seed(5039);P8=promote(7,P)
    base=[(f'binding_{r["E"]}',int(r['E'])) for r in csv.DictReader((ROOT/'input_binding.csv').open())]+[('species_control',25281600)]
    maxq=max((E+204-3)//(cbrt(E+204-3)+1) for _,E in base)+1
    g=native(2,maxq+1,5040,P);bits=np.zeros(maxq+1,bool);bits[2:]=g['kind']==0;tab=CofactorPrefix(bits,12);q=np.flatnonzero(bits);qrails=[q[q%12==u] for u in range(12)]
    frames=[];species=[];checks=Counter()
    for case,E in base:
        for label,W,delta,N in [('parent',720,120,7),('child',720,60,7),('promoted',5040,204,8)]:
            H=E-delta//2;J=delta//12;L=delta;U=W-delta;A=math.factorial(N);Pc=P if N==7 else P8
            assert H%2==0 and W<=H and H+delta-3<A*A and L<U
            a=np.arange(L|1,U,2,dtype=np.int64);totals=[];fl=[];leaf=[];events=0
            for s0 in range(6):
                E0=H+2+2*s0;E1=E0+12*(J-1);assert E1<=H+delta;D=a[bits[a]&(a%3!=0)&((E0-a)%3!=0)]
                z=cbrt(E1-int(D.min()));clear,k,n=early_calendar(E0,J,D,Pc,z)
                f,ev,nr,nodes=fixed_group_calendar(E0,J,D,clear,z,Pc,tab,qrails,120);events+=ev
                # exact leaf refinement only if coarse fails at some lag.
                if np.any(f==0):
                    ff,ev2,nr2,_=fixed_group_calendar(E0,J,D,clear,z,Pc,tab,qrails,12);events+=ev2;checks['leaf_refinement_streams']+=1
                else:ff=f
                act=[]
                for t in range(J):
                    Et=E0+12*t;s=(Et-H-2)//2;assert 0<=s<delta//2
                    pa=[]
                    for x in D:
                        x=int(x);b=Et-x;j=(x-3)//2-s
                        assert j>=0 and x==3+2*(s+j) and b==H-1-2*j and 2*j+1<=H and delta<=x and x+delta<W and x<=Et//2
                        fs=truth(b);pa.append(len(fs)==1 and fs[0][1]==1);checks['ratchet_coordinates']+=1
                    act.append(sum(pa))
                assert np.all(f<=act) and np.all(ff<=act)
                totals+=act;fl+=list(map(int,f));leaf+=list(map(int,ff));checks['species_streams']+=1
                species.append(dict(case=case,center=E,carrier=label,H=H,Delta=delta,W=W,anchor=A,family=f'E{E0%12:02}',targets=J,coarse_min=int(f.min()),refined_min=int(ff.min()),actual_min=min(act),coarse_positive=int((f>0).sum()),refined_positive=int((ff>0).sum())))
            assert len(totals)==delta//2
            frames.append(dict(case=case,center=E,carrier=label,H=H,Delta=delta,W=W,anchor=A,targets=len(totals),coarse_min=min(fl),refined_min=min(leaf),actual_min=min(totals),coarse_positive=sum(v>0 for v in fl),refined_positive=sum(v>0 for v in leaf),actual_positive=sum(v>0 for v in totals),events=events))
    write('ratchet_frames.csv',frames);write('ratchet_species.csv',species)
    summary=[]
    for label in ('parent','child','promoted'):
        f=[r for r in frames if r['carrier']==label];summary.append(dict(carrier=label,Delta=f[0]['Delta'],frames=len(f),actual_safe=sum(r['actual_min']>0 for r in f),coarse_safe=sum(r['coarse_min']>0 for r in f),refined_safe=sum(r['refined_min']>0 for r in f),min_coarse=min(r['coarse_min'] for r in f),min_refined=min(r['refined_min'] for r in f),min_actual=min(r['actual_min'] for r in f),targets=sum(r['targets'] for r in f),actual_holes=sum(r['targets']-r['actual_positive'] for r in f)))
    write('ratchet_summary.csv',summary);checks['frames']=len(frames);checks['elapsed_seconds']=round(time.monotonic()-start,3);(ROOT/'ratchet_audit.json').write_text(json.dumps(checks,indent=2)+'\n');print(checks)
if __name__=='__main__':main()
