#!/usr/bin/env python3
"""Post-decision native depth reconstruction of all acquired coarse cells.
No upper labels used by reciprocal count or promotion policy."""
from reciprocity import *
def main():
    rows=load('rsc_audit.csv');P=seed(math.isqrt(max(int(r['x']) for r in rows))+1);groups=defaultdict(list);c=Counter();out=[]
    for r in rows:groups[int(r['x'])//1440].append(r)
    for k,rr in groups.items():
        L=k*1440;U=L+1440;g=native(L,U,40320,P);h=native(L,U,362880,P);assert g['support']==h['support'];c['full_block_addresses']+=U-L
        for r in rr:
            x=int(r['x']);fs=g['support'][x-L];assert ';'.join(f'{p}^{e}' for p,e in fs)==r['source'];R,S,C,D,T=regs(fs);assert [R,S,C,D,T]==[int(r[v]) for v in ('R','S','C','D','T')]
            K=J=Lc=sh=B=0
            for p,e in fs:
                rho=int(e==1);cb=int(e>=3 and e%2==1);sq=e//2-cb;ji=int(sq>0);K+=rho;J+=ji;Lc+=cb;sh+=ji*cb;B+=sq
                for A in (1,120,720,5040,40320,362880):
                    t,r0=divmod(x,A);assert r0%p**e==(-t*A)%p**e and r0%(p**(e+1))!=(-t*A)%(p**(e+1));c['depth_transport_checks']+=1
                assert p<=root(x,e)
            assert K+B+2*Lc==sum((e+1)//2 for p,e in fs)
            assert K+Lc+int(B+Lc>0)==sum(e%2 for p,e in fs)+int(any(e>=2 for p,e in fs))
            c['native_RSC_rows']+=1;out.append(dict(**r,pCountK=K,sqCountJ=J,cubeCountL=Lc,shared=sh,squareBlockDepth=B,pseudo_A=K+B+2*Lc,pseudo_B=K+Lc+int(B+Lc>0)))
    write('native_rsc.csv',out);(ROOT/'native_depth_audit.json').write_text(json.dumps(c,indent=2));print(c)
if __name__=='__main__':main()
