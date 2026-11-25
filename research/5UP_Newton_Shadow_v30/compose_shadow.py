#!/usr/bin/env python3
"""General multiplier composition, powered shadow ceiling, and rail/fractional ledger."""
from shadow import *
from math import gcd

def main():
    P7=seed(5039);P8=promote(7,P7);P9=promote(8,P8);comp={7:Compiler(5040,P7),8:Compiler(40320,P8),9:Compiler(362880,P9)}
    g=defaultdict(dict)
    with gzip.open(ROOT/'rsc_grid.csv.gz','rt') as f:
        for row in csv.DictReader(f):
            name=row['clip'];x=int(row['x']);D,T=int(row['D']),int(row['T']);kind=row['kind'];g[name][x]=(kind,D,T)
    counts=Counter();mults=(1,4,6,10,12,25,35,49,75,125,175,315)
    # arbitrary composite multiplier formula, with shared squarefree support
    for name,N in [('full_reference:L',7),('old7',7),('replayed8',8),('old8',8),('replayed9',9)]:
        C=comp[N]
        for x,(kind,D,T) in g[name].items():
            for m in mults:
                if x*m>=C.A*C.A:continue
                r=registers(C.support(m));d,t=r[3:5];h=gcd(D,d);y=x*m;s=registers(C.support(y));assert s[3:5]==(D*d//(h*h),T*t*h)
                fs=C.support(h);r0=registers(C.support(x));assert s[12]==r0[12]+r[12]-len(fs)
                assert s[13]==len(C.support(D))+len(C.support(d))-2*len(fs)+int(T*t*h>1)
                if kind=='N':assert s[4]>1
                if kind in ('C','N'):assert s[11]>=2
                counts['general_multiplier']+=1;counts['shared_D']+=int(h>1);counts['old_powered_absorbing']+=int(kind=='N')
    # Rail-specific and macro-specific exact populations on all v29 targets.
    arrs={}
    for name,z in g.items():
        lo=min(z);hi=max(z)+1;arrs[name]=(lo,hi,np.array([{'P':0,'C':1,'N':2,'U':3}[z[x][0]] for x in range(lo,hi)],np.int8),np.array([z[x][1] for x in range(lo,hi)],np.int64))
    agg=defaultdict(Counter);samples=[];bounds=defaultdict(Counter);allzero=[];check=0
    for row in csv.DictReader((ROOT/'v29_targets.csv').open()):
        name=row['case'];E=int(row['E']);al,ah,F,DF=arrs[name+':L'];bl,bh,G,DG=arrs[name+':U'];lo=max(al,E-bh+1,3);hi=min(ah,E-bl+1,E//2+1);a=np.arange(lo+(lo%2==0),hi,2);b=E-a;l=F[a-al];r=G[b-bl];code=l*3+r;u=a%12;v=b%12;macro=(12*a-1)//E
        # 9 pair classes, six macro windows, 12 lower rails. v is fixed by E and u.
        n=np.bincount((macro*12+u)*9+code,minlength=6*12*9).reshape(6,12,9)
        assert n.sum()==len(a);assert n[:,:,0].sum()==int(row['W']);check+=1
        for k,ra in zip(*np.nonzero(n.sum(axis=2))):
            rb=(E%12-int(ra))%12;key=(name,row['family'],int(k)+1,int(ra),rb);z=agg[key]
            z.update({f'pair_{x}{y}':int(n[k,ra,i*3+j]) for i,x in enumerate('PCN') for j,y in enumerate('PCN')})
        # Conditional upper powered miss ceiling on the exact lower PA and
        # unit rails. Count square divisibility on actual PA donors only.
        unit=np.isin(u,(1,5,7,11))&np.isin(v,(1,5,7,11));don=(l==0)&unit;B=b[don];powered=(r==2)&don;pure=powered&(DG[b-bl]==1)
        if len(B):
            # raw square incidence on the upper exact PA-conditioned bank;
            # directly from distinct square-factor labels already generated.
            raw=0
            # Evaluate only squares within each actual finite upper clip.
            # Use T from canonical decomposition reconstructed as sqrt(b/D).
            for x in b[powered]:
                D=g[name+':U'][int(x)][1];T=g[name+':U'][int(x)][2];raw+=len(comp[7].support(T))
            nN=int(powered.sum());nC=int(((r==1)&don).sum());nP=int(((r==0)&don).sum());assert raw>=nN and nN+nC+nP==len(B)
            # Pure powers only on R1, not all powered composites.
            assert np.all(v[pure]==1)
            z=bounds[(name,row['family'])];z.update(dict(targets=1,donors=len(B),PP=nP,combinatorial=nC,powered=nN,perfect_square=int(pure.sum()),raw_square_hits=raw,overlap_credit=raw-nN,nonR1_powered=int((powered&(v!=1)).sum())))
            if int(row['W'])==0:allzero.append(dict(case=name,E=E,unit_donors=len(B),combinatorial=nC,powered=nN,raw_square_hits=raw,PP=nP))
    data=[dict(case=k[0],family=k[1],window=k[2],lower_rail=k[3],upper_rail=k[4],**v) for k,v in sorted(agg.items())]
    save('rail_window_ledger.csv',data);save('powered_miss_summary.csv',[dict(case=k[0],family=k[1],**v) for k,v in sorted(bounds.items())]);save('binding_zero.csv',allzero)
    counts['target_rail_window_checks']=check;counts['rail_window_groups']=len(data);(ROOT/'composition_audit.json').write_text(json.dumps(counts,indent=2)+'\n');print(dict(counts));print(allzero)
if __name__=='__main__':main()
