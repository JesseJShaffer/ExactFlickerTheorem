"""Optional supporting price refinement using stored primal perturbations."""
from gear_optimum import *
def refine(f):
    o=json.loads(f.read_text());n,w,k,p,fam=[o[t] for t in ['N','W','universe','parameter','family']]
    if int(o['upper_ticks66'])-int(o['lower_ticks66'])<=1:return
    a,b,keys,g,hs,pr,bl,bh=geometry(n,w,k,p,fam);m={int(s):j for j,s in enumerate(keys)}
    x0,x1=[{m[int(s)]:F(t) for s,t in o[tag].items()} for tag in ['law_lo','law_hi']]
    lt=[l*T//SCALE for l,h in pr];ht=[h*T//1 for h in hs]
    def cols(law):
        pools=[F() for h in hs]
        for j,v in law.items():
            if g[j]>=0:pools[g[j]]+=v*lt[j]
        return pools
    g0,g1=cols(x0),cols(x1);old_mult=list(map(int,o['band_ticks140']));active=[i for i,v in enumerate(old_mult) if v>0]
    C0=max(a/h for a,h in zip(g0,ht));C1=max(a/h for a,h in zip(g1,ht))
    eta=(C1-C0)*T/(sum(g1)-sum(g0));rho=eta*T//1
    yy={int(i):int(t) for i,t in o['y_ticks140'].items()};old_eta=int(o['rho_ticks140'])
    oldlo=int(o['lower_ticks66']);lb=F(oldlo,QLOG);out=None
    for cutoff in (10**12,10**15):
        rows=sorted(yy);index={i:j for j,i in enumerate(rows)};ng=len(rows)
        idx={i:ng+j for j,i in enumerate(active)};eqs=[]
        for j,u in enumerate(g):
            ds=a.indices[a.indptr[j]:a.indptr[j+1]];z=old_mult[u] if u>=0 else 0
            viol=sum(yy.get(i,0) for i in ds)*T+(old_eta-z)*lt[j]
            if abs(viol)*cutoff>T*T:continue
            co=[(index[i],1) for i in ds if i in index]
            if u in idx:co.append((idx[u],-lt[j]))
            eqs.append((co,-eta*lt[j]/T))
        eqs.append(([(idx[u],ht[u]) for u in active],1))
        vv=eliminate(eqs,[F(yy[i],T) for i in rows]+[F(old_mult[i],T*T) for i in active],100)
        if vv is None:continue
        y={i:vv[j]*T//1 for j,i in enumerate(rows)};mult=[vv[idx[u]]*T*T//1 if u in idx else 0 for u in range(len(hs))]
        cand,du=dual_bd(a,b,g,hs,pr,bl,bh,(y,rho,mult),True)
        if cand>lb:lb=cand;out=du
        if int(o['upper_ticks66'])-int(lb*QLOG//1)<=1:break
    if out:
        y,rho,mult=out;o['y_ticks140']={str(i):str(v) for i,v in y.items() if v};o['rho_ticks140']=str(rho);o['band_ticks140']=list(map(str,mult));o['lower_ticks66']=str(lb*QLOG//1)
        assert int(o['lower_ticks66'])<=int(o['upper_ticks66'])
        tmp=f.with_suffix('.'+str(os.getpid()));tmp.write_text(json.dumps(o,separators=(',',':'))+'\n');os.replace(tmp,f)
    print(f.name,'ticks',int(o['upper_ticks66'])-int(o['lower_ticks66']),flush=True)
if __name__=='__main__':
    for f in sorted((BASE/'gear_optimum_witnesses').glob('*.json')):refine(f)
