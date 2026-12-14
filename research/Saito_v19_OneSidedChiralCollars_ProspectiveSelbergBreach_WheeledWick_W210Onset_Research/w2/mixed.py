"""Rail-indexed shared Selberg resource bank; uncut Gram constraints have their own audit."""
from budget import *
from scipy.optimize._highspy._core import _Highs
from caps import wheelcap,selbergcap
from joint_engine import bank
from itertools import combinations
from collections import Counter
from blocks import maximal
from scipy.linalg import eigh
from scipy.sparse import coo_matrix
@cache
def sigma(n,m,d,r):return progression(n,d,m,r)
class Slice:
    def __init__(self,n,m,d,r):
        self.n,self.m,self.d,self.r=n,m,d,r;self.m0=lcm(d,m);self.Q=2*n//self.m0
    def row(self,u):return sigma(self.n,self.m,u*self.d,self.r)
def mods_for(n,b):return tuple(sorted({4}|({8} if n>=256 else set())|({12} if b%6==0 else set())))
def product_lcm(ms):return __import__('functools').reduce(lcm,ms,1)
def reduced_classes(d,m):return sorted({d*r%m for r in range(m)if gcd(r,m)==1})
@cache
def localcaps(n,m):
    old,_=bank(n);ps=primes(n);out={}
    for d in range(2,n+1):
        for r in reduced_classes(d,m):
            if lcm(d,m)>2*n:out[d,r]=old[d];continue
            s=Slice(n,m,d,r)
            a=wheelcap(s,1,ps)
            out[d,r]=min(old[d],a,selbergcap(s,1) if a>0 and s.Q>=4 else a)
    return out
def rcap(n,b,ms):
    q=2*n;top=product_lcm(ms);base,_=bank(n);caps={m:localcaps(n,m)for m in ms}
    dr=[];ub=[]
    for d in range(2,n+1):
        if gcd(d,b)>1:continue
        for r in reduced_classes(d,top):
            v=min([base[d]]+[caps[m][d,r%m] for m in ms])
            if v:dr.append((d,r));ub.append(v)
    return top,dr,ub,caps
def incidence(v,es,h):return sum(c for c,e in zip(v,es) if h%e==0)
def common_den(lst):
    den=1
    for x in lst:den=lcm(den,x.denominator)
    return den
class Mixed:
    def __init__(self,n,b,ms=None):
        self.n,self.b=n,b;self.ms=mods_for(n,b) if ms is None else tuple(ms)
        self.top,self.dr,self.cap,caps=rcap(n,b,self.ms)
        self.q=q=2*n;self.s=Support(n);self.den,self.std=fit(isqrt(q//b),b);self.es=list(self.std);self.stdv=list(self.std.values());self.raw=[];self.tags=[];self.cuts=[]
        self.by=defaultdict(list);self.modby={}
        for j,(d,r) in enumerate(self.dr):self.by[d].append(j)
        for m in self.ms:
            g=defaultdict(list)
            for j,(d,r)in enumerate(self.dr):g[d,r%m].append(j)
            self.modby[m]=g
        bc,shared=bank(n)
        def add(name,rhs,den,co):
            if not co:return
            self.tags.append(name);self.raw.append((rhs,den,co))
        for d,indices in self.by.items():
            if sum(self.cap[j]for j in indices)>bc[d]:add(('cap',d),bc[d],1,{j:1 for j in indices})
        for m in self.ms:
            for (d,r),idx in self.modby[m].items():
                if sum(self.cap[j]for j in idx)>caps[m][d,r]:add(('rcap',d,m,r),caps[m][d,r],1,{j:1 for j in idx})
        for t,(den,rhs,co)in enumerate(shared,1):
            add(('S',t),rhs,den,{j:u for d,u in co.items() for j in self.by.get(d,())})
        for m in self.ms:
            for t in range(1,min(128,isqrt(q))+1):
                if gcd(t,b)>1:continue
                z=isqrt(q//lcm(m,t))
                if z<1:continue
                den,lam=fit(z,1);_,expanded_sq=expanded(z,1)
                amp=[0]*(n//t+1)
                for e,v in lam.items():
                    for i in range(e,len(amp),e):amp[i]+=v
                for r in range(m):
                    groups=self.modby[m];co={j:vv**2 for i,vv in enumerate(amp) if vv for j in groups.get((t*i,r),())}
                    if co:add(('RS',m,r,t),sum(c*sigma(n,m,t*e,r)for e,c in expanded_sq.items()),den*den,co)
        self.blocklist=[]
        self.matrices={}
        for m in (1,)+self.ms:
            for r in range(m):
                if not any(u%m==r for _,u in self.dr):continue
                # On one fixed residue, squarefree factors of m have known incidence.
                es=sorted({e//gcd(e,m) for e in self.es if r%gcd(e,m)==0})
                neighbours=list(maximal(es,b,m,q))
                gr=[[None if lcm(b*lcm(e,f),m)>q else sum(a*sigma(n,m,t*lcm(e,f),r) for t,a in mobwheel(b)) for f in es]for e in es]
                self.matrices[m,r]=es,gr
                for bits in neighbours:
                    sub=[i for i in range(len(es))if bits>>i&1]
                    self.blocklist.append((m,r,sub))
        # Publish normalized standard projection and local simplex extreme directions.
        # Each projected square tests a legal complete principal block.
        self.extra=[]
        self.square(1,0,list(self.stdv),self.es)
        for m in self.ms:
            for r in range(m):
                if (m,r)not in self.matrices:continue
                es,_=self.matrices[m,r];z=isqrt(q//(b*m//gcd(m,b)));short=[e for e in es if e<=z]
                if not short:continue
                vs=[sum(self.std.get(f,0) for f in self.es if f//gcd(f,m)==e and r%gcd(f,m)==0)for e in short]
                if any(vs):self.square(m,r,vs,short)
        self.last_x=None
        self.canonical_rows=len(self.raw);self.canonical_directions=len(self.extra)
    def canonical(self):
        # Static integer resource rows and Gram entries are immutable. Copy
        # the list headers so trial cuts cannot alter another certificate.
        new=object.__new__(Mixed);new.__dict__=self.__dict__.copy()
        new.raw=self.raw[:self.canonical_rows];new.tags=self.tags[:self.canonical_rows]
        new.extra=self.extra[:self.canonical_directions];new.cuts=[];new.last_x=None
        return new
    def square(self,m,r,v,es):
        if not any(v):raise ValueError('zero gram cut')
        full,gr=self.matrices[m,r];ix=[full.index(e) for e in es]
        g=0
        for a in v:g=gcd(abs(a),g)
        v=tuple(int(a//g)for a in v)
        if next(a for a in v if a)<0:v=tuple(-a for a in v)
        signature=(m,r,tuple(es),v)
        if signature in self.extra:return
        self.extra.append(signature)
        rhs=sum(v[i]*v[j]*gr[k][l]for i,k in enumerate(ix) for j,l in enumerate(ix))
        coef={};use=self.by if m==1 else self.modby[m]
        for d in self.by:
            inds=use.get(d if m==1 else(d,r),())
            if inds:
                a=incidence(v,es,d)
                if a:coef.update(dict.fromkeys(inds,a*a))
        self.tags.append(('gram',m,r,tuple(es),v));self.raw.append((rhs,max(v,key=abs)**2,coef))
    def costs(self,v):
        if len(v)!=len(self.es) or v[0]<=0:raise ValueError('normalized integer direction')
        amps={d:incidence(v,self.es,d)**2 for d in self.by}
        lower={d:amps[d]*(ln(self.n*self.n)[0]-ln(d)[1])*QPRICE//(S*v[0]**2)for d in self.by}
        high={d:ceildiv(amps[d]*(ln(self.n*self.n)[1]-ln(d)[0])*QPRICE,S*v[0]**2)for d in self.by}
        return [lower[d]for d,r in self.dr],[high[d]for d,r in self.dr]
    def propose(self,v):
        lo,hi=self.costs(v);ptr=[0];ind=[];data=[];rhs=[]
        for a,z,co in self.raw:
            rhs.append(a/z)
            for j,y in co.items():ind.append(j);data.append(y/z)
            ptr.append(len(ind))
        m=len(rhs);n=len(self.dr);A=csr_matrix((data,ind,ptr),shape=(m,n)).tocsc()
        h=_Highs()
        for k,val in [('output_flag',False),('threads',1),('dual_feasibility_tolerance',1e-9),('primal_feasibility_tolerance',1e-9)]:h.setOptionValue(k,val)
        h.addRows(m,np.full(m,-np.inf),np.array(rhs),0,np.zeros(m+1,'i'),np.zeros(0,'i'),np.zeros(0))
        h.addCols(n,-np.array([float(c/QPRICE) for c in hi]),np.zeros(n),np.array(self.cap,float),A.nnz,A.indptr,A.indices,A.data);h.run()
        if h.getModelStatus()!=MS.kOptimal:raise ArithmeticError(h.getModelStatus())
        sol=h.getSolution();bs=h.getBasis()
        return [i for i,t in enumerate(bs.row_status) if t!=BS.kBasic],[i for i,t in enumerate(bs.col_status) if t==BS.kBasic],[i for i,t in enumerate(bs.col_status) if t==BS.kUpper],sol.col_value
    def basis_price(self,v,seed):
        rr,cc,uu=seed;cap=self.cap
        assert len(rr)==len(cc) and not set(cc).intersection(uu)
        lo,hi=self.costs(v)
        uu=set(uu);ic={j:k for k,j in enumerate(cc)};m=len(cc);eq=[];tr=[{} for _ in cc];rhs=[]
        for i,row in enumerate(rr):
            r,unit,co=self.raw[row];a={ic[j]:z for j,z in co.items() if j in ic};eq.append(a)
            for k,t in a.items():tr[k][i]=t
            rhs.append(r-sum(z*cap[j]for j,z in co.items()if j in uu))
        def solve(rows,bs):
            if not m:return []
            parts=[f'{m} {m}']
            for a,b in zip(rows,bs):parts.append(f'{len(a)} {b} '+' '.join(f'{i} {w}'for i,w in a.items()))
            parts.append('0 '*m)
            return [F(s) for s in subprocess.check_output([native('signed')],input='\n'.join(parts),text=True).split()]
        x=solve(eq,rhs);y=solve(tr,[hi[j] for j in cc])
        xx={j:F(cap[j])for j in uu};xx.update({j:min(F(cap[j]),p) for j,p in zip(cc,x)if p>0})
        den=common_den(xx.values());xn={j:int(p*den) for j,p in xx.items()}
        yd=common_den(y);yn=[max(0,int(p*yd))for p in y]
        eta=F(1);fee=0;charged=[0]*len(self.dr);priced=dict(zip(rr,yn))
        for i,(r,unit,co) in enumerate(self.raw):
            used=sum(z*xn.get(j,0)for j,z in co.items())
            if used:eta=min(eta,F(r*den,used))
            p=priced.get(i,0)
            if p:
                fee+=p*r
                for j,z in co.items():charged[j]+=p*z
        fee+=sum(c*max(0,z*yd-u) for c,z,u in zip(cap,hi,charged))
        xx={j:a*eta/den for j,a in xn.items()}
        low=sum((p*lo[j]for j,p in xx.items()),F())/QPRICE
        high=F(fee,QPRICE*yd);assert low<=high
        self.priced_dual=[(i,max(F(0),v))for i,v in zip(rr,y) if v>0]
        return xx,low,high
    def compact(self,v,basis,path,discover):
        scale=1<<122
        if discover and not path.exists():
            xx,lo,hi=self.basis_price(v,basis)
            compact_x=[[j,format((z.numerator*scale)//z.denominator,'x')]for j,z in xx.items() if z*scale>=1]
            compact_y=[[i,format(ceildiv(z.numerator*scale*self.raw[i][1],z.denominator*QPRICE),'x')] for i,z in self.priced_dual]
            pack(path,[compact_x,compact_y])
        rx,ry=unpack(path);x={j:int(z,16)for j,z in rx};y={i:int(z,16)for i,z in ry}
        if len(x)!=len(rx) or len(y)!=len(ry) or any(j<0 or j>=len(self.cap) or z<0 or z>self.cap[j]*scale for j,z in x.items()) or any(z<0 for z in y.values()):raise ValueError('mixed witness cap')
        lo,hi=self.costs(v);fees=0;paid=[0]*len(self.dr)
        for i,(a,den,co) in enumerate(self.raw):
            if sum(w*x.get(j,0)for j,w in co.items())>a*scale:raise ValueError('mixed resource violation')
            z=y.pop(i,0)
            if z:
                fees+=ceildiv(z*a,den)
                for j,w in co.items():paid[j]+=z*w//den
        if y:raise ValueError('extra cut prices')
        fees+=sum(c*max(0,ceildiv(z*scale,QPRICE)-u)for c,z,u in zip(self.cap,hi,paid))
        l=F(sum(lo[j]*z for j,z in x.items()),scale*QPRICE);u=F(fees,scale)
        assert l<=u
        return {j:F(z,scale)for j,z in x.items()},l,u
    def residuals(self,x):
        den=common_den(x.values());acc={};xn={j:int(z*den)for j,z in x.items()}
        for (m,r),(es,gr) in self.matrices.items():
            xx={};q=self.q;classes=self.modby.get(m)
            for d,idx in self.by.items():
                z=sum(xn.get(j,0) for j in (idx if m==1 else classes.get((d,r),())))
                if z:xx[d]=z
            sums={}
            def use(e,f):
                k=lcm(e,f)
                if k not in sums:sums[k]=sum(xx.get(d,0) for d in range(k,self.n+1,k))
                return sums[k]
            acc[m,r]=[[None if y is None else y*den-use(e,f)for f,y in zip(es,row)] for e,row in zip(es,gr)]
        return den,acc
    def badblocks(self,x):
        den,acc=self.residuals(x);worst=[]
        for m,r,sub in self.blocklist:
            all_es,gr=self.matrices[m,r];a=acc[m,r]
            R=np.array([[a[i][j]/den for j in sub] for i in sub])
            val,vec=eigh(R,subset_by_index=(0,0));v=vec[:,0]
            if val[0]<-1e-8:
                worst.append((float(val[0]),m,r,[all_es[i]for i in sub],[int(round(t*(1<<22)))for t in v]))
        return sorted(worst,key=lambda t:t[0])
    def cone(self,x,factor=F(1)):
        xx={j:z*factor for j,z in x.items()}
        den,acc=self.residuals(xx)
        # Integer lower-Gram test is faster than huge exact Bareiss pivots.
        # A passed strict test implies PSD. Failed small/near-singular blocks
        # go to the full fraction-free sign receiver when requested.
        scale=1<<42;mid={key:i for i,key in enumerate(acc)}
        parts=[str(len(acc))]
        for key,a in acc.items():
            k=len(a);vals=[0 if v is None else v*scale//den for i,row in enumerate(a) for v in row[:i+1]]
            assert max(map(abs,vals),default=0)<1<<63
            parts.append(str(k)+' '+' '.join(map(str,vals)))
        parts.append(str(len(self.blocklist)))
        for m,r,sub in self.blocklist:parts.append(f'{mid[m,r]} {len(sub)} '+' '.join(map(str,sub)))
        ans=subprocess.check_output([native('railpd')],input='\n'.join(parts)+'\n',text=True).split()
        missing=[i for i,v in enumerate(ans)if v=='0']
        # Fast screen for indefinite matrices; exact signed quadratic vector bars these.
        need=[];which=[]
        for ix in missing:
            m,r,sub=self.blocklist[ix];a=acc[m,r];k=len(sub)
            A=np.array([[a[i][j]/den for j in sub]for i in sub])
            eigen,U=eigh(A,subset_by_index=(0,0))
            v=[int(round(z*(1<<25)))for z in U[:,0]]
            if sum(v[t]*v[u]*a[i][j]for t,i in enumerate(sub)for u,j in enumerate(sub))<0:continue
            nums=[a[i][j] for t,i in enumerate(sub)for j in sub[:t+1]]
            need.append(str(-k)+' '+' '.join(map(str,nums)));which.append(ix)
        if need:
            extra=subprocess.check_output([native('posdef')],input='\n'.join(need)+'\n',text=True).split()
            for i,v in zip(which,extra):ans[i]=v
        return sum(a=='1' for a in ans),len(ans)
    def forecast(self,v,seedpath,discover,rounds=1,with_cone=True):
        if discover and not seedpath.exists():
            cuts=[]
            for k in range(rounds+1):
                rr,cc,uu,numx=self.propose(v);seed=[rr,cc,uu]
                if k==rounds:break
                # Integer-round provisional masses only to propose additional normals.
                x={j:F(round(a*(1<<32)),1<<32)for j,a in enumerate(numx)if a>0}
                bad=self.badblocks(x)
                if not bad:break
                for _,m,r,es,vec in bad[:8]:
                    self.square(m,r,vec,es);cuts.append([m,r,es,vec])
            pack(seedpath,[cuts,seed])
        else:
            cuts,seed=unpack(seedpath)
            for m,r,es,vec in cuts:self.square(m,r,vec,es)
        x,lo,hi=self.compact(v,seed,seedpath.with_suffix('.compact'),discover)
        ok,total=self.cone(x) if with_cone else (0,0)
        factor=F(1)
        hintpath=seedpath.with_suffix('.scale')
        if with_cone and ok<total and hintpath.exists():
            factor=F(hintpath.read_text())
            if not 0<=factor<=1:raise ValueError('cone scaling outside [0,1]')
            a,b=self.cone(x,factor)
            if a!=b:raise ArithmeticError('invalid cone scale')
        elif with_cone and ok<total:
            # Compute a conservative generalized eigenvalue proposal for the simultaneous
            # scale. Only acceptance by all exact fraction-free residual tests emits a bound.
            den,acc=self.residuals(x);top=1.
            matrices={k:(np.array([[0.0 if v is None else v/den for v in rr] for rr in R]),np.array([[0.0 if v is None else float(v) for v in rr]for rr in self.matrices[k][1]])) for k,R in acc.items()}
            for m,r,sub in self.blocklist:
                es,gr=self.matrices[m,r];a=acc[m,r]
                allR,allM=matrices[m,r];ix=np.ix_(sub,sub);M=allM[ix];R=allR[ix];X=M-R
                eig,U=eigh(M);ii=eig>max(1.,eig[-1])*1e-11
                if not any(ii):continue
                ui=U[:,ii]/np.sqrt(eig[ii]);g=eigh(ui.T@X@ui,eigvals_only=True)[-1]
                top=max(top,float(g))
            factor=F(max(1,int((1<<36)/top)-8),1<<36)
            for _ in range(8):
                ok2,total=self.cone(x,factor)
                if ok2==total:break
                factor/=2
            else:factor=F(0) # Explicit feasible zero, never exported as a tight optimum.
        if discover and with_cone and not hintpath.exists():hintpath.write_text(str(factor)+'\n')
        return dict(finite_ticks=[ticks(lo),-ticks(-hi)],full_ticks=[ticks(lo*factor),-ticks(-hi)],shrink=str(factor),direct_psd=[ok,total],explicit_cut_count=len(self.extra),horizon=self.q),x,lo,hi
