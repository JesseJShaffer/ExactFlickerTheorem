"""Support-safe primal faces with a nonnegative rank-one residual decomposition."""
from selector import *
from scipy.optimize._highspy._core import _Highs
def moments(j):
    rows={}
    for (m,r),(es,gr)in j.matrices.items():
        for i,e in enumerate(es):
            for k,f in enumerate(es[:i+1]):
                val=gr[i][k]
                if val is None:continue
                u=lcm(e,f);key=(m,r,u)
                if key in rows:assert rows[key]==val
                rows[key]=val
    return rows
def obstruction(j):
    out=[]
    for (m,r),(es,gr)in j.matrices.items():
        for i,e in enumerate(es):
            for k,f in enumerate(es[:i+1]):
                val=gr[i][k]
                if val is None or val<=0 or lcm(e,f)<=j.n:continue
                out.append([m,r,e,f,lcm(e,f),val])
    return sorted(out,key=lambda a:(a[0],a[4],a[1],a[2],a[3]))
def atom_proposal(j,v,path,exact=True,prices=None,common_head=None):
    n=j.n;dy=domains(n,n*n,n*n+4*n);representatives={}
    head_bits={}
    def bits(h):
        if h not in head_bits:head_bits[h]=sum(1<<i for i,e in enumerate(j.es)if h%e==0)
        return head_bits[h]
    for h in range(1,n+1):
        if gcd(h,j.b)!=1:continue
        for r in reduced_classes(h,j.top):representatives.setdefault((r,bits(h)),h)
    for h,_ in dy:
        if gcd(h,j.b)==1:representatives.setdefault((h%j.top,bits(h)),h)
    reg=[(h,r)for (r,bi),h in representatives.items()];q=len(j.dr);arr=j.dr+reg;caps=j.cap+[j.q]*len(reg)
    raw=j.raw.copy();targets=moments(j);eqrows=[]
    divisors=dict(small(n));divisors.update(dy);extra=defaultdict(list)
    for i,(h,rail)in enumerate(reg,q):
        for m in (1,)+j.ms:
            r=rail%m
            for u in divisors[h]:
                key=(m,r,u)
                if key in targets:extra[key].append(i)
    for (m,r,k),val in targets.items():
        if k<=j.n:
            idx=j.by if m==1 else j.modby[m]
            a={i:1 for dd in range(k,n+1,k)for i in idx.get(dd if m==1 else(dd,r),())}
        else:a={}
        a.update(dict.fromkeys(extra[m,r,k],1))
        eqrows.append(len(raw));raw.append((val,1,a))
    lo,hi=j.costs(v);hi=list(hi if prices is None else prices)+[0]*len(reg)
    scaleobj=1<<38
    if common_head is not None:
        data,headproof=common_head;hd,hm,_=headproof;charge=defaultdict(int);group=defaultdict(dict)
        for k,z in hm:
            h=data[3][k]
            if gcd(h,j.b)==1:charge[bits(h)]+=z*(ln(n*n)[1]-ln(h)[0])
        for i,(h,t)in enumerate(j.dr):
            group[bits(h)][i]=-((ln(n*n)[0]-ln(h)[1])*scaleobj//S)
        extra_index=len(hi)
        for k,y in charge.items():
            if y<=0:continue
            co=group[k];co[extra_index]=ceildiv(y*scaleobj,hd*S);raw.append((0,scaleobj,co))
        hi=[0]*len(hi)+[QPRICE];caps.append(2);arr.append((0,0))
    m=len(raw);nn=len(arr);ind=[];val=[];ptr=[0];bh=[]
    for b,unit,co in raw:
        ind.extend(co);val.extend(y/unit for y in co.values());ptr.append(len(ind));bh.append(b/unit)
    A=csr_matrix((val,ind,ptr),shape=(m,nn)).tocsc();lower=np.full(m,-np.inf);lower[eqrows]=np.array(bh)[eqrows]
    opt=_Highs()
    for k,t in [('output_flag',False),('threads',1),('primal_feasibility_tolerance',1e-9),('dual_feasibility_tolerance',1e-10)]:opt.setOptionValue(k,t)
    opt.addRows(m,lower,np.array(bh),0,np.zeros(m+1,'i'),np.zeros(0,'i'),np.zeros(0))
    opt.addCols(nn,-np.array([f/QPRICE for f in hi]),np.zeros(nn),np.array(caps,float),A.nnz,A.indptr,A.indices,A.data);opt.run()
    if opt.getModelStatus()!=MS.kOptimal:raise ArithmeticError(str(opt.getModelStatus()))
    # A large active basis may be expensive to eliminate exactly. First
    # round its proposed mixed population, independently verify all positive
    # resources and all principal Gram blocks, and save the admissible witness.
    if j.n>=2048:
        sol=opt.getSolution();sc=1<<45
        ix={i:max(0,min(sc*j.cap[i],int(z*sc)))for i,z in enumerate(sol.col_value[:q]) if z>0}
        eta=F(1)
        for rhs0,_,co in j.raw:
            used=sum(k*ix.get(u,0)for u,k in co.items())
            if used:eta=min(eta,F(rhs0*sc,used))
        margin=F((1<<27)-1,1<<27);eta*=margin
        for repair in range(7):
            fixed={i:(z*eta.numerator)//eta.denominator for i,z in ix.items()}
            xx={i:F(z,sc)for i,z in fixed.items()if z}
            good,num=j.cone(xx)
            if good==num:
                path2=path.with_name('N'+path.name[1:])
                pack(path2,[sc,[[i,format(z,'x')]for i,z in fixed.items()if z]])
                break
            eta*=F(999999,1000000) if repair<3 else F(99,100)
        if not exact:
            if good!=num:raise ArithmeticError('rounded mixed law failed full Gram')
            return {'groups':len(reg),'moments':len(targets),'rounded_full_blocks':num,'lower_tick':ticks(sum((lo[i]*z for i,z in xx.items()),F())/QPRICE),'proposed_ratio':sol.col_value[-1]if common_head is not None else None}
    basis=opt.getBasis();rows=[i for i,z in enumerate(basis.row_status)if z!=BS.kBasic];cols=[i for i,z in enumerate(basis.col_status)if z==BS.kBasic];up={i for i,z in enumerate(basis.col_status)if z==BS.kUpper}
    ic={i:k for k,i in enumerate(cols)}
    dim=len(rows);assert dim==len(cols);parts=[f'{dim} {dim}']
    for i in rows:
        b,_,co=raw[i];a={ic[k]:v for k,v in co.items()if k in ic};b-=sum(v*caps[k]for k,v in co.items()if k in up)
        parts.append(f'{len(a)} {b} '+' '.join(f'{k} {v}'for k,v in a.items()))
    parts+=['0 '*dim]
    bx=[F(z) for z in subprocess.check_output([native('signed')],input='\n'.join(parts),text=True).split()]
    x={i:F(caps[i])for i in up};x.update({i:z for i,z in zip(cols,bx)if z})
    if any(y<=0 or y>caps[i]for i,y in x.items()):raise ArithmeticError('invalid primal basis')
    den=common_den(x.values());xm=[[i,format(int(y*den),'x')]for i,y in x.items()if i<q];rem=[[*reg[i-q],format(int(y*den),'x')]for i,y in x.items()if i>=q]
    tmp=path.with_suffix('.trial');pack(tmp,[format(den,'x'),xm,rem]);l,xx,nr=verify(j,v,tmp);tmp.replace(path)
    return dict(groups=len(reg),moments=len(targets),residual_atoms=len(rem),LP_rows=len(rows),lower_ticks=ticks(l),blocks=nr)
def verify(j,v,path):
    de,arr,res=unpack(path);den=int(de,16);x={i:int(s,16)for i,s in arr};weights=[(h,t,int(s,16))for h,t,s in res]
    if den<=0 or len(x)!=len(arr)or any(i<0 or i>=len(j.dr)or z<=0 or z>den*j.cap[i]for i,z in x.items()):raise ValueError('nonnegative mixed law')
    if any(h<1 or not 0<=t<j.top or z<=0 for h,t,z in weights):raise ValueError('Gram factor weights')
    for b,unit,co in j.raw:
        if sum(v0*x.get(i,0)for i,v0 in co.items())>b*den:raise ValueError('resource failure')
    xx={i:F(z,den)for i,z in x.items()};de,acc=j.residuals(xx);nchecked=0
    for key,(es,gr)in j.matrices.items():
        m,r=key;on=[(h,z)for h,t,z in weights if t%m==r];sums={}
        for i,e in enumerate(es):
            for k,f in enumerate(es[:i+1]):
                a=acc[key][i][k]
                if a is None:continue
                u=lcm(e,f)
                if u not in sums:sums[u]=sum(z for h,z in on if h%u==0)
                if a*den!=sums[u]*de:raise ValueError('residual decomposition')
                nchecked+=1
    lo,hi=j.costs(v)
    return F(sum(z*lo[i]for i,z in x.items()),QPRICE*den),xx,len(j.blocklist)

def rounded(j,v,path):
    den,arr=unpack(path);x={i:int(z,16)for i,z in arr}
    if den<=0 or len(x)!=len(arr) or any(k<0 or k>=len(j.cap)or not 0<z<=j.cap[k]*den for k,z in x.items()):raise ValueError('rounded cap')
    for rhs,_,co in j.raw:
        if sum(s*x.get(k,0)for k,s in co.items())>rhs*den:raise ValueError('rounded linear resource')
    xx={i:F(z,den)for i,z in x.items()};ok,num=j.cone(xx)
    if ok!=num:raise ValueError('rounded cone')
    lo,_=j.costs(v)
    return F(sum(z*lo[i]for i,z in x.items()),QPRICE*den),xx,num
