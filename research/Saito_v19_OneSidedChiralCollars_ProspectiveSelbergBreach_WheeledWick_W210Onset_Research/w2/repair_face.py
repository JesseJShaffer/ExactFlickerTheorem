"""Repair an explicit finite-cut population by shaving individual rail/incidence groups."""
from selector import *
from scipy.optimize import linprog
def incidence_groups(j,x):
    types={};record=[];headbits={d:sum(1<<i for i,e in enumerate(j.es) if d%e==0)for d in j.by}
    for i,mass in sorted(x.items()):
        d,r=j.dr[i];key=(r,headbits[d])
        if key not in types:types[key]=len(types)
        record.append((i,types[key]))
    return list(types),record
def face_price(j,v,orig,path):
    types,record=incidence_groups(j,orig);den,weights,source=unpack(path);a=[int(s,16)for s in weights]
    if len(a)!=len(types)or not all(0<=z<=den for z in a):raise ValueError('face fractions')
    xx={i:orig[i]*F(a[t],den) for i,t in record if a[t]}
    ok,num=j.cone(xx)
    if ok!=num:raise ArithmeticError('infeasible face')
    lo,hi=j.costs(v)
    p=sum((z*lo[i]for i,z in xx.items()),F())/QPRICE
    return p,xx,num
def discover(j,v,orig,path,source,rounds=65):
    types,record=incidence_groups(j,orig);k=len(types);masses=np.zeros(k);charges=np.zeros(k)
    lo,_=j.costs(v)
    for i,t in record:
        val=float(orig[i]);masses[t]+=val;charges[t]+=val*(lo[i]/QPRICE)
    # Every active head has a fixed projected incidence on every applicable rail.
    representative={}
    for i,t in record:representative[t]=j.dr[i][0]
    rowdata=[]
    for m,r,sub in j.blocklist:
        es,gram=j.matrices[m,r];A=np.asarray([[gram[i][h]for h in sub]for i in sub],dtype=float)
        idx=np.array([t for t,(rail,bits)in enumerate(types)if rail%m==r],dtype=int)
        V=np.asarray([[int(representative[t]%es[i]==0)for t in idx]for i in sub],dtype=float)
        rowdata.append((m,r,idx,A,V))
    price=charges/max(charges);rows=[];rhs=[];scales=np.ones(k)
    audit={}
    for it in range(rounds+1):
        if rows:
            res=linprog(-price,A_ub=np.array(rows),b_ub=rhs,bounds=(0,1),method='highs',options={'dual_feasibility_tolerance':1e-10,'primal_feasibility_tolerance':1e-9})
            if not res.success:raise ArithmeticError(res.message)
            scales=np.clip(res.x,0,1)
        bad=[];top=1.;numfail=0
        for m,r,idx,A,V in rowdata:
            X=(V*(masses[idx]*scales[idx]))@V.T;R=A-X
            val,U=eigh(R);worst=val[0]
            if worst<-1e-8:numfail+=1
            for z in np.where(val<-1e-9)[0][:4]:
                y=U[:,z];co=np.zeros(k);co[idx]=(y@V)**2*masses[idx];bnd=y@A@y
                unit=max(1.,max(co));bad.append((val[z],co/unit,bnd/unit))
            g,Q=eigh(A);ii=g>max(1.,g[-1])*1e-12
            P=Q[:,ii]/np.sqrt(g[ii])
            top=max(top,eigh(P.T@X@P,eigvals_only=True)[-1])
        if it==0:audit['initial_failures']=numfail;audit['initial_top']=top
        if not bad or it==rounds:break
        for _,co,ba in sorted(bad,key=lambda f:f[0])[:75]:rows.append(co);rhs.append(ba)
    scale=1<<45;safe=(1-1e-9)/top
    for tries in range(9):
        amounts=[min(scale,max(0,int(a*safe*scale))) for a in scales]
        ptmp=path.with_suffix('.trial');pack(ptmp,[scale,[format(a,'x')for a in amounts],source])
        try:
            value,xx,nb=face_price(j,v,orig,ptmp);ptmp.replace(path);break
        except ArithmeticError:safe*=.999 if tries<3 else .9
    else:raise ArithmeticError('repair did not certify')
    audit.update(blocks=nb,groups=k,positive_slots=len(orig),rounds=it,directions=len(rows),last_failures=numfail,proposed_top=top,cost=ticks(value))
    return audit
