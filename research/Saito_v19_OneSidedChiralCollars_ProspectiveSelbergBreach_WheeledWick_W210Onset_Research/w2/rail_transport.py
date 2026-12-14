"""Exact CRT marginal transportation for mod-8 and mod-9 unfactored mixed heads."""
from budget import *
from lift import lift_primal,lift_dual
def reduce_pair(n,data):
    defs,rhs,A,ids,rails=data
    groups=defaultdict(list)
    for j,h in enumerate(ids):groups[h].append(j)
    rows=[];cols=[];vals=[];orig=[];pos={};counts=0
    for h,js in groups.items():
        if h>n:
            inds=A.indices[A.indptr[js[0]]:A.indptr[js[0]+1]]
            rows.extend(inds);cols.extend([counts]*len(inds));vals.extend([1]*len(inds));orig.append(js[0]);pos[counts]=('s',js[0]);counts+=1
            continue
        for m in (8,9):
            marks={}
            for j in js:marks[rails[j]%m]=j
            for r,j in marks.items():
                ix=[i for i in A.indices[A.indptr[j]:A.indptr[j+1]] if (defs[i][1]==9)==(m==9)]
                rows.extend(ix+[len(rhs)+h-1]);cols.extend([counts]*(len(ix)+1));vals.extend([1]*len(ix)+([1]if m==8 else[-1]))
                orig.append(j if m==8 else -1);pos[counts]=(m,h,r);counts+=1
    from scipy.sparse import coo_matrix
    return coo_matrix((np.array(vals,'i'),(rows,cols)),shape=(len(rhs)+n,counts)).tocsc(),np.r_[rhs,np.zeros(n,'int64')],orig,pos
def discover_pair(n,b,data,reduced,write=True,return_enclosure=False):
    defs,rhs,A,ids,rails=data;B,eq,orig,labels=reduced;lo,hi,H,_=budget_cost(n,b,ids)
    c=[lo[j]if j>=0 else 0 for j in orig]
    rr,cc=propose(B,eq,c,'ipm');base=B[rr,:][:,cc]
    try:den,xi=lift_primal(base,eq[rr])
    except ArithmeticError:
        m=len(rr);R=base.tocsr();parts=[f'{m} {m}']
        for i,t in enumerate(eq[rr]):
            a=R.indptr[i];u=R.indptr[i+1];parts.append(f'{u-a} {t} '+' '.join(f'{k} {v}'for k,v in zip(R.indices[a:u],R.data[a:u])))
        parts.append('0 '*m);xi=[F(v)for v in subprocess.check_output([native('signed')],input='\n'.join(parts),text=True).split()]
        den=1
        for v in xi:den=lcm(den,v.denominator)
        xi=[int(z*den)for z in xi]
    if min(xi)<0:raise ArithmeticError('infeasible basis')
    z=lift_dual(base.T,[c[j]for j in cc])
    common=gcd(den,*xi);den//=common;xi=[v//common for v in xi]
    src=defaultdict(dict);tar=defaultdict(dict);atoms=[]
    for j,v in zip(cc,xi):
        if not v:continue
        key=labels[j]
        if key[0]=='s':atoms.append((key[1],v));continue
        m,h,r=key;(src if m==8 else tar)[h][r]=v
    get={(h,r%8,r%9):i for i,(h,r)in enumerate(zip(ids,rails))if h<=n}
    for h,ss in src.items():
        tt=tar[h];assert sum(ss.values())==sum(tt.values())
        for a,left in sorted(ss.items()):
            for bb in sorted(tt):
                v=min(tt[bb],left)
                if v:atoms.append((get[h,a,bb],v));tt[bb]-=v;left-=v
                if not left:break
            assert not left
    y=[(i,v)for i,v in zip(rr,z)if i<len(rhs)and v]
    l,u,out,rep=certify(A,rhs,lo,hi,(den,atoms,y),H)
    if write and out[1]-out[0]<=1:
        p=HERE/'seeds'/f'{n}_{b}_p2_4-8-9.bin'
        pack(p,[format(den,'x'),[[int(j),format(v,'x')]for j,v in atoms],[[int(r),format(v,'x')]for r,v in y]])
    return out if return_enclosure else out[1]-out[0]
if __name__=='__main__':
    import sys,time
    n=int(sys.argv[1]);d=design(n,'p2',(4,8,9));z=reduce_pair(n,d);print('reduced',z[0].shape,flush=True)
    for b in map(int,sys.argv[2:]):
        t=time.monotonic();print(n,b,discover_pair(n,b,d,z),time.monotonic()-t,flush=True)
