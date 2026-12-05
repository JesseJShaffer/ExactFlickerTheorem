"""Compute square-shell owner transport. Usage: python3 -B run.py [--write]."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from decimal import Decimal, localcontext
from hashlib import sha256
from itertools import product
import json
from math import isqrt
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
S=10**7
DEN=3*S
OUT=10**6
W=(-2,-1,1,2,1,-1)
METHODS=('moments','square_cap','wheel6','wheel30','exact_square')
LOCAL=(10000,100000,250000)
LONG=1000000
EXTRA=(800,1200,1600,1900)
ANCHORS=(5040,10000,40320,100000,250000,362880,1000000)
def bounds_for(n):
    root=lambda x:isqrt(isqrt(isqrt(x)))
    assert n>=4 and n*n+2*n < (1<<52) and 1024*(n*n+2*n)<(1<<63)
    # At most 2n(1+log J)+J physical quotient candidates. Each h and
    # h-choose-2 is at most three; a square-mark count is < log_2(U).
    U=n*n+2*n
    j=U//(root(n**9)+1)
    assert (2*n*(1+j.bit_length())+j)*U.bit_length()**2*S < (1<<63)
    return n,root(n**9),root(n**9*S**8)

def logtable():
    with localcontext() as ct:
        ct.prec=50
        raw=[int((1+Decimal(i)/1024).ln()*S) for i in range(1025)]
    # ln() is correctly rounded with the decimal context; one tick on
    # either side more than covers its error including the input at i=0.
    return ''.join(f'{x-1} {x+2}\n' for x in raw)

def schedule():
    small={a+d for a in LOCAL for d in range(-50,50)}
    wide={LONG+i for i in range(-1900,1901)}|{LONG+s*i for i in EXTRA for s in (-1,1)}
    return sorted(small|wide|set(ANCHORS)|{50})

def census():
    cc=shutil.which('g++') or shutil.which('clang++')
    if not cc:raise RuntimeError('This full owner-incidence replay requires a C++17 compiler with 128-bit integers.')
    targets=schedule()
    with TemporaryDirectory() as d:
        exe=Path(d)/'owners'
        subprocess.run([cc,'-std=c++17','-O3',str(HERE/'owners.cpp'),'-o',str(exe)],check=True)
        def work(ns):
            requests=''.join('%d %d %d\n'%bounds_for(n) for n in ns)
            text=subprocess.check_output([exe],input=logtable()+requests,text=True)
            return text.splitlines()
        with ThreadPoolExecutor(max_workers=3) as pool:
            groups=list(pool.map(work,[targets[i::3] for i in range(3)]))
    rows=decode([s for g in groups for s in g])
    assert sorted(rows)==targets
    return rows

def decode(lines):
    rows={}
    for line in lines:
        if not line.strip():continue
        fields=list(map(int,line.split()))
        it=iter(fields[1:])
        assert len(fields)==193 and fields[0] not in rows
        rows[fields[0]]=[[[[next(it),next(it)] for _ in range(8)] for r in range(6)] for side in range(2)]
    return rows

def add(*z):return sum(x[0] for x in z),sum(x[1] for x in z)
def scale(n,z): return (n*z[0],n*z[1]) if n>=0 else (n*z[1],n*z[0])
def sub(x,y):return add(x,scale(-1,y))
def dot(w,v):return add(*(scale(k,b) for k,b in zip(w,v)))
def ceil(a,b):return -(-a//b)
def norm_range(box):
    # The double RMS radius squared is 4/3(x²-xy+y²). Its maximum
    # on a six-residue rectangle lies on a vertex by convexity.
    def score(v):
        x=sum(u*w for u,w in zip(v,W))
        y=sum(u*W[(r+1)%6] for r,u in enumerate(v))
        return x*x-x*y+y*y
    # A quadratic positive semidefinite form allows the same six sign
    # extreme directions for each 2-dimensional projected zonotope.
    # Here use all 64 corners to keep the argument independent of shape.
    upper=max(score(v) for v in product(*box))
    r=isqrt(ceil(4*upper,3))
    hi=r+int(3*r*r<4*upper)
    # Lower radius follows from distance of one corner to all others.
    v=[x for x,y in box]
    variability=2*sum(y-x for x,y in box) # each point mass has radius 2
    lo=max(0,isqrt(4*score(v)//3)-variability)
    return lo,hi

def cell(row,method):
    m0,m1,m2,q,wide,w6,w30,ell=row
    a=add(scale(3,sub(m0,m1)),scale(2,m2))
    if method=='exact_square':return add(a,q)
    cap=min(m2[1],m1[1]-m2[0])
    if method in ('square_cap','wheel6','wheel30'):
        cap=min(cap,{'square_cap':wide,'wheel6':w6,'wheel30':w30}[method][1])
    assert q[0]<=cap
    return a[0],a[1]+cap

def summary(rec):
    return {mode:[[cell(col,mode) for col in half] for half in rec] for mode in METHODS}

def scaled(lo,hi,n):
    return [lo*OUT//(DEN*n),ceil(hi*OUT,DEN*n)]

def compare(old,new,af,n,anchor):
    if n==anchor:
        return dict(floor=af,centered_floor=af,radius=[0,0],centered_radius=[0,0],head_change=[0,0])
    heads=[sub(v,u) for u,v in zip(old[0],new[0])]
    tails=[sub(v,u) for u,v in zip(old[1],new[1])]
    geometry=[sub(v,u) for u,v in zip(old[2],new[2])]
    dh=dot(W,heads)
    rad=norm_range(tails)
    crad=norm_range([sub(x,l) for x,l in zip(tails,geometry)])
    g=dot(W,geometry)
    def floor(k):
        return (DEN*anchor*af+OUT*k)//(DEN*n)
    return dict(floor=floor(dh[0]-rad[1]),
                centered_floor=floor(dh[0]+g[0]-crad[1]),
                radius=scaled(*rad,n),centered_radius=scaled(*crad,n),head_change=scaled(*dh,n))

def check_small(rec,n):
    from math import prod
    # Independent integer trial factorization at N=50 for unit testing only.
    # A fourth-root residual survives when no small factor strikes; its
    # separate late prime census is used only to validate the owner engine.
    cut=bounds_for(n)[1];lo=n*n;U=lo+2*n
    vals=[[[Decimal() for _ in range(7)] for r in range(6)] for h in range(2)]
    for j in range(2,U//(cut+1)+1):
        z=isqrt(isqrt(U//j))
        for q in range(max(cut,lo//j)+1,U//j+1):
            k=q;f=2;atoms=[]
            while f*f<=k:
                while k%f==0:
                    k//=f;atoms.append(f)
                f+=1
            if k>1:atoms.append(k)
            assert prod(atoms)==q
            h=sum(p*p<=q for p in set(atoms))
            sq=len(atoms)==3 and len(set(atoms))==2
            marks=[1,h,h*(h-1)//2,int(sq)] if min(atoms)>z else [0]*4
            marks.append(sum(q%(p*p)==0 and q//(p*p)>z and p>z for p in set(atoms)))
            for wheel in (6,30):
                marks.append(sum(q%(p*p)==0 and q//(p*p)>z and p>z and q//(p*p)!=p
                                 and all(q//(p*p)%s for s in (2,3,5) if s<=z and wheel%s==0) for p in set(atoms)))
            for i,v in enumerate(marks):vals[j>6][j%6][i]+=v*Decimal(q).ln()*S
    assert all(rec[h][r][i][0]<=vals[h][r][i]<=rec[h][r][i][1] for h in range(2) for r in range(6) for i in range(7))

def joint_centered_bounds(rec):
    # Remove Q on both halves to match D_pair at the physical pre-Q receiver.
    # All 6 translations use one common residue coordinate.
    centered=[[sub(add(scale(3,sub(c[0],c[1])),scale(2,c[2])),scale(3,c[7])) for c in h] for h in rec]
    return [[dot(W[i:]+W[:i],row) for i in range(6)] for row in centered]

def cov(old,new,n):
    z1,z2=joint_centered_bounds(old),joint_centered_bounds(new)
    bounds=[(min(x*y for x in sub(z2[0][i],z1[0][i]) for y in sub(z2[1][i],z1[1][i])),
             max(x*y for x in sub(z2[0][i],z1[0][i]) for y in sub(z2[1][i],z1[1][i]))) for i in range(6)]
    a,b=add(*bounds)
    return [a*OUT//(3*(DEN*n)**2),ceil(b*OUT,3*(DEN*n)**2)] # twice covariance

def build(rows):
    check_small(rows[50],50)
    floors=json.loads((HERE.parent/'anchors'/'results.json').read_text())
    anchors={r['n']:r['normalized_floor']['16'][0] for r in floors['rows']}
    # Compare only source anchors with the independent full census provided
    # by T3. None of these reference scores feed a target transport estimate.
    for item in floors['rows']:
        n=item['n']
        if n not in ANCHORS:continue
        head,tail=summary(rows[n])['exact_square']
        obtained=scaled(*add(dot(W,head),dot(W,tail)),n)
        assert max(obtained[0],item['B6'][0])<=min(obtained[1],item['B6'][1])
    cache={}
    def get(n,mode):
        k=n,mode
        if k not in cache:
            rec=rows[n]
            v=summary(rec)[mode]
            cache[k]=v+[list(map(lambda c:scale(3,c[7]),rec[1]))]
        return cache[k]
    def run(a,n,m):
        return compare(get(a,m),get(n,m),anchors[a],n,a)
    schedules=[(a,range(a-50,a+50)) for a in LOCAL]+[(LONG,range(LONG-400,LONG+401)),(LONG,range(LONG-1900,LONG+1901))]
    blocks={}
    lines={}
    record_hash=sha256()
    for a,ns in schedules:
        profiles={}
        for m in METHODS:
            values=[run(a,n,m) for n in ns]
            for n,v in zip(ns,values):
                row=lines.setdefault((a,n),{})
                row[m]=v['floor']
                if m=='wheel6':
                    row['centered_wheel6']=v['centered_floor']
                    row['wheel6_radius_upper']=v['radius'][1]
                if m=='exact_square':
                    row['head_change_lo'],row['head_change_hi']=v['head_change']
                    row['radius_lo'],row['radius_hi']=v['radius']
            compact=json.dumps(values,sort_keys=True,separators=(',',':')).encode()
            profiles[m]=dict(min_floor=min(x['floor'] for x in values),
                min_centered_floor=min(x['centered_floor'] for x in values),
                max_radius=max(x['radius'][1] for x in values),
                max_centered_radius=max(x['centered_radius'][1] for x in values),
                max_abs_head=max(max(map(abs,x['head_change'])) for x in values),
                pos=sum(x['floor']>0 for x in values),above_log2=sum(x['floor']>=693148 for x in values),
                positive_centered=sum(x['centered_floor']>0 for x in values),
                above_log2_centered=sum(x['centered_floor']>=693148 for x in values),
                rows_sha256=sha256(compact).hexdigest())
            # Only the existence of a source with B6(a)>=a*log(2) is granted
            # by the specific block receiver. Reprice the same target costs
            # at a conservative lower endpoint for that source.
            minimal_source_floors=[v['floor']+(693147-anchors[a])*a//n for n,v in zip(ns,values)]
            profiles[m]['block_only_anchor_min_floor']=min(minimal_source_floors)
            profiles[m]['block_only_anchor_positive']=sum(x>0 for x in minimal_source_floors)
            profiles[m]['block_only_anchor_above_log2']=sum(x>=693148 for x in minimal_source_floors)
            # An outward sufficient anchor B6(a)/a for every target in I.
            profiles[m]['sufficient_source_for_positive']=anchors[a]+max(ceil(n*(1-v['floor']),a) for n,v in zip(ns,values))
            profiles[m]['sufficient_source_for_log2']=anchors[a]+max(ceil(n*(693148-v['floor']),a) for n,v in zip(ns,values))
        cvs=[cov(rows[a],rows[n],n) for n in ns if n!=a]
        profiles['pre_Q_Dpair_twice_covariance']={'extrema':[min(x[0] for x in cvs),max(x[1] for x in cvs)],
                                                   'positive':sum(x[0]>0 for x in cvs),'negative':sum(x[1]<0 for x in cvs)}
        blocks[str(a) if len(ns)!=3801 else '1000000_wide']=dict(first=ns[0],last=ns[-1],n=len(ns),profiles=profiles)
    for n in sorted(rows):
        record_hash.update(json.dumps([n,rows[n]],separators=(',',':')).encode()+b'\n')
    macro=[]
    for a,n in zip((10000,100000,250000,5040,40320),(100000,250000,1000000,40320,362880)):
        macro.append(dict(a=a,n=n,source_floor=anchors[a],destination_floor=anchors[n],
            results={m:run(a,n,m) for m in METHODS},Dpair_twice_cov=cov(rows[a],rows[n],n)))
    reach={}
    for d in (1,2,5,10,20,50,100,200,400,*EXTRA):
        reach[d]={}
        for s in (-1,1):
            n=LONG+s*d
            reach[d][n]={m:run(LONG,n,m) for m in METHODS}
            reach[d][n]['Dpair_twice_cov']=cov(rows[LONG],rows[n],n)
    rings=[]
    last=0
    for limit in (10,50,100,200,400,800,1200,1600,1900):
        ns=[LONG+s*d for d in range(last+1,limit+1) for s in (-1,1)]
        vals=[run(LONG,n,'exact_square') for n in ns]
        radii=[v['radius'] for v in vals]
        head=[v['head_change'] for v in vals]
        rings.append(dict(absolute_distance=[last+1,limit],count=len(vals),
                          mean_radius=[sum(x[0] for x in radii)//len(ns),ceil(sum(x[1] for x in radii),len(ns))],
                          maximum_radius=[max(x[0] for x in radii),max(x[1] for x in radii)],
                          maximum_abs_head=max(max(map(abs,x)) for x in head)))
        last=limit
    columns=list(METHODS)+['centered_wheel6','wheel6_radius_upper','head_change_lo','head_change_hi','radius_lo','radius_hi']
    table='a,n,'+','.join(columns)+'\n'+''.join(','.join(str(x) for x in [a,n,*(row[k] for k in columns)])+'\n' for (a,n),row in sorted(lines.items()))
    return table,dict(distance_rings=rings,scale='outward millionths of N; Dpair_twice_cov in millionths of N²',
                Q_hierarchy=METHODS,distinct_census_size=len(rows),census_hash=record_hash.hexdigest(),
                blocks=blocks,macro=macro,reach=reach)

def main():
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');args=p.parse_args()
    table,d=build(census())
    txt=json.dumps(d,indent=2,sort_keys=True)+'\n'
    dest=HERE/'results.json'
    for path,content in ((dest,txt),(HERE/'targets.csv',table)):
        if args.write:path.write_text(content)
        elif content!=path.read_text():raise ValueError(f'Owner transport receipt differs: {path.name}')
    print('Verified exact-address owner transport and joint-phase receipts.')

if __name__=='__main__':main()
