"""Disjoint lower/greatest-prime mass budgets for the cubic rough carrier."""
from bisect import bisect_left,bisect_right
from fractions import Fraction as F
from functools import lru_cache
from math import comb

U=1<<60
def up(a,b):return -(-a//b)
@lru_cache(None)
def log_ratio(a,b):
    """Natural-log enclosure on [1,2], obtained from positive rational series."""
    if a==b:return 0,0
    assert b<a<=2*b
    t=F(a-b,a+b)
    v=t;res=F(0)
    for k in range(26):res+=2*v/(2*k+1);v*=t*t
    e=2*v/(53*(1-t*t))
    return int(U*res),up(U*(res+e).numerator,(res+e).denominator)
def gate(n,d):
    v=log_ratio(n*n,4*d*(n-d))
    return v[0]//2,up(v[1],2)

class Face:
    """Per-GPF panel prices in increasing order; every input is a lower bound."""
    def __init__(self,records):
        self.val=[];self.mass=[0];self.cost=[0]
        for f,m in sorted(records):
            self.val.append(f);self.mass.append(self.mass[-1]+m)
            self.cost.append(self.cost[-1]+m*f)
    def remainder(self,lp,split):
        # Remove up to 'split' harmonic mass at the highest price.
        amount=max(0,self.mass[-1]-split)
        low=bisect_right(self.val,lp)
        if amount<=self.mass[low]:return 0
        g=bisect_left(self.mass,amount)
        cost=self.cost[g]-(self.mass[g]-amount)*self.val[g-1]
        return cost-self.cost[low]-(amount-self.mass[low])*lp
    def after_split(self,split):return max(0,self.mass[-1]-split)

@lru_cache(None)
def panels(mesh,seam):
    k=int(seam*mesh)
    assert F(k,mesh)==seam and 2*mesh<k<3*mesh
    starts=(2*mesh,k,3*mesh,6*mesh-k,4*mesh)
    out=[]
    for i in range(4):
        out.append(Face([(gate(min(v,6*mesh-v-1),mesh)[0],log_ratio(v+1,v)[0])
                        for v in range(starts[i],starts[i+1])]))
    return out

def split_two(mesh,steps,H):
    # v5's two faces, retaining its max-price removal for a like-for-like test.
    key=F(5,2);faces=panels(mesh,key);fm=gate(3,1)[1]
    best=[None]*3
    for j in range(steps):
        u=H*j//steps;x=up(H*(j+1),steps);y=H-u
        all_lo=sum(a.remainder(x,0) for a in faces[:2])
        all_cross=sum(a.remainder(x,0) for a in faces[2:])
        ilo=max(0,all_lo-x*max(0,fm-x));icross=max(0,all_cross-y*max(0,fm-x))
        R=[2*ilo-3*x*x,2*icross-6*x*y,2*(ilo+icross)-3*x*x-6*x*y]
        best=[r if v is None else min(v,r) for r,v in zip(R,best)]
    return best

def four_budget(mesh,steps,q,H):
    """Return a lower bound on 2(I−3P); H is a proposed total split-mass cap."""
    # Four exponent bands have LPF dividing line q and reciprocal right line 6−q.
    a,b,c,d=panels(mesh,q);f0,f1=gate(q.numerator,q.denominator)
    bottom=[H*i//steps for i in range(steps+1)]
    top=[up(H*(i+1),steps) for i in range(steps+1)]
    top[-1]=H
    best=None;indices=None
    # For exact total <H, add fictitious split budget to the final band. All
    # debit inequalities remain valid. The cross-only rectangle bans (B,D).
    # Repeated panel integral queries are shared over the entire mesh.
    area_a=[a.remainder(x,x) for x in top]
    area_b=[b.remainder(f1+x,x) for x in top]
    area_c=[[c.remainder(f1+y,z) for z in top] for y in top]
    area_d=[[d.remainder(x,z) for z in bottom] for x in top]
    wc=[c.after_split(z) for z in top];wb=[b.after_split(y) for y in top]
    for i in range(steps+1):
        x=top[i];prefix=max(0,f0-x)
        for j in range(steps+1-i):
            y=top[j]
            for k in range(steps+1-i-j):
                z=top[k]
                w=H-bottom[i]-bottom[j]-bottom[k]
                # Index by complementary step; w can exceed the integer lower
                # grid value by at most three ticks, paying an explicit loss.
                l=steps-i-j-k;extra=w-bottom[l]
                assert 0<=extra<=3
                I=area_a[i]+area_b[j]+area_c[j][k]+area_d[i][l]-extra*max(0,f1-x)
                I+=prefix*(wb[j]+wc[k])
                # Improve legal upper bounds using lower budgets in excluded bands.
                lo=bottom[i]+bottom[j];cross=bottom[k]+max(0,H-top[i]-top[j]-top[k])
                pair_lower=min((x+y)**2,(H-cross)**2)
                pair_cross=min((x+y)*z+x*w,(H-lo)*(H-cross)-bottom[j]*max(0,H-x-y-z))
                twice_pair=min(H*H,pair_lower+2*pair_cross)
                val=2*I-3*twice_pair
                if best is None or val<best:best,indices=val,[i,j,k,l]
    assert best is not None
    return best,indices

def single_tick(fn,den=100000):
    l,r=0,10000
    while r-l>1:
        m=(l+r)//2
        if fn(up(U*m,den))>0:l=m
        else:r=m
    return l

def coupled_root(mesh=8192):
    # J(H)= integral on [2,3] of (f(v)-H)_+*(1/v+1/(6-v)).
    # Outside the unique kink, the absolute second derivative is <4.
    # On the kink slab the function is 2-Lipschitz. Composite trapezoid
    # error on the whole interval is <=2/mesh^2, uniformly for our H.
    nodes=[]
    for j in range(2*mesh,3*mesh+1):
        a,b=gate(j,mesh);d=j*(6*mesh-j)*(2 if j in (2*mesh,3*mesh) else 1)
        w=6*mesh*U
        nodes.append((a,b,w//d,up(w,d)))
    eps=up(2*U*U,mesh*mesh)
    precision=10**9
    def psi(t):
        h0=t*U//precision;h1=up(t*U,precision)
        lo=sum(max(0,a-h1)*u for a,b,u,v in nodes)-eps
        hi=sum(max(0,b-h0)*v for a,b,u,v in nodes)+eps
        return 2*lo-3*h1*h1,2*hi-3*h0*h0
    # Derivative of cumulative worst loss is positive for every H<=1/25.
    cap=up(U,25);assert gate(14,5)[0]>cap and log_ratio(8,7)[0]>gate(3,1)[1]+cap
    assert psi(0)[0]>0>psi(precision//25)[1]
    frontier=[]
    for k in (0,1):
        lo,hi=0,precision//25
        while hi-lo>1:
            t=(lo+hi)//2
            if psi(t)[k]>0:lo=t
            else:hi=t
        frontier.append(lo if k==0 else hi)
    return dict(exponent_mesh=mesh,trapezoid_error_upper_ticks=eps,
                unique_relaxed_model_root_outward_billionths=frontier,
                strict_certified_liminf_h_lower=str(F(frontier[0],precision)),
                twice_margin_lower_ticks=psi(frontier[0])[0],
                twice_margin_upper_at_upper_root_tick=psi(frontier[1])[1])

def threshold():
    mesh=256;steps=512
    base={}
    for idx,key in enumerate(('lower_GPF','cross_GPF','union')):
        f=lambda H:split_two(mesh,steps,H)[idx]
        t=single_tick(f)
        base[key]=dict(strict_liminf_lower=str(F(t,100000)),twice_margin_lower_ticks=f(up(U*t,100000)))
    candidates=[]
    for split in (F(9,4),F(19,8),F(5,2),F(21,8),F(11,4)):
        t=single_tick(lambda H:four_budget(mesh,24,split,H)[0])
        candidates.append((t,split))
    _,seam=max(candidates);fine=64
    f=lambda H:four_budget(mesh,fine,seam,H)[0]
    t=single_tick(f);margin,cell=four_budget(mesh,fine,seam,up(U*t,100000))
    assert margin>0
    return dict(evidence_class='asymptotic_zero_pnt_proof',strict_conditional=True,assumption='eventually T>=-C/2 on the full D^6 oriented carrier',
                dyadic_scale=U,margin_scale=U*U,exponent_mesh=mesh,prior_method_cells=steps,
                two_face=base,four_budget_seams_coarse=[[str(q),v] for v,q in candidates],
                optimized_seam=str(seam),four_budget_steps=fine,cells_visited=comb(fine+3,3),
                four_budget_strict_liminf_h_lower=str(F(t,100000)),four_budget_twice_margin_lower_ticks=margin,
                reusable_both_arms=coupled_root(),
                lowest_cell_indices=cell,all_inert_I_lower_ticks=sum(p.remainder(0,0) for p in panels(mesh,seam)))

if __name__=='__main__':
    import json
    print(json.dumps(threshold(),indent=2))
