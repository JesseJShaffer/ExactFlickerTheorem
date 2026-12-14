"""Run 16 finite EFT closure probes. Run from the project with python3 -B."""
import bisect
import hashlib
import importlib.util
import json
import math
import multiprocessing
import os
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np
from mpmath import mp

LAB = Path(__file__).resolve().parent
PRIOR = LAB.parent / "Run15B_ExactClosure_WeightedCDF_DeepStrip_Lab"
OLD_DIGEST = "7964c439b1bd9afa4cadc83d0840b8812b017c8c6f83c323512025cdfda5fe8e"
spec = importlib.util.spec_from_file_location("run15b", next(PRIOR.glob("probe_*.py")))
old = importlib.util.module_from_spec(spec)
spec.loader.exec_module(old)
H = 262144
CUTS = (65536, H, 2*H)
DIMS = (16,32,64,128,256)
DELTAS = ("0.005","0.01","0.05","0.10","0.25")
RAILS = (1,5,7,11)


def canonical(obj):
    return json.dumps(obj,sort_keys=True,separators=(",",":"),allow_nan=False).encode()


def tile(lo, hi, fit=None):
    data = [(n,p,k) for n,p,k in POWERS if lo<n<=hi and p>=5]
    n,p,k = np.array(data).T
    angle = np.array([ANGLES[int(source)] for source in p])*k
    weight = np.log(p)/np.sqrt(n)*np.exp(-2*n/hi)
    prime = k==1
    if fit is None:
        sites = n[prime]
        cdf = np.cumsum(weight[prime]); cdf /= cdf[-1]
    else:
        sites,cdf,recurrence = fit
    local = (n-lo)*(5000/(hi-lo))
    rank = np.searchsorted(sites,local,side="right")
    x = np.cos(np.pi*np.r_[0,cdf][rank])
    polys = [np.ones(len(n))]
    mu = weight[prime]/sum(weight[prime])
    steps=[]
    for degree in range(7):
        v = polys[-1]
        alpha = np.dot(mu,x[prime]*v[prime]**2) if fit is None else recurrence[degree][0]
        u = (x-alpha)*v
        if degree:
            u -= steps[-1][1]*polys[-2]
        beta = math.sqrt(np.dot(mu,u[prime]**2)) if fit is None else recurrence[degree][1]
        polys.append(u/beta); steps.append((alpha,beta))
    return (angle,np.array(polys).T,weight,prime),(sites,cdf,steps)


def features(data,m):
    phi,pol,w,prime=data
    az=np.exp(1j*np.outer(phi,np.arange(1,m//4+1)))
    basis=np.sqrt(w)[:,None]*az
    def block(start):
        return (basis[:,:,None]*pol[:,None,start:start+4]).reshape(len(pol),m)
    return block(0),block(4),prime


def right_inverse_r(x):
    _,r=np.linalg.qr(x,mode="reduced")
    # Fix QR gauge so the highest original harmonic has positive real coefficient.
    d=np.diag(r); r=(d.conj()/abs(d))[:,None]*r
    return np.linalg.solve(r,np.eye(len(r)))


def part_a():
    train,fit=tile(0,5000)
    tests=[tile(5000,hi,fit)[0] for hi in (10000,65536)]
    rows=[]; replay=None
    for m in DIMS:
        low,high,prime=features(train,m)
        if m==32:
            alias=np.linalg.lstsq(low,high,rcond=None)[0]
            i,j=np.unravel_index(np.argmax(abs(alias)),alias.shape)
            replay={"M":32,"mer_peak":float(abs(alias[i,j])),"mode":[[int(i//4+1),int(i%4)],[int(j//4+1),int(j%4+4)]]}
            assert replay["mode"]==[[1,1],[7,5]] and abs(replay["mer_peak"]-.12052958465442513)<1e-12
        # Train on prime rows. Retain the physical masked power channel exactly.
        for measure,fit_rows in (("prime",prime.copy()),("all",np.ones(len(low),dtype=bool))):
            L=right_inverse_r(low[fit_rows])
            fitlow=low@L
            proj=fitlow[fit_rows].conj().T @ high[fit_rows]
            U=right_inverse_r(high[fit_rows]-fitlow[fit_rows]@proj)
            for (lo,hi),data in zip(((0,5000),(5000,10000),(5000,65536)),[train,*tests]):
                raw,hi_raw,prime=features(data,m)
                e=raw@L
                mer=(hi_raw-e@proj)@U
                pp=e*(~prime)[:,None]
                # The fit is frozen. Only the receiving tile's left inverse is local.
                q,r=np.linalg.qr(e,mode="reduced")
                dual=np.linalg.solve(r,q.conj().T)
                each=[dual@mer,dual@pp]
                combined=np.hstack(each)
                idx,col=np.unravel_index(np.argmax(abs(combined)),combined.shape)
                j=col%m
                singular=np.linalg.svd(e[prime],compute_uv=False)
                kappa=float((singular[0]/singular[-1])**2)
                err=float(np.max(abs(dual@e-np.eye(m))))
                maximum=float(np.max(abs(combined)))
                rows.append({"M":m,"fit_measure":measure,"tile":[lo,hi],"prime_rows":int(sum(prime)),"power_rows":int(sum(~prime)),
                             "kappa":kappa,"kappa_over_wall":kappa/(576*m*m),"dual_error":err,
                             "mer_max":float(np.max(abs(each[0]))),"pp_max":float(np.max(abs(each[1]))),
                             "combined_max":maximum,"combined_fro":float(np.linalg.norm(combined)),
                             "peak_source":"meridian" if col<m else "power","peak_mode":[[int(idx//4+1),int(idx%4)],
                                     [int(j//4+1),int(j%4+(4 if col<m else 0))]],
                             "gate":bool(kappa<576*m*m and err<1e-12 and maximum<.10)})
    return {"replay":replay,"rows":rows,"raw_frozen_cdf_rank_upper_bound":{str(m):m//4 for m in DIMS},
            "measure_gates":{measure:all(x["gate"] for x in rows if x["fit_measure"]==measure) for measure in ("prime","all")},
            "gate":any(all(x["gate"] for x in rows if x["fit_measure"]==measure) for measure in ("prime","all"))}


def fixed(z):
    return int(mp.nint(z.real*PREC)),int(mp.nint(z.imag*PREC))


def mul(a,b):
    x,y=a; u,v=b
    return (x*u-y*v)//PREC,(x*v+y*u)//PREC


def scalar(a): return int(mp.nint(a*PREC))


def packs(channel):
    """Independent prime and archimedean sides sharing only the chosen Gaussian parameters."""
    mp.dps=70
    chi=old.CHARS[channel]; par=int(channel=="m4")
    zeros=[mp.mpf(v) for v in PREV["B"][channel]["ordinates"]]
    spectral=[mp.mpc(".5",g) for g in zeros]
    fun=mp.zeta if channel=="zeta" else lambda s:mp.dirichlet(s,chi)
    spectral=[+mp.findroot(fun,s) for s in spectral]
    zeros=[s.imag for s in spectral]
    zero_err=max(abs(fun(s)) for s in spectral)
    assert zero_err<mp.mpf("1e-48") and all(s.real==mp.mpf(".5") for s in spectral)
    alpha=mp.mpf({"m4":"2","p12":"1.5","zeta":"3"}[channel])
    g=zeros[0]; gap=zeros[1]-g; shift=mp.pi/gap
    # Nested M=8/16/32, preserving both signs at each node.
    params=[(sign,j,x) for j,x in [(0,-1),(0,1),(1,0),(2,0),*[(a,0) for a in range(4,16)]]
            for sign in (-1,1)]
    freq=[sign*(g+j*gap) for sign,j,_ in params]; space=[x*shift for _,_,x in params]
    def key(i,j):
        a,k,x=params[i]; b,l,y=params[j]
        return (abs(x-y), (a+b)//2, a*k+b*l)
    keys=sorted({key(i,j) for i in range(32) for j in range(i,32)})
    # Cosine is even, sine odd. Only the requested harmonic keys are accumulated.
    # Canonical conjugation also merges +/- mean frequencies.
    def positive_key(d,a,b):
        if a*g+b*gap/2<0: return (d,-a,-b),-1
        return (d,a,b),1
    orient={k:positive_key(*k) for k in keys}
    terms=sorted({o[0] for o in orient.values()})
    sums={k:[0,0] for k in terms}
    wfreq=sorted({(a,b) for _,a,b in terms})
    snapshots=[]; cut_idx=0
    for n,p,order in POWERS:
        while cut_idx<len(CUTS) and n>CUTS[cut_idx]:
            snapshots.append({k:mp.mpc(*v)/PREC**2 for k,v in sums.items()}); cut_idx+=1
        c=chi[n%len(chi)]
        if not c: continue
        y=mp.log(n)
        v=2*c*mp.log(p)/mp.sqrt(n)*mp.exp(-alpha*y*y/2)
        e1=mp.exp(alpha*shift*y)
        axial=[(scalar(v),0)]
        for e in (e1,e1*e1):
            axial.append((scalar(v*(e+1/e)/2),scalar(-v*(e-1/e)/2)))
        root=fixed(mp.exp(1j*gap*y/2))
        phases=[(PREC,0)]
        for _ in range(30): phases.append(mul(phases[-1],root))
        node=fixed(mp.exp(1j*g*y))
        phase={}
        for a,b in wfreq:
            cx,sx=phases[abs(b)]
            if b<0: sx=-sx
            if a==1: cx,sx=mul(node,(cx,sx))
            elif a==-1: cx,sx=mul((node[0],-node[1]),(cx,sx))
            phase[(a,b)]=(cx,sx)
        for term in terms:
            d,a,b=term; cx,sx=phase[(a,b)]; ch,sh=axial[d]
            sums[term][0]+=ch*cx; sums[term][1]+=sh*sx
    while len(snapshots)<len(CUTS):
        snapshots.append({k:mp.mpc(*v)/PREC**2 for k,v in sums.items()})
    # Local trapezoid on the real t-axis, symmetric digamma grid, separate from the zeros.
    step=mp.mpf(".035"); cutoff=mp.sqrt(340*alpha)
    grid=int(mp.ceil((max(abs(w) for w in freq)+cutoff)/step))+2
    dig=[mp.re(mp.digamma((mp.mpf(".5")+par+1j*j*step)/2)) for j in range(grid+1)]
    arch={}
    for a,b in wfreq:
        mean=a*g+b*gap/2
        lo=int(mp.floor((mean-cutoff)/step)); hi=int(mp.ceil((mean+cutoff)/step))
        j=np.arange(lo,hi+1)
        torus=[dig[abs(int(i))] for i in j]
        gauss=mp.exp(-(lo*step-mean)**2/(2*alpha))
        ratio=mp.exp(-(step*(lo*step-mean)+step**2/2)/alpha); mult=mp.exp(-step**2/alpha)
        for i in range(len(torus)):
            torus[i]*=gauss
            gauss*=ratio; ratio*=mult
        for d in (0,1,2):
            if (d,a,b) not in sums: continue
            phase=mp.exp(1j*d*shift*lo*step); tick=mp.exp(1j*d*shift*step)
            total=mp.mpc(0)
            for val in torus:
                total+=val*phase; phase*=tick
            arch[(d,a,b)]=total*step/(2*mp.pi)
    def phi(r):
        return mp.matrix([(2*mp.pi/alpha)**mp.mpf(".25")*mp.exp(-(r-w)**2/(4*alpha)+1j*(r-w)*x)
                          for x,w in zip(space,freq)])
    F=mp.matrix(32,110)
    for j,z in enumerate(zeros):
        for side in (0,1):
            for i,v in enumerate(phi(z if side==0 else -z)): F[i,2*j+side]=v
    Z=F*F.H
    fp,fm=phi(mp.j/2),phi(-mp.j/2)
    pole=fp*fm.H+fm*fp.H if channel=="zeta" else mp.matrix(32)
    W=[mp.matrix(32) for _ in CUTS]
    for i in range(32):
        for j in range(i,32):
            k,sign=orient[key(i,j)]
            sign*=1 if space[i]>=space[j] else -1
            def reflect(z): return z if sign==1 else mp.conj(z)
            dw=freq[i]-freq[j]; dx=space[i]-space[j]
            g0=mp.exp(-alpha*dx**2/2-dw**2/(8*alpha)-1j*dw*(space[i]+space[j])/2)
            pref=mp.sqrt(2*mp.pi/alpha)*mp.exp(-dw**2/(8*alpha)-1j*(freq[i]*space[i]-freq[j]*space[j]))
            A=mp.log(len(chi)/mp.pi)*g0+pref*reflect(arch[k])+pole[i,j]
            for matrix,snapshot in zip(W,snapshots):
                value=A-g0*reflect(snapshot[k]); matrix[i,j]=value; matrix[j,i]=mp.conj(value)
    return zeros,zero_err,alpha,phi,Z,W


def part_b(channel):
    zeros,err,alpha,phi,Z,matrices=packs(channel)
    nodes,mix=old.weighted_lift(PRIMES)
    mp.dps=70
    rows=[]
    for m in (8,16,32):
        T=mp.matrix(m)
        for i in range(m):
            for j in range(4): T[i,4*(i//4)+j]=mix[i%4][j]
        def transform(mat): return T*mat[:m,:m]*T.H
        z=transform(Z)
        sweep=[]
        for cut,mat in zip(CUTS,matrices):
            w=transform(mat)
            sweep.append({"n_cut":cut,"W_minus_Z":float(max(abs(x) for x in w-z))})
        lam=mp.eighe(w,eigvals_only=True)[0]
        def pert(d):
            delta=mp.matrix(m)
            for g in (zeros[0],-zeros[0]):
                a=T*phi(g+mp.j*d)[:m,:]; b=T*phi(g-mp.j*d)[:m,:]
                delta+=a*b.H+b*a.H
            return w+delta
        signs={d:float(mp.eighe(pert(mp.mpf(d)),eigvals_only=True)[0]) for d in DELTAS}
        # Binary64 only locates the bracket. Recompute both signed endpoints at 70 dps.
        negative=next((float(d) for d in DELTAS if signs[d]<0),None)
        bracket=None
        if negative is not None and lam>0:
            b=negative; a=max([0.]+[float(d) for d in DELTAS if float(d)<b and signs[d]>=0])
            wn=np.array(w.tolist(),complex)
            # Use vectorized Gaussian evaluations with the same physical parameters.
            g=float(zeros[0]); step=float(zeros[1]-zeros[0])
            params=[(sign,j,x) for j,x in [(0,-1),(0,1),(1,0),(2,0),*[(a,0) for a in range(4,16)]] for sign in (-1,1)][:m]
            f=np.array([sgn*(g+j*step) for sgn,j,_ in params]); shifts=np.array([x*math.pi/step for _,_,x in params])
            tm=np.array(T.tolist(),complex)
            def screen(d):
                mat=wn.copy()
                for center in (g,-g):
                    def pulse(v):
                        h=center+v-f
                        return tm@((2*math.pi/float(alpha))**.25*np.exp(-h*h/(4*float(alpha))+1j*h*shifts))
                    p,q=pulse(1j*d),pulse(-1j*d)
                    mat+=np.outer(p,q.conj())+np.outer(q,p.conj())
                return np.linalg.eigvalsh(mat)[0]
            for _ in range(24):
                mid=(a+b)/2
                if screen(mid)<0: b=mid
                else: a=mid
            # Expand by the locator resolution to absorb double rounding at a near-zero eigenvalue.
            a=max(0,a-1e-8); b+=1e-8
            va=mp.eighe(pert(mp.mpf(str(a))),eigvals_only=True)[0]
            vb=mp.eighe(pert(mp.mpf(str(b))),eigvals_only=True)[0]
            assert va>0 and vb<0
            bracket={"delta_lo":a,"delta_hi":b,"lambda_lo":float(va),"lambda_hi":float(vb)}
        rows.append({"M":m,"alpha":float(alpha),"lambda_on":float(lam),"deltas":signs,"threshold":bracket,"cutoffs":sweep,
                     "gate":bool(lam>0 and sweep[-1]["W_minus_Z"]<1e-25 and all(signs[d]<0 for d in DELTAS[1:]))})
    return channel,{"verified_ordinates":len(zeros),"max_L_residual":float(err),"max_real_deviation":0.0,
                    "cdf_lift_addresses":nodes,"spans":rows,"gate":all(x["gate"] for x in rows)}


GRID_CHARS={"principal":tuple(int(i in RAILS) for i in range(12)),
            "m3":old.CHARS["m3"],"m4":old.CHARS["m4"],"p12":old.CHARS["p12"]}


def scalar_interval(b,transitions,initial):
    state=initial
    for address,new in transitions:
        if address>b: break
        state=new
    return state


def phase_row(row,addresses):
    """Forecast every prime cutoff from L_{>3}; decide only when its disk clears the boundary."""
    sig,t,label=row["sigma"],row["t"],row["chi"]
    p=np.asarray(PBASE[2:]); chi=GRID_CHARS[label]
    s=complex(float(sig),float(t))
    z=np.array(chi)[p%len(chi)]*np.exp(-s*np.log(p))
    L=mp.dirichlet(mp.mpc(sig,t),chi)
    initial=complex(L)
    for small in (2,3): initial*=1-chi[small%len(chi)]*small**(-s)
    ix=np.searchsorted(p,addresses,side="right")
    lanes=[p%12==rail for rail in RAILS]
    def cumulative(v):
        return np.r_[0j,sum(np.cumsum(np.where(lane,v,0j)) for lane in lanes)]
    def classify(v): return np.abs(v-1)<1
    first=cumulative(z)
    finite=first[-1]-first[ix]
    preds={"finite_D_only":classify(np.exp(finite))}
    series=np.zeros_like(z); term=np.ones_like(z)
    # A zero order records an undecided cell. Truth data enter only after predictions freeze.
    order=np.zeros(len(p)+1,dtype=int)
    decision=np.zeros(len(p)+1,dtype=bool)
    positive_radius=abs(z)
    for k in range(1,49):
        term=term*z
        series+=term/k
        if k not in (1,2,4,8,12,16,24,32,48):
            continue
        forecast=initial*np.exp(-cumulative(series))
        if k in (1,2,4):
            preds["forward_order_"+str(k)]=classify(forecast[ix])
        remainder=np.r_[0.,np.cumsum(positive_radius**(k+1)/((k+1)*(1-positive_radius)))]
        guard=1e-9
        radius=abs(forecast)*np.expm1(remainder)+guard
        distance=abs(forecast-1)
        newly=(order==0)&(abs(distance-1)>radius)
        decision[newly]=distance[newly]<1
        order[newly]=k
        if k>=4 and np.all(order): break
    covered=order!=0
    # Separate verification against the high precision canonical product transitions.
    coords=np.r_[3,p]
    truth=np.full(len(coords),row["start_inside"],dtype=bool)
    for b,inside in row["transitions"]: truth[np.searchsorted(coords,b):]=inside
    wrong=int(np.sum((decision!=truth)&covered))
    hist={int(v):int(n) for v,n in zip(*np.unique(order,return_counts=True))}
    return preds,decision[ix],covered[ix],{"wrong":wrong,"unclassified":int(sum(~covered)),
                                          "cells":len(coords),"order_hist":hist}

def compare(grid,addresses):
    mp.dps=60
    states=np.array([[scalar_interval(b,r["transitions"],r["start_inside"]) for b in addresses] for r in grid])
    mixed=np.any(states!=states[0],axis=0)
    payloads=[phase_row(r,addresses) for r in grid]
    predrows=[p[0] for p in payloads]
    detail={}
    for method in predrows[0]:
        pred=np.array([u[method] for u in predrows])
        def heterogeneous(group):
            return np.any(group & states,axis=0) & np.any(group & ~states,axis=0)
        unresolved=heterogeneous(pred)|heterogeneous(~pred)
        mistakes=np.argwhere(pred!=states)
        example=None
        if len(mistakes):
            i,j=mistakes[0]
            example={k:grid[i][k] for k in ("chi","sigma","t")}
            example.update(B=int(addresses[j]),predicted_inside=bool(pred[i,j]),inside=bool(states[i,j]))
        detail[method]={"mixed_remaining":int(sum(unresolved)),"mixed_reduction":int(sum(mixed)-sum(unresolved)),
                        "true_inside":int(np.sum(pred&states)),"true_outside":int(np.sum(~pred&~states)),
                        "false_inside":int(np.sum(pred&~states)),"false_outside":int(np.sum(~pred&states)),"example":example}
    hist={}
    for _,_,_,v in payloads:
        for k,n in v["order_hist"].items(): hist[k]=hist.get(k,0)+n
    calls=np.array([v[1] for v in payloads])
    covered=np.array([v[2] for v in payloads])
    # Unclassified cells count against resolution on a mixed address.
    unsure=np.any(~covered,axis=0)&mixed
    unresolved=heterogeneous(calls&covered)|heterogeneous(~calls&covered)|unsure
    adaptive={"mixed_remaining":int(sum(unresolved)),"mixed_reduction":int(sum(mixed)-sum(unresolved)),
              "address_grid_errors":int(np.sum(covered&(calls!=states))),"all_prime_cutoff_cells":sum(v[3]["cells"] for v in payloads),
              "all_prime_cutoff_errors":sum(v[3]["wrong"] for v in payloads),"all_unclassified":hist.get(0,0),
              "all_order_histogram":{str(k):v for k,v in sorted(hist.items())}}
    return {"rows":len(grid),"addresses":len(addresses),"scalar_mixed":int(sum(mixed)),"methods":detail,"adaptive":adaptive}


def c_scan(task):
    """High precision fixed-point Euler products and four physical prime-rail prefix sums."""
    sig,t=task; mp.dps=70
    s=mp.mpc(sig,t); factors=[fixed(mp.exp(-s*mp.log(p))) for p in PBASE]
    rows=[]
    for name,chi in GRID_CHARS.items():
        value=fixed(mp.dirichlet(s,chi)); rail=[(0,0) for _ in RAILS]
        prev=None; first=None; changes=[]; last_bad=None; start_inside=None
        saved={}; minmargin=None
        for i,(p,z) in enumerate(zip(PBASE,factors)):
            c=chi[p%len(chi)]
            if c:
                a,b=c*z[0],c*z[1]
                value=mul(value,(PREC-a,-b))
                if p>3:
                    j=RAILS.index(p%12); x,y=rail[j]; rail[j]=(x+a,y+b)
            if p<3: continue
            radius=(value[0]-PREC)**2+value[1]**2; inside=radius<PREC*PREC
            margin=abs(radius-PREC*PREC)
            minmargin=margin if minmargin is None else min(minmargin,margin)
            nextp=PBASE[i+1] if i+1<len(PBASE) else H+1
            if p==3: start_inside=inside
            if inside and first is None: first=p
            if not inside: last_bad=nextp-1
            change=prev is not None and inside!=prev
            if change: changes.append([p,inside])
            if change or any(p<=j<nextp for j in (3,101,769,17569,17573,50000,H)):
                saved[p]=(value,rail.copy())
            prev=inside
        end=mp.mpc(*value)/PREC
        samples=[]
        for p,(v,sums) in saved.items():
            here=mp.mpc(*v)/PREC
            d=[mp.mpc(x-a,y-b)/PREC for (x,y),(a,b) in zip(rail,sums)]
            inverse=here/end
            def textz(z): return [mp.nstr(z.real,48),mp.nstr(z.imag,48)]
            samples.append({"p":p,"D_rails":{str(q):textz(v) for q,v in zip(RAILS,d)},"D_sum":textz(sum(d)),
                            "canonical_radius":mp.nstr(abs(here-1),48),
                            "finite_inverse_radius":mp.nstr(abs(inverse-1),48),"finite_filter_radius":mp.nstr(abs(1/inverse-1),48)})
        nx=(2*s.real-1)/abs(s)**2
        for k in (2,3,5):
            u=1-1/(k*s)
            assert abs(1/mp.mpf(k)**2-abs(u-1+mp.mpf(1)/k)**2-nx/k**2)<mp.mpf("1e-55")
        cap=lambda B: mp.mpf(B)**(1-2*s.real)/(2*(1-2**(-s.real))*(2*s.real-1))
        rows.append({"chi":name,"sigma":sig,"t":t,"first_entry":first,"start_inside":start_inside,"transitions":changes,
                     "re_exits":sum(not flag for _,flag in changes),"last_outside_integer":last_bad,
                     "B_ub":None if last_bad==H else (3 if last_bad is None else last_bad+1),
                     "outside_at_H":not prev,"min_threshold_margin_squared":minmargin/PREC**2,
                     "newtonian_margin_k2":float(nx/4),"Sge2_abs_bound_H":float(cap(H)),
                     "Sge2_abs_bound_3":float(cap(3)),"samples":samples})
    return rows


def cross_check(args):
    """Direct canonical products and two-endpoint Möbius inversion at independent precision."""
    row,b=args; mp.dps=68
    s=mp.mpc(row["sigma"],row["t"]); chi=GRID_CHARS[row["chi"]]
    chi_id=row["chi"]; old.CHARS[chi_id]=chi
    first=mp.dirichlet(s,chi); val=first; finite_log=mp.mpc(0); rail={r:mp.mpc(0) for r in RAILS}
    old.SCALE=10**67
    factors=[]; hb=None; at_b=None
    for p in PBASE:
        base=mp.power(p,-s); z=chi[p%len(chi)]*base; val*=1-z
        factors.append(old.fixed(base))
        if p<=b: at_b=val
        else:
            finite_log+=-mp.log1p(-z)-z
            rail[p%12]+=z
    cut_idx=bisect.bisect_right(PBASE,b)
    def mob(cut,seq,fs):
        old.PRIMES=seq; old.LIMIT=cut
        return old.higher_terminal(s,chi_id,fs,{})
    hb,eb=mob(b,PBASE[:cut_idx],factors[:cut_idx]); hh,eh=mob(H,PBASE,factors)
    # For a small cutoff the order-19 remainder can dominate. Keep the exact bound.
    err=abs(hb-hh-finite_log)
    assert err<eb+eh+mp.mpf('1e-55')
    sample=next(v for v in row["samples"] if v["p"]==PBASE[cut_idx-1])
    diff=max(abs(rail[r]-mp.mpc(*sample["D_rails"][str(r)])) for r in RAILS)
    direct_err=abs(abs(at_b-1)-mp.mpf(sample["canonical_radius"]))
    assert max(diff,direct_err)<mp.mpf('1e-43')
    return {"chi":chi_id,"sigma":row["sigma"],"t":row["t"],"B":b,
            "canonical_radius":mp.nstr(abs(at_b-1),63),"terminal_radius":mp.nstr(abs(val-1),63),
            "mobius_higher_center":[mp.nstr(hb.real,55),mp.nstr(hb.imag,55)],
            "mobius_order19_remainder_B":float(eb),"mobius_order19_remainder_H":float(eh),
            "mobius_vs_finite_log_difference":float(err),"rail_sum_difference":float(diff),
            "cached_radius_difference":float(direct_err)}


def address_set(rows):
    return sorted({3,101,769,50000,H}.union(b for row in rows for b,_ in row["transitions"]))


def prefix_and_power_ledger():
    head=[p for p in PRIMES if p<=6]
    rad=math.prod(head)
    assert rad==30 and math.factorial(6)==24*rad
    # Physical prefix and a translated copy, with the complete signed divisor expansion.
    tot=0
    for n in range(1,2*old.ANCHOR+1):
        indicator=math.prod(1-old.b_pulse_z(p,n) for p in head)
        inc=sum((-1)**mask.bit_count()*old.b_pulse_z(math.prod(head[j] for j in range(len(head)) if mask&(1<<j)),n)
                for mask in range(1<<len(head)))
        assert inc==indicator; tot+=inc
    bins={str(r):{} for r in RAILS}
    for n,p,k in POWERS:
        assert p**k==n
        u=n//p
        assert 1+n*n-p*p-u*u==(p*p-1)*(u*u-1)
        assert (1+n*n>p*p+u*u)==(k>=2)
        if p>3:
            bin=bins[str(p%12)]; bin[str(k)]=bin.get(str(k),0)+1
    return {"factorial_anchor":old.ANCHOR,"primorial":rad,"cofactor":24,"next_prime":PRIMES[len(head)],
            "two_wave_coprime_slots":tot,"power_degrees_by_source_rail":bins,"outer_lobe_rows":len(POWERS)}


def main():
    global PRIMES,POWERS,ANGLES,PBASE,PREV,PREC
    assert os.environ.get("OPENBLAS_NUM_THREADS")=="1"
    started=time.monotonic()
    PREC=10**72
    assert hashlib.sha256(Path(old.__file__).read_bytes()).hexdigest()=="6b964424b7bc43a08030809a2bcd25533a310854419623ae1bb4f265cfaf0e04"
    PREV=json.loads(next(PRIOR.glob("receipt_*.json")).read_text())["results"]
    assert hashlib.sha256(canonical(PREV)).hexdigest()==OLD_DIGEST
    old.LIMIT=max(CUTS)
    PRIMES,POWERS,counts=old.carrier()
    ANGLES=old.rail_angles(PRIMES)
    counts["four_rail_decompositions"]=len(ANGLES)
    ledger=prefix_and_power_ledger()
    counts["lemniscate_power_rows"]=ledger["outer_lobe_rows"]
    PBASE=PRIMES[:bisect.bisect_right(PRIMES,H)]
    with ProcessPoolExecutor(max_workers=7,mp_context=multiprocessing.get_context("fork")) as pool:
        jobs=[pool.submit(part_b,ch) for ch in ("zeta","m4","p12")]
        scans=[pool.submit(c_scan,(sig,t)) for sig in ("0.55","0.52","0.51") for t in ("10","100","1000")]
        a=part_a()
        rows=[row for job in scans for row in job.result()]
        worst15=next(x for x in rows if (x["chi"],x["sigma"],x["t"])==("m3","0.52","1000"))
        assert (worst15["B_ub"],worst15["re_exits"])==(17573,37)
        worst51=max((x for x in rows if x["sigma"]=="0.51"),key=lambda x:(x["outside_at_H"],
                    x["last_outside_integer"] or 0,max([0]+[b for b,state in x["transitions"] if not state])))
        def boundaries(row):
            return sorted({max([3]+[b for b,inside in row["transitions"] if not inside]),row["B_ub"] or H})
        worst51_finite=max((x for x in rows if x["sigma"]=="0.51" and not x["outside_at_H"]),key=lambda x:x["B_ub"])
        worst_rows=[worst15,worst51]
        if worst51_finite is not worst51:
            worst_rows.append(worst51_finite)
        checks=[pool.submit(cross_check,(row,b)) for row in worst_rows for b in boundaries(row)]
        old_scoring=compare(PREV["C"],address_set(PREV["C"]))
        assert old_scoring["scalar_mixed"]==157 and old_scoring["addresses"]==190
        scoring=compare(rows,address_set(rows))
        verified=[j.result() for j in checks]
        b=dict(job.result() for job in jobs)
    counts["precision_checked_roots"]=sum(v["verified_ordinates"] for v in b.values())
    counts["joint_tile_checks"]=len(a["rows"]); counts["phase_rows"]=len(rows); counts["mobius_cross_checks"]=len(verified)
    methods=(old_scoring,scoring)
    phase_clean=all(sco["methods"]["forward_order_4"]["false_inside"]==0 and
                    sco["methods"]["forward_order_4"]["false_outside"]==0 for sco in methods)
    adaptive_ok=all(sc["adaptive"]["all_prime_cutoff_errors"]==0 and sc["adaptive"]["all_unclassified"]==0 for sc in methods)
    result={"tier":"C","carrier":ledger,"parent_results_sha256":OLD_DIGEST,"A":a,"B":b,
            "C":{"horizon":H,"rows":rows,"old_grid":old_scoring,"new_grid":scoring,"cross_checks":verified,
                 "crosscheck_worst_051":[worst51["chi"],worst51["t"]],"gate":adaptive_ok,"fixed_order4_gate":phase_clean},
            "gates":{"A":a["gate"],"B":all(v["gate"] for v in b.values()),"C_fixed_order4":phase_clean,"C_adaptive_finite":adaptive_ok,
                     "C_finite_replay_crosschecks":True},"native_operator_receipts":dict(counts)}
    assert all(type(v) is int and v>0 for v in counts.values())
    digest=hashlib.sha256(canonical(result)).hexdigest()
    receipt={"all_checks_ok":True,"native_operator_receipts":dict(counts),"results":result,"results_sha256":digest}
    (LAB/"receipt_r16_joint2d_nodeweil_phasec3.json").write_text(json.dumps(receipt,sort_keys=True,indent=2,allow_nan=False)+"\n")
    print(json.dumps({"results_sha256":digest,"elapsed_seconds":round(time.monotonic()-started,3),
                      "gates":result["gates"]}),flush=True)


if __name__=="__main__":
    main()
