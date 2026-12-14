"""Run 16B, isolated Tier C experiment. Run with python3 -B."""
import hashlib
import importlib.util
import json
import math
import sys
from fractions import Fraction
from pathlib import Path

import mpmath as mp
import numpy as np

HERE = Path(__file__).resolve().parent
RESEARCH = HERE.parent

from decimal import Decimal as Dec, localcontext
from concurrent.futures import ProcessPoolExecutor


def a_w2():
    name = "r16b_archived_w2"
    file = next(RESEARCH.glob("Run14B_FullFrontier*/probe_*w2*.py"))
    spec = importlib.util.spec_from_file_location(name, file)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


def a_moments(family, w2):
    """Rebuild W2's positive discrete quadrature measure before Jensen scaling."""
    panels = list(map(mp.mpf, ("0",".25",".6","1","1.4","1.8","2.2","2.8","3.5","4.3","5.2","6.2")))
    points, weights = w2.build_composite_gl_nodes(panels, 6, mp.mp.prec)
    lattice = w2.build_exact_lattice_norm_counts(90, w2.NativeOperatorReceipts())
    support = lattice[0] if family == "zeta_Qi" else lattice[1]
    data = []
    for u, w in zip(points, weights):
        eu = mp.exp(u)
        value = mp.mpf(0)
        if family == "xi":
            for m in range(1,20):
                x = mp.pi*m*m*eu**2
                if x > 260 and m > 1:
                    break
                value += (4*x*x-6*x)*mp.exp(-x)
            value *= 2
        else:
            scale = mp.pi if family == "zeta_Qi" else 2*mp.pi/mp.sqrt(3)
            for norm, mult in support:
                x = scale*norm*eu
                if x > 260 and norm > 1:
                    break
                value += mult*x*(x-2)*mp.exp(-x)
            value *= mp.mpf(2)/(4 if family == "zeta_Qi" else 6)
        mass = w*mp.sqrt(eu)*value
        # Discard only weights below representable needs, for positive moment
        # orders up to 200 on W2's bounded quadrature panel.
        if mass > mp.mpf("1e-390"):
            data.append((Dec(mp.nstr(u,80)),Dec(mp.nstr(mass,80))))
    u = np.array([x for x,_ in data], dtype=object)
    w = np.array([x for _,x in data], dtype=object)
    wt = w.copy()
    moments = []
    for k in range(201):
        moments.append(sum(wt))
        wt *= u
    return u,w,moments


def a_stieltjes(u, w, count):
    """Stieltjes applied to positive quadrature, equivalent to shifted Hankel products."""
    w = w/sum(w)
    prev, cur = np.zeros(len(u),dtype=int), np.ones(len(u),dtype=int)
    a,b = [],[]
    for k in range(count):
        b.append(sum(w*u*cur*cur))
        v = (u-b[-1])*cur
        if k:
            v -= a[-1]*prev
        a.append(sum(w*v*v).sqrt())
        prev,cur = cur,v/a[-1]
    return a,b


def a_basis(a, b, size):
    """Rows expand Jacobi polynomials in monomials; inverse rows expand x^j."""
    work = np.longdouble
    av = np.array([str(x) for x in a],dtype=work)
    bv = np.array([str(x) for x in b],dtype=work)
    C, inv = (np.eye(size,dtype=work) for _ in range(2))
    for j in range(size-1):
        v = -bv[j]*C[j]
        v[1:] += C[j,:-1]
        if j:
            v -= av[j-1]*C[j-1]
        C[j+1] = v/av[j]
        z = bv*inv[j]
        z[1:] += av[:-1]*inv[j,:-1]
        z[:-1] += av[:-1]*inv[j,1:]
        inv[j+1] = z
    return C,inv


def a_matrices(gamma, m, n):
    """Mean-centered, diagonally equilibrated W2 Bezoutian, of actual order m."""
    scale = gamma[n+m-1]/gamma[n+m]
    p = [math.comb(m,j)*gamma[n+j]/gamma[n]*scale**j for j in range(m+1)]
    h = [sum(((-1)**(j-k))*math.comb(j,k)*p[j] for j in range(k,m+1)) for k in range(m+1)]
    q = [h[j+1]*(j+1)/m for j in range(m)]+[Dec(0)]
    B = np.zeros((m,m),dtype=object)
    for j in range(m):
        for i in range(j,m):
            v = h[i+1]*q[j]-h[j]*q[i+1]
            if j and i+1<m:
                v += B[i+1,j-1]
            B[i,j] = B[j,i] = v
    scale = np.array([v.sqrt() for v in B.diagonal()])
    return B/(scale[:,None]*scale), scale, p


def a_factors(B):
    """62-digit LDL and bidiagonal-free triangular inverse."""
    m = len(B)
    L = np.eye(m,dtype=int).astype(object)
    K = np.eye(m,dtype=int).astype(object)
    piv = []
    for j in range(m):
        fac = L[j,:j]*piv
        v = B[j,j] - sum(L[j,:j]*fac)
        if v <= 0:
            raise ArithmeticError("Nonpositive finite pivot")
        piv.append(v)
        L[j+1:,j] = (B[j+1:,j]-L[j+1:,:j]@fac)/v
        if j:
            K[j,:j] = -(L[j,:j] @ K[:j,:j])
    root = np.array([d.sqrt() for d in piv])
    return L*root, K/root[:,None], piv


def a_integer_check(B, F, K):
    # Exact fixed-point residual certificate for the declared rounded matrix.
    # F is approximate Cholesky; ||I-KF||inf < 1/2 and the residual condition
    # imply ||F^{-1}||2 <= 2 sqrt(m) ||K||inf and B is positive definite.
    m = len(B)
    s = 10**52
    def integer(matrix):
        return np.array([[int(round(x*s)) for x in row] for row in matrix],dtype=object)
    fi,ki = integer(F),integer(K)
    ident = np.eye(m,dtype=int).astype(object)*s*s
    def norm(x):
        return int(np.max(np.sum(abs(x),axis=1)))
    residual = norm(integer(B)*s-fi@fi.T)
    return 2*norm(ident-ki@fi)<s*s and 4*m*norm(ki)**2*residual<s**4


def a_norm_upper(aa, bb, intervals, shift):
    """Bound each true monic norm using an explicit trial on the directed moments."""
    from decimal import Context, ROUND_CEILING
    hi = Context(prec=110,rounding=ROUND_CEILING)
    coeff,prev = [Dec(1)],[]
    upper = []
    for k,bk in enumerate(bb):
        assert coeff[-1]==1
        total = Dec(0)
        for i,c in enumerate(coeff):
            for j,b in enumerate(coeff):
                cb = hi.multiply(c,b)
                v = intervals[2*shift+i+j][int(cb>=0)]
                total = hi.add(total,hi.multiply(cb,v))
        upper.append(hi.divide(total,intervals[2*shift][0]))
        nxt = [Dec(0),*coeff]
        for i,c in enumerate(coeff):
            nxt[i] -= bk*c
        for i,c in enumerate(prev):
            nxt[i] -= aa[k-1]**2*c
        prev,coeff=coeff,nxt
    assert min(upper)>0
    return upper


def a_true_pivots(p, F, K, h_upper):
    """Propagate certified moment error to true Jensen entries with integer intervals."""
    from decimal import Context, ROUND_FLOOR
    low = Context(prec=52,rounding=ROUND_FLOOR)
    m,s,unit = len(F),10**52,10**95
    # Given relative raw moment error <1e-75: a normalized Jensen coefficient
    # has at most 2m+2 moment factors (numerator plus denominator). Including
    # 80-decimal operations, 1e-70 is an outward bound through m<=33.
    coeff = [math.floor(Fraction(v)*unit) for v in p]
    radius = [3+abs(v)//10**70 for v in coeff]
    h = [sum((-1)**(j-k)*math.comb(j,k)*coeff[j] for j in range(k,m+1)) for k in range(m+1)]
    e = [sum(math.comb(j,k)*radius[j] for j in range(k,m+1)) for k in range(m+1)]
    q = [(j+1)*h[j+1] for j in range(m)] + [0]
    f = [(j+1)*e[j+1] for j in range(m)] + [0]
    central,err = (np.zeros((m,m),dtype=object) for _ in range(2))
    for j in range(m):
        for i in range(j,m):
            a = i+1
            z = h[a]*q[j]-h[j]*q[a]
            delta = ((abs(h[a])+e[a])*f[j] + abs(q[j])*e[a]
                     +(abs(h[j])+e[j])*f[a] + abs(q[a])*e[j])
            if j and a<m:
                z += central[a,j-1]
                delta += err[a,j-1]
            central[i,j]=central[j,i]=z
            err[i,j]=err[j,i]=delta
    def fix(matrix):
        return np.array([[round(x*s) for x in row] for row in matrix],dtype=object)
    fi,ki=fix(F),fix(K)
    prod=fi@fi.T
    residual=np.zeros(m,dtype=object)
    lower,upper = np.diag(central-err),np.diag(central+err)
    ident = np.eye(m,dtype=int).astype(object)*s**2
    assert min(lower)>0 and 2*max(np.sum(abs(ident-ki@fi),axis=1))<s*s
    for i in range(m):
        for j in range(i+1):
            dl = math.isqrt(lower[i]*lower[j])
            dh = 1+math.isqrt(upper[i]*upper[j])
            x = (central[i,j]-err[i,j])*s*s
            y = (central[i,j]+err[i,j])*s*s
            l = x//(dl if x<0 else dh)
            u = -((-y)//(dh if y<0 else dl))
            gap = max(prod[i,j]-l,u-prod[i,j])
            residual[i]+=gap
            if i!=j:
                residual[j]+=gap
    debit = 4*m*max(np.sum(abs(ki),axis=1))**2*max(residual)
    assert 0<=debit<s**4
    # B >= (1-debit/s^4) FF^T. Schur pivots minimize a leading quadratic
    # form with its last coordinate fixed, so obey the same order.
    floors = [Dec(1)]
    for j in range(1,m):
        v = low.divide(Dec((s**4-debit)*fi[j,j]**2),Dec(s**6))
        floors.append(low.divide(v,h_upper[j]))
    return str(min(floors)), str(low.divide(Dec(s**4-debit),Dec(s**4)))


def a_singular_metrics(forward,back):
    # Largest singular values of forward and inverse factors avoid subtractive
    # cancellation in the smallest eigenvalue. Scale before the LAPACK call.
    def scaled(x):
        mag = np.max(abs(x))
        z = np.asarray(x/mag,dtype=float)
        return (float(np.log10(mag)),z)
    h,z = scaled(forward)
    hi = 2*(h + math.log10(np.linalg.svd(z,compute_uv=False)[0]))
    tr = 2*h + math.log10(float(np.sum(z*z)))
    h,z = scaled(back)
    lo = -2*(h + math.log10(np.linalg.svd(z,compute_uv=False)[0]))
    return [round(v,10) for v in (lo,hi-lo,lo-tr)]


def a_metrics(factor, inverse, basis, m):
    C, Ci = (v[:m,:m] for v in basis)
    return a_singular_metrics(C@factor, inverse@Ci)


def a_smoke(factor, inverse, basis, scale):
    # Coefficients of a polynomial kernel transform contravariantly.
    # Equilibrate only after expressing BOTH kernel variables in the Jacobi basis.
    m = len(factor)
    C,Ci = (v[:m,:m] for v in basis)
    forward = Ci.T @ (scale[:,None]*factor)
    back = (inverse/scale) @ C.T
    largest = np.max(abs(forward),axis=1)
    norms = largest*np.sqrt(np.sum((forward/largest[:,None])**2,axis=1))
    return a_singular_metrics(forward/norms[:,None], back*norms)


def a_family(family):
    mp.mp.dps = 85
    w2 = a_w2()
    archive = json.loads(w2.RECEIPT_PATH.read_bytes())["results"]["section_a_c2"]
    spec = archive["families"][family]
    size = 33
    with localcontext() as ctx:
        ctx.prec = 80
        u,w,mom = a_moments(family,w2)
        gamma = [mom[2*k]*math.factorial(k)/math.factorial(2*k) for k in range(101)]
        archive_error = max(abs(gamma[int(k)]/Dec(v)-1) for k,v in spec["gamma_samples"].items())
        stars = {d:next(n for n in range(2,50) if 4*d*(mom[2*n+1]/mom[2*n])**2 <= n*(n-1)) for d in range(5,33)}
        truth = true_certificate(family,mom,stars)
        assert truth["all_true_wedge_positive"] and Dec(truth["max_raw_relative_error_upper"])<Dec("1e-75")
        D = truth["top_polynomial_degree"]
        truth["raw_odd_moment_intervals"] = true_odd_moments(family,D)
        iv = [list(map(Dec,pair)) for pair in truth["raw_even_moment_intervals"]]
        odds = [list(map(Dec,pair)) for pair in truth["raw_odd_moment_intervals"]]
        iv = [pair for eo in zip(iv[:-1],odds) for pair in eo]+[iv[-1]]
        for d,stop in stars.items():
            for n in range(2,stop+1):
                low,high = (Fraction(x) for x in iv[2*n+1])
                bot,top = (Fraction(x) for x in iv[2*n])
                assert (4*d*low**2>n*(n-1)*top**2 if n<stop else
                        4*d*high**2<=n*(n-1)*bot**2)
        truth["certified_Kim_Lee_thresholds"] = True
        assert all(stars[d]==spec["n_star_kimLee_int"][str(d)] for d in w2.TARGET_DEGREES)
        primes = w2.build_primes_via_wave720_carrier(179,w2.NativeOperatorReceipts())[0][:size+1]
        ps = primes[:size]
        gp = [q-p for p,q in zip(ps,primes[1:])]
        fp = [math.factorial(i+1) for i in range(size)]
        pp = [math.prod(ps[:i+1]) for i in range(size)]
        zero = [0]*size
        fixed = {"mono":(np.eye(size,dtype=np.longdouble),)*2}
        for key,aa,bb in (
            ("hermite",[Dec(j+1).sqrt() for j in range(size)],zero),
            ("laguerre",[j+1 for j in range(size)],[2*j+1 for j in range(size)]),
            ("laguerre_reflected",[j+1 for j in range(size)],[-2*j-1 for j in range(size)]),
            ("prime0",ps,zero),("primeGap",ps,gp),
            ("fact0",fp,zero),("factGap",fp,gp),
            ("primorial0",pp,zero),("primorialGap",pp,gp)):
            fixed[key]=a_basis(aa,bb,size)
        emp, empirical, norm_upper, wn = {},{},{},w.copy()
        for n in range(max(stars.values())):
            aa,bb = a_stieltjes(u,wn,size)
            emp[n] = a_basis(aa,bb,size)
            maxd = max(d for d in stars if stars[d]>n)
            norm_upper[n] = a_norm_upper(aa,bb[:maxd],iv,n)
            empirical[n] = {"a":[str(+x) for x in aa],"b":[str(+x) for x in bb]}
            wn *= u*u
        alpha,beta = (float(np.polyfit(np.log(np.arange(9,34)),np.log([float(x) for x in empirical[0][k][8:33]]),1)[0]) for k in ("a","b"))
        records, old_checks = [],{}
        best = None
        for d,stop in stars.items():
            for n in range(stop):
                def factor_at(m):
                    B,rootdiag,p = a_matrices(gamma,m,n)
                    with localcontext() as low:
                        low.prec = 62
                        F,K,piv = a_factors(B)
                    return B,F,K,piv,rootdiag,p
                B,F,K,piv,_,p = factor_at(d)
                floor_true, loewner = a_true_pivots(p,F,K,norm_upper[n])
                cert = a_integer_check(B,F,K)
                f,k = F.astype(np.longdouble),K.astype(np.longdouble)
                mats = dict(fixed,stieltjes=emp[n])
                metrics = {tag:a_metrics(f,k,base,d) for tag,base in mats.items()}
                # An invertible lower-triangular C scales pivot_i by C_ii^2.
                with localcontext() as lc:
                    lc.prec = 62
                    prod = Dec(1)
                    st_piv = []
                    for j,v in enumerate(piv):
                        st_piv.append(v/prod**2)
                        prod *= Dec(empirical[n]["a"][j])
                worst = min(st_piv)
                if best is None or worst<best[0]:
                    best = (worst,d,n,st_piv.index(worst))
                m = d+1
                BB,FF,KK,_,rootdiag,_ = factor_at(m)
                # Actual root standard deviation / absolute mean root = sqrt(d)*tau.
                # The smoke uses the Turan step tau, with no factor sqrt(d).
                tau = (1-gamma[n+m-2]*gamma[n+m]/gamma[n+m-1]**2).sqrt()
                sc = np.array([str(s*tau**i) for i,s in enumerate(rootdiag)],dtype=np.longdouble)
                ff,kk = FF.astype(np.longdouble),KK.astype(np.longdouble)
                smoke = {tag:a_smoke(ff,kk,base,sc) for tag,base in mats.items()}
                records.append({"d":d,"n":n,"piv":str(min(piv)),"st_piv":str(worst),
                                "pd52":cert,"historical_pd52":a_integer_check(BB,FF,KK),
                                "true_stieltjes_pivot_lower_bound":floor_true,"true_relative_matrix_lower_bound":loewner,
                                "spectra":metrics,"historical_convention_spectra":smoke})
                if n==0 and d in w2.TARGET_DEGREES:
                    baseline = 10**smoke["mono"][0]
                    target = float(spec["downward_induction_by_degree"][str(d)]["at_n_0"]["bez_centered_lmin"])
                    old_checks[str(d)] = {"physical_order":d+1,"measured":baseline,"archive":target,"relative_error":abs(baseline/target-1),
                                         "historical_hermite_lift":10**(smoke["hermite"][0]-smoke["mono"][0]),
                                         "historic_hermite_lambda":10**smoke["hermite"][0]}
        slopes = {}
        for key in records[0]["spectra"]:
            groups = [[r for r in records if r["d"]==d] for d in stars]
            series = {prefix+name:[op([r[which][key][0] for r in g]) for g in groups]
                      for prefix,which in (("","spectra"),("historical_","historical_convention_spectra"))
                      for name,op in (("n0",lambda a:a[0]),("worst_shift",min))}
            slopes[key] = {label:float(np.polyfit(list(stars),vals,1)[0]) for label,vals in series.items()}
        return {"family":family,"rows":records,"recurrences_by_shift":{str(n):v for n,v in empirical.items()},
                "stars":{str(d):v for d,v in stars.items()},"true_moment_certificate":truth,
                "fits_n0_9_to_33":[alpha,beta],"fixed_basis_slopes":slopes,"W2_replay":old_checks,
                "archive_gamma_relative_error":float(archive_error),
                "stieltjes_pivot_floor":[str(best[0]),*best[1:]],
                "checks":{"moments":archive_error<Dec("1e-15"),"W2":max(r["relative_error"] for r in old_checks.values())<1e-7,
                          "positive_all_finite_matrices":all(r["pd52"] and r["historical_pd52"] for r in records)}}


def section_a():
    with ProcessPoolExecutor(max_workers=3) as ex:
        families = list(ex.map(a_family,("xi","zeta_Qi","zeta_Qw")))
    keys = [k for k in families[0]["fixed_basis_slopes"] if k not in ("mono","stieltjes")]
    def slope_gate(prefix):
        return any(all(min(f["fixed_basis_slopes"][k][prefix+t] for t in ("n0","worst_shift"))>-.10 for f in families) for k in keys)
    positive = all(f["checks"]["positive_all_finite_matrices"] for f in families)
    true_positive = all(f["true_moment_certificate"]["all_true_wedge_positive"] and all(Dec(r["true_stieltjes_pivot_lower_bound"])>0 for r in f["rows"]) for f in families)
    prior = {"xi":153587.1,"zeta_Qi":144038.3,"zeta_Qw":169216.7}
    lift_check = all(abs(f["W2_replay"]["16"]["historical_hermite_lift"]/prior[f["family"]]-1)<1e-4 for f in families)
    return {"families":families,"archived_smoke_lifts":prior,"gates":{"C2_historical_lift":lift_check,"C2_fixed_basis_slope":slope_gate(""),"C2_historical_fixed_basis_slope":slope_gate("historical_"),"C2_stieltjes_cert_finite_receipt":positive,
                "C2_stieltjes_cert":true_positive},"checks":{"archive":all(all(f["checks"].values()) for f in families)},
            "spectra_columns":["log10_lambda_min","log10_kappa","log10_lambda_min_over_trace_of_transformed_matrix"],
            "definitions":"Order d, W2 mean-centered and equilibrated B; C rows are orthonormal polynomial coefficients in ascending monomials. Laguerre uses positive Jacobi diagonal; equals (-1)^j L_j(x). Raw steps (j+1)! and product of primes through p_(j+1); nonzero gap is p_(j+2)-p_(j+1) in all three gap variants. Stieltjes probability is proportional to u^(2n) K(u)du on W2 quadrature nodes. Fits use orders 9..33 (one-based); both spectral slopes use equal degree weights. All bases are nonsingular by positive leading coefficients; integer residual tests certify the 52-place rounded base matrix. W2 historical degree d uses a matrix of order d+1."}

def true_pi(lo, hi):
    """Machin's formula, with exact alternating rational enclosures."""
    def atan_bounds(x, last):
        v = sum(Fraction((-1)**j, (2*j+1)*x**(2*j+1)) for j in range(last))
        w = v + Fraction((-1)**last, (2*last+1)*x**(2*last+1))
        return min(v,w), max(v,w)
    l5,h5 = atan_bounds(5,125)
    l239,h239 = atan_bounds(239,40)
    lower,upper = 16*l5-4*h239,16*h5-4*l239
    return (lo.divide(Dec(lower.numerator),Dec(lower.denominator)),
            hi.divide(Dec(upper.numerator),Dec(upper.denominator)))


def true_moment_bounds(family, d, lo, hi):
    """Positive half trapezoid for analytic, even theta derivatives; directed endpoints."""
    assert d <= 57
    h = Dec(1)/256
    pi_l,pi_h = true_pi(lo,hi)
    if family == "zeta_Qw":
        sq3 = hi.sqrt(Dec(3))
        pi_l = lo.divide(lo.multiply(2,pi_l),hi.next_plus(sq3))
        pi_h = hi.divide(hi.multiply(2,pi_h),lo.next_minus(sq3))
    if family == "xi":
        # Missing m >= 17 already gives t > 700, at every nonnegative node.
        support = [(m*m,1) for m in range(1,17)]
    else:
        r2,r3,_ = a_w2().build_exact_lattice_norm_counts(240,a_w2().NativeOperatorReceipts())
        support = r2 if family == "zeta_Qi" else r3
    lower = [Dec(0)]*(d+1)
    upper = lower.copy()
    for j in range(2049):
        u = h*j
        u2 = u*u
        eu = hi.exp(u*(2 if family == "xi" else 1))  # correctly rounded
        xl = lo.multiply(pi_l,lo.next_minus(eu))
        xh = hi.multiply(pi_h,hi.next_plus(eu))
        left = right = Dec(0)
        for norm,mult in support:
            a,b = lo.multiply(xl,norm),hi.multiply(xh,norm)
            if a > 700:
                break
            c = 4 if family == "xi" else 1
            k = 6 if family == "xi" else 2
            elo = lo.next_minus(lo.exp(b.copy_negate()))
            ehi = hi.next_plus(hi.exp(a.copy_negate()))
            for ctx,x,ev in ((lo,a,elo),(hi,b,ehi)):
                t = ctx.multiply(ctx.multiply(ctx.subtract(ctx.multiply(c,x),k),x),mult)
                if ctx is lo:
                    left = lo.add(left,lo.multiply(t,ev))
                else:
                    right = hi.add(right,hi.multiply(t,ev))
        ehalf = hi.exp(u/2)
        denom = (1 if family == "xi" else (4 if family == "zeta_Qi" else 6))*(2 if j==0 else 1)
        left = lo.divide(lo.multiply(lo.multiply(left,lo.next_minus(ehalf)),2*h),denom)
        right = hi.divide(hi.multiply(hi.multiply(right,hi.next_plus(ehalf)),2*h),denom)
        for m in range(d+1):
            lower[m] = lo.add(lower[m],left)
            upper[m] = hi.add(upper[m],right)
            left,right = lo.multiply(left,u2),hi.multiply(right,u2)
    # Uniform bound for the retained even orders 0..114. See analytic_bounds below.
    disc = Dec("1e-140")
    return ([lo.subtract(v,disc) for v in lower],[hi.add(v,disc) for v in upper])


def true_certificate(family, raw_moments, stars):
    """One top Jensen polynomial transfers to every (m,n) with m+n <= D."""
    from decimal import Context, ROUND_FLOOR, ROUND_CEILING
    with localcontext() as base:
        base.prec = 147
        lo = Context(prec=145, rounding=ROUND_FLOOR)
        hi = Context(prec=145, rounding=ROUND_CEILING)
        d = max(int(k)+v for k,v in stars.items())  # also historical order m=d_label+1
        ml,mh = true_moment_bounds(family,d,lo,hi)
        assert all(0 < a <= b for a,b in zip(ml,mh))
        maxrel = max(hi.divide(max(hi.subtract(raw_moments[2*j],ml[j]),
                                    hi.subtract(mh[j],raw_moments[2*j])), ml[j])
                     for j in range(d+1))
        coeff_lo,coeff_hi = [],[]
        for k,(a,b) in enumerate(zip(ml,mh)):
            num = Dec(math.factorial(k)*math.comb(d,k))
            den = Dec(math.factorial(2*k))
            coeff_lo.append(lo.divide(lo.multiply(a,num),den))
            coeff_hi.append(hi.divide(hi.multiply(b,num),den))
        # Use only exact dyadic test addresses. An alternating subsequence of length
        # D+1 is a certificate even if the provisional search misses other locations.
        boundaries = [c/b for c,b in zip(coeff_hi,coeff_lo[1:])]
        imin = math.floor(math.log2(float(min(boundaries)))) - 1
        imax = math.ceil(math.log2(float(max(boundaries)))) + 1
        cert = []
        for steps in (4,8,16,32,64,128,256,512):
            cert = [("0",1,str(coeff_lo[0]))]
            for j in range(imin,imax):
                unit = Dec(2)**j/steps
                for i in range(steps):
                    x = -unit*(steps+i)
                    l,r = coeff_lo[-1],coeff_hi[-1]
                    for a,b in zip(reversed(coeff_lo[:-1]),reversed(coeff_hi[:-1])):
                        l,r = lo.add(lo.multiply(x,r),a),hi.add(hi.multiply(x,l),b)
                    sig = 1 if l>0 else -1 if r<0 else 0
                    if sig and sig != cert[-1][1]:
                        cert.append((str(x),sig,str(l if sig>0 else r.copy_negate())))
            if len(cert)==d+1:
                break
        return {
            "all_true_wedge_positive":len(cert)==d+1, "top_polynomial_degree":d,
            "max_raw_relative_error_upper":str(maxrel), "even_raw_orders":[0,2*d],
            "top_jensen_signs_x_sign_minabs":cert, "dyadic_subdivisions":steps,
            "raw_even_moment_intervals":[[str(a),str(b)] for a,b in zip(ml,mh)],
            "analytic_bounds":"K(z)=K(-z) by theta inversion, xi and the two lattice normalizations of W2. On |Im z|=1/2, Re(t)>=|t|/2, t=c*n*exp(b*z), c>=3, b=1 or 2. For x=|Re z|, (4t_abs^2+6t_abs)exp(-t_abs/4)<=60, r(n)<=6n by divisor identities. Geometric sum gives |K|<=3000 exp(x/2-3exp(x)/4). Integrating |z|^j up to x=10 for j<=114 and then using log derivative <=-1 bounds either full contour by 1e126. The shifted-contour trapezoid error for h=1/256 is <=2e126/(exp(256*pi)-1)<1e-221. For x>=8 the same majorant and its logarithmic derivative bound the discrete omitted tail by 1e-800. For omitted real t>700, (4t^2+6t)exp(-t/20)<1, exp(-.9t)<=exp(-630), sum n exp(-.05t)<45. On [0,8] the truncation debit including |x|^114 is <1e-162. A 1e-140 absolute allowance covers all three errors. All arithmetic for the retained sum is outward rounded. The strictly positive constant coefficients exclude zero roots. Differentiation gives the next shift; reciprocal differentiation gives the same shift at one lower degree, both preserving distinct negative roots by Rolle.",
        }


def true_cc_grid(lo,hi):
    """Outward Legendre-integral weights on the Chebyshev extrema cos(j*pi/256)."""
    n = 256
    cos = [(Dec(1),Dec(1)),(Dec(-1),Dec(-1))]
    while len(cos) <= n:
        deg = 2*(len(cos)-1)
        nxt = [None]*(deg+1)
        nxt[deg//2] = (Dec(0),Dec(0))
        for j in range(deg//2):
            if j % 2 == 0:
                a,b = cos[j//2]
            else:
                old_l,old_h = cos[j]
                a = lo.next_minus(lo.sqrt(lo.divide(lo.add(1,old_l),2)))
                b = hi.next_plus(hi.sqrt(hi.divide(hi.add(1,old_h),2)))
            nxt[j],nxt[deg-j] = (a,b),(b.copy_negate(),a.copy_negate())
        cos = nxt
    grid = []
    for j,(a,b) in enumerate(cos):
        vl = vh = Dec(1)
        for k in range(1,n//2+1):
            idx = (2*k*j) % (2*n)
            cl,ch = cos[min(idx,2*n-idx)]
            mult = 1 if 2*k==n else 2
            den = 4*k*k-1
            vl = lo.subtract(vl,hi.divide(hi.multiply(mult,ch),den))
            vh = hi.subtract(vh,lo.divide(lo.multiply(mult,cl),den))
        # Map [-1,1] to a width-1/4 panel. Include endpoint half-weights.
        denom = 4*n*(2 if j in (0,n) else 1)
        wl,wh = lo.divide(vl,denom),hi.divide(vh,denom)
        assert wl > 0
        grid.append((lo.divide(lo.add(1,a),8),hi.divide(hi.add(1,b),8),wl,wh))
    assert sum(x[2] for x in grid) <= Dec(".25") <= sum(x[3] for x in grid)
    return grid


def true_odd_moments(family,d):
    """Intervals for M_(2k+1), k=0..d-1. All retained quadrature weights are positive."""
    from decimal import Context, ROUND_FLOOR, ROUND_CEILING
    assert 1 <= d <= 57
    with localcontext() as base:
        base.prec = 147
        lo,hi = Context(prec=145,rounding=ROUND_FLOOR),Context(prec=145,rounding=ROUND_CEILING)
        cl,ch = true_pi(lo,hi)
        if family == "zeta_Qw":
            sq3 = hi.sqrt(Dec(3))
            cl = lo.divide(lo.multiply(2,cl),hi.next_plus(sq3))
            ch = hi.divide(hi.multiply(2,ch),lo.next_minus(sq3))
        if family == "xi":
            support = [(i*i,1) for i in range(1,17)]
            b,coef,k,hden = 2,4,6,1
        else:
            op = a_w2()
            r2,r3,_ = op.build_exact_lattice_norm_counts(240,op.NativeOperatorReceipts())
            support = r2 if family=="zeta_Qi" else r3
            b,coef,k,hden = 1,1,2,(4 if family=="zeta_Qi" else 6)
        grid = true_cc_grid(lo,hi)
        lower,upper = [Dec(0)]*d,[Dec(0)]*d
        for panel in range(32):
            beg = Dec(panel)/4
            for u0,u1,wlo,whi in grid:
                ul,uh = lo.add(beg,u0),hi.add(beg,u1)
                t0 = lo.multiply(cl,lo.next_minus(lo.exp(lo.multiply(b,ul))))
                if t0 > 700:
                    continue
                t1 = hi.multiply(ch,hi.next_plus(hi.exp(hi.multiply(b,uh))))
                el,eh = lo.next_minus(lo.exp(t1.copy_negate())),hi.next_plus(hi.exp(t0.copy_negate()))
                left = right = Dec(0)
                pl = ph = Dec(1)
                previous = 0
                for norm,mult in support:
                    zl,zh = lo.multiply(t0,norm),hi.multiply(t1,norm)
                    if zl > 700:
                        break
                    for _ in range(norm-previous):
                        pl,ph = lo.multiply(pl,el),hi.multiply(ph,eh)
                    previous = norm
                    l = lo.multiply(lo.subtract(lo.multiply(coef,zl),k),zl)
                    r = hi.multiply(hi.subtract(hi.multiply(coef,zh),k),zh)
                    left = lo.add(left,lo.multiply(lo.multiply(l,mult),pl))
                    right = hi.add(right,hi.multiply(hi.multiply(r,mult),ph))
                lhalf = lo.next_minus(lo.exp(lo.divide(ul,2)))
                rhalf = hi.next_plus(hi.exp(hi.divide(uh,2)))
                left = lo.divide(lo.multiply(lo.multiply(lo.multiply(2*lhalf,wlo),left),ul),hden)
                right = hi.divide(hi.multiply(hi.multiply(hi.multiply(2*rhalf,whi),right),uh),hden)
                ul2,uh2 = lo.multiply(ul,ul),hi.multiply(uh,uh)
                for j in range(d):
                    lower[j] = lo.add(lower[j],left)
                    upper[j] = hi.add(upper[j],right)
                    left,right = lo.multiply(left,ul2),hi.multiply(right,uh2)
        # Cauchy bounds f^(257)/257! by 1e110/(1/2)^257 on the whole segment.
        # Chebyshev extremal node product is 2^(1-n)(x^2-1) U_(n-1)(x),
        # with absolute value at most 2^(1-n). 32 width-1/4 panels therefore
        # incur at most 8*1e110*(1/4)^257*2^(-255) < 1e-120. Real tail
        # and positive-weight source truncation contribute < 1e-160 in total.
        allowance = Dec("2e-120")
        return [[str(lo.subtract(v,allowance)),str(hi.add(w,allowance))]
                for v,w in zip(lower,upper)]


# SECTION_A_INSERT
def b_shell_sources(limit, old):
    """Address-wise vectorization of the Run 15B #013/#016 square-cutoff test."""
    small, counts = [], {"b_pulse_z": 0, "wave_shear_013": 0}
    for x in range(2, math.isqrt(limit) + 1):
        if old.tdm_endpoint_pulse(x, small, counts):
            small.append(x)
    accepted = []
    anchor = old.ANCHOR
    for start in range(2, limit + 1, 8192):
        active = np.arange(start, min(start + 8192, limit + 1))
        for d in small:
            if not active.size or d*d > active[-1]:
                break
            split = active.searchsorted(d*d)
            accepted.extend(active[:split].tolist())
            active = active[split:]
            wave, slot = np.divmod(active, anchor)
            aq, ar = divmod(anchor, d)
            carry, rem = np.divmod(wave*ar + slot, d)
            cofactor = wave*aq + carry
            assert np.array_equal(active, d*cofactor + rem)
            fire = old.b_pulse_z(d, d*cofactor + rem)
            counts["b_pulse_z"] += len(active)
            counts["wave_shear_013"] += len(active)
            active = active[fire == 0]
        accepted.extend(active.tolist())
    assert accepted == sorted(accepted) and accepted[:len(small)] == small
    rows = []
    for p in accepted[2:]:
        n, k = p, 1
        while n <= limit:
            wave, slot = divmod(n, anchor)
            address = old.transport(wave, slot, p)
            assert old.b_pulse_z(n, address) and not old.b_pulse_z(n*p, address)
            rows.append((address, p, k))
            counts["b_pulse_z"] += 2
            counts["wave_shear_013"] += 1
            n *= p
            k += 1
    old.LIMIT = limit
    return np.array(sorted(rows)), old.rail_angles(accepted), counts


def b_recurrence(c, basis, order):
    # Uniform s integrates dn/sqrt(n) exactly after n/A=(1+s*(sqrt(c)-1))^2.
    nodes, weights = np.polynomial.legendre.leggauss(order)
    ratio = (1 + (nodes+1)*(math.sqrt(c)-1)/2)**2
    x = (ratio-1)/(c-1) if basis == "linear" else np.log(ratio)/math.log(c)
    prev, cur = np.zeros(order), np.ones(order)
    steps = []
    for _ in range(7):
        alpha = float((weights/2) @ (x*cur**2))
        v = (x-alpha)*cur - (steps[-1][1]*prev if steps else 0)
        beta = float(np.sqrt((weights/2) @ v**2))
        steps.append((alpha, beta))
        prev, cur = cur, v/beta
    return steps


def b_polynomials(x, steps):
    cols = [np.ones_like(x)]
    for i, (a,b) in enumerate(steps):
        v = (x-a)*cols[i]
        if i:
            v -= steps[i-1][1]*cols[i-1]
        cols.append(v/b)
    return np.asarray(cols).T


def b_leaf(n, w, lo, hi):
    """Equator coordinate is unchanged; horizontal derivative equals weighted density."""
    edges = np.linspace(lo, hi, 17)
    mass = np.histogram(n, bins=edges, weights=w)[0]/sum(w)
    coarse = 16*mass
    boundaries = np.r_[lo, (n[:-1]+n[1:])/2, hi]
    native = w/sum(w)*(hi-lo)/np.diff(boundaries)
    def distortion(d):
        norm = float(np.max(abs((d-1)/(d+1))))
        return {"mu": norm, "kappa_A": float(max(max(d),1/min(d))**2),
                "derivative_range": [float(min(d)),float(max(d))],
                "premise": norm <= .5}
    return {"histogram_16": distortion(coarse), "prime_voronoi": distortion(native)}


def b_quantized_pair(m, first, second):
    # Complex Fourier convention E* = adjoint / N. Rationally coincident physical
    # frequencies must be merged or reported; orthogonality applies to distinct bins.
    scale, phi, order = 128, 3, m//4 + 3
    naive_h1, naive_h2 = round(scale*first), round(scale*second)
    az = np.repeat(np.arange(1,m//4+1),4)
    mer = np.tile(np.arange(4),m//4)
    def collisions(h1,h2):
        low = az*h2+mer*h1
        return (int(m-np.unique(low).size),
                int(np.count_nonzero(low[None,:]+4*h1==low[:,None])))
    naive_duplicates, naive_crossings = collisions(naive_h1,naive_h2)
    choices = sorted(((a,b) for a in range(max(1,naive_h1-2),naive_h1+3)
                      for b in range(max(1,naive_h2-2),naive_h2+3)),
                     key=lambda ab:((ab[0]/scale-first)**2+(ab[1]/scale-second)**2, ab))
    h1,h2 = next((a,b) for a,b in choices if collisions(a,b)==(0,0))
    grid_error = [h1/scale-first, h2/scale-second]
    divisor = h1 // Fraction(h1,h2).numerator
    h1, h2 = h1//divisor, h2//divisor
    unit = divisor/scale
    bound = (phi+1)*order*max(h1,h2)
    count = 1 << bound.bit_length()
    delta_az = az[None,:]-az[:,None]
    delta_mer = mer[None,:]+4-mer[:,None]
    delta_grid = delta_az*h2 + delta_mer*h1
    kernel = np.fft.fft(np.ones(count))/count
    rational = kernel[(-delta_grid) % count]
    # Direct finite geometric sum for physical frequencies at the SAME T and N.
    delta = (delta_az*second+delta_mer*first)/unit
    frac = delta - np.rint(delta/count)*count
    original = np.exp(1j*np.pi*frac*(1-1/count))*np.sinc(frac)/np.sinc(frac/count)
    i,j = np.unravel_index(np.argmax(abs(original-rational)),(m,m))
    brute = np.mean(np.exp((2j*np.pi*float(delta[i,j])/count)*np.arange(count)))
    check = float(abs(original[i,j]-brute))
    # Independently evaluate the rational peak bin using the unreduced DFT exponent.
    rat_brute = np.mean(np.exp((2j*np.pi*int(delta_grid[i,j])/count)*np.arange(count)))
    return {"grid_bins":[h1,h2], "common_frequency":unit, "T":2*math.pi/unit,
            "physical_frequency":[first,second], "grid_frequency_error":grid_error,
            "nearest_bins":[naive_h1,naive_h2],
            "nearest_low_duplicates":naive_duplicates,"nearest_low_high_collisions":naive_crossings,
            "phi":phi,"order":order,
            "M_colloc":count, "strict_threshold":bound,
            "low_high_collisions":int(np.count_nonzero(delta_grid==0)),
            "low_duplicate_bins":int(m-np.unique(az*h2+mer*h1).size),
            "rational_alias":float(np.max(abs(rational))),
            "prime_minus_rational_max":float(np.max(abs(original-rational))),
            "prime_minus_rational_fro":float(np.linalg.norm(original-rational)),
            "direct_peak_crosscheck":max(check,float(abs(rational[i,j]-rat_brute)))}


def section_b():
    prior = RESEARCH/"Run15B_ExactClosure_WeightedCDF_DeepStrip_Lab"
    spec = importlib.util.spec_from_file_location("r16b_shell_native",next(prior.glob("probe_*.py")))
    old = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(old)
    powers, angles, counts = b_shell_sources(510509,old)
    rails = (1,5,7,11)
    shells = [("dyadic",2**y,2**(y+1)) for y in range(12,17)]
    shells += [("factorial",5040,40320),("factorial",40320,362880),
               ("primorial",2310,30030),("primorial",30030,510510)]
    rows, rational, leaves, recurrence = [], [], [], {}
    header = RESEARCH/"Run16_Joint2D_NodeWeil_PhaseC3_Lab"
    preceding = json.loads(next(header.glob("receipt_*.json")).read_bytes())
    digest = hashlib.sha256(json.dumps(preceding["results"],sort_keys=True,separators=(",",":"),
                                       allow_nan=False).encode()).hexdigest()
    assert digest == preceding["results_sha256"] == "d4f2cca00f0d5014c95b63d8e61974664fe0d20498d67aaf1a8efdca0cbfd86c"
    frozen_rows = [{key:r[key] for key in ("M","tile","kappa","combined_max")}
                   for r in preceding["results"]["A"]["rows"] if r["fit_measure"]=="all"]
    base_points = powers[(powers[:,0]<=5000)&(powers[:,2]==1),0]
    base_leaf = b_leaf(base_points,np.log(base_points)/np.sqrt(base_points),0,5000)
    quadrature_disagreement = 0.0
    for kind, lo, hi in shells:
        dims = (16,32,64,128,256) if kind=="dyadic" else (16,32,64)
        n,p,k = powers[(powers[:,0]>=lo) & (powers[:,0]<hi)].T
        prime = k==1
        base_angle = np.array([angles[int(source)] for source in p])
        angle = base_angle*k
        src_rail = p % 12
        native_w = np.log(p)/np.sqrt(n)
        leaves.append({"lo":lo,"hi":hi,
                       **b_leaf(n[prime],native_w[prime],lo,hi)})
        if kind=="dyadic":
            representatives = [int(np.flatnonzero(prime & (src_rail==r))[0]) for r in rails]
            for m in (16,32,64):
                for t,index in enumerate(representatives):
                    next_index = representatives[(t+1)%4]
                    for variant, second in (("azimuth",base_angle[index]),
                                            ("two_prime_logs",math.log(p[next_index]))):
                        rational.append({"lo":lo,"hi":hi,"M":m,"rail":rails[t],
                                         "pair":variant,"prime":int(p[index]),
                                         "second_source":int(p[index if variant=="azimuth" else next_index]),
                                         **b_quantized_pair(m,math.log(p[index]),second)})
        for basis in ("linear","log"):
            key = f"{hi//lo}:{basis}"
            if key not in recurrence:
                steps = b_recurrence(hi/lo,basis,96)
                comparison = b_recurrence(hi/lo,basis,128)
                quadrature_disagreement=max(quadrature_disagreement,float(np.max(abs(np.array(steps)-comparison))))
                recurrence[key] = steps
            x = (n-lo)/(hi-lo) if basis=="linear" else np.log(n/lo)/math.log(hi/lo)
            pol = b_polynomials(x,recurrence[key])
            for weight_convention,w in (("Run16_taper",native_w*np.exp(-2*n/hi)),
                                        ("density_matched",native_w)):
                hi_m = max(dims)
                by_rail = {}
                for rail in rails:
                    mask = src_rail==rail
                    gram, cross = old.congruence_blocks(angle[mask],pol[mask],w[mask],hi_m//4)
                    mask = mask & ~prime
                    pp, _ = old.congruence_blocks(angle[mask],pol[mask],w[mask],hi_m//4)
                    by_rail[rail] = (gram,cross,pp)
                for m in dims:
                    blocks = np.array([[v[:m,:m] for v in by_rail[r]] for r in rails])
                    gram, cross, pp = blocks.sum(axis=0)
                    eigen = np.linalg.eigvalsh(gram-pp)
                    assert eigen[0] > 0
                    kappa = float(eigen[-1]/eigen[0])
                    terms = np.concatenate([np.hstack([rc,rp]) for _,rc,rp in blocks],axis=1)
                    split = np.linalg.solve(gram,terms).reshape(m,4,2*m).transpose(1,0,2)
                    joint = np.linalg.solve(gram,np.hstack((cross,pp)))
                    split_err = float(np.max(abs(joint-split.sum(axis=0))))
                    # Independent physical-vector reconstruction through the unprojected sample rows.
                    coeff = np.exp(1j*np.arange(3*m))/math.sqrt(m)
                    lo_v,hi_v,pp_v = coeff.reshape(3,m)
                    wave = np.exp(1j*np.outer(angle,np.arange(1,m//4+1)))
                    signal = np.zeros(len(n),complex)
                    for j in range(4):
                        signal += pol[:,j]*(wave@lo_v[j::4]) + pol[:,4+j]*(wave@hi_v[j::4])
                        signal += (~prime)*pol[:,j]*(wave@pp_v[j::4])
                    rhs = (wave.conj().T @ ((signal*w)[:,None]*pol[:,:4])).ravel()
                    split_res = float(np.max(abs(np.linalg.solve(gram,rhs)-lo_v-joint@np.r_[hi_v,pp_v])))
                    def measure(t):
                        mer = float(np.max(abs(t[:,:m])))
                        power = float(np.max(abs(t[:,m:])))
                        return {"meridian":mer,"power":power,"combined_max":max(mer,power),
                                "frobenius":float(np.linalg.norm(t))}
                    rows.append({"kind":kind,"lo":lo,"hi":hi,"M":m,"basis":basis,
                                 "weight":weight_convention,"prime_count":int(sum(prime)),
                                 "power_count":int(sum(~prime)),"kappa":kappa,
                                 "kappa_over_576M2":kappa/(576*m*m),
                                 "rmhb_split_residual":split_res,"rail_sum_residual":split_err,
                                 **measure(joint),
                                 "source_rails":{str(r):measure(s) for r,s in zip(rails,split)}})
    dyads = [r for r in rows if r["kind"]=="dyadic"]
    basis_gates = {f"{weight}/{basis}":all(r["combined_max"]<.10 and r["kappa_over_576M2"]<1
                                          for r in dyads if r["basis"]==basis and r["weight"]==weight)
                   for basis in ("linear","log") for weight in ("Run16_taper","density_matched")}
    dealiased = lambda r: (r["low_high_collisions"]==0 and r["low_duplicate_bins"]==0 and
                           r["M_colloc"]>r["strict_threshold"] and r["rational_alias"]<1e-13)
    return {"rows":rows,"quantized":rational,"leaf":leaves,"recurrence":recurrence,
            "run16_frozen_empirical_all_rows":frozen_rows,"zero_to_5000_leaf":base_leaf,
            "quadrature_crosscheck_96_128":quadrature_disagreement,
            "native_counts":counts,"basis_transfer":basis_gates,
            "definitions":{"quadrature":"Analytic weighted polynomial recurrence on normalized linear or log mantissa, uniform quadrature in sqrt(n/A). Fixed within each ratio. Numerical coefficients.",
                           "weights":"Run16_taper uses log(p)/sqrt(n)*exp(-2*n/hi); density_matched removes its taper. Powers share their source p rail.",
                           "rails":"Additive source-rail contributions using the same receiving joint left inverse. Their complex matrices sum before max or Frobenius; a separate per-rail fit would change the operator.",
                           "quantized":"Low modes az=1..M/4, mer=0..3; high mer=4..7. First physical prime per rail supplies log p and its exact-split azimuth, or a second distinct source log. A nearest 1/128 grid can merge distinct modes. Record its collisions and pick the closest noncolliding pair within two bins on each axis, then use full-period uniform Fourier sampling. These unweighted Fourier matrices differ from the physical weighted polynomial RMHB operator.",
                           "leaf":"16 equal bins or native prime Voronoi cells spread each measured log(p)/sqrt(n) mass uniformly, then map (x,y) to (CDF(x),y). The atomic distribution itself has no differentiable density transport; results depend on interpolation."},
            "checks":{"B_shell_grid":len(rows)==148 and len(rational)==120,
                      "B_continuum_recurrence":quadrature_disagreement<1e-12,
                      "B_rail_reconstruction":max(r["rail_sum_residual"] for r in rows)<1e-8,
                      "B_split":max(r["rmhb_split_residual"] for r in rows)<1e-8,
                      "B_fourier_sums":max(r["direct_peak_crosscheck"] for r in rational)<1e-9,
                      "B_leaf_implication":all(v["kappa_A"]<=9.00000000001 for r in leaves
                          for v in (r["prime_voronoi"],r["histogram_16"]) if v["premise"])},
            "gates":{"B_scaleinv_transfer":any(v for key,v in basis_gates.items() if key.startswith("Run16_taper/")),
                     "B_thm2_exact_dealias":all(dealiased(r) for r in rational)}}

# SECTION_B_INSERT
# SECTION_C_INSERT
def _c_w3():
    path = next(RESEARCH.glob("Run14B_FullFrontier*/probe_r14b_w3_*.py"))
    spec = importlib.util.spec_from_file_location("r16b_gcircuit_w3", path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def _c_wave_channels(w3, top):
    """Pack observations from completed W3 wave dictionaries for mirror and clip bit operations."""
    evidence = w3.NativeOperatorReceipts()
    sources = w3.generate_primes_pure_pulse(math.isqrt(top), evidence)
    residues, inherited = w3.build_wave0_coprime_slots(720, evidence)
    w3.verify_prefix_to_tail_transport(residues, evidence)
    wave = w3.WaveRasterCarrier(top, residues, inherited, sources, evidence, verify_stride=1)
    nslots = (top + 1) // 2
    addresses = np.arange(1, top + 1, 2, dtype=np.int32)
    owners = np.fromiter((wave.owner_odd(n) for n in range(1, top + 1, 2)),
                         dtype=np.int32, count=nslots)
    prime = (owners == addresses) & (addresses >= 3)
    def pack(flags):
        return int.from_bytes(np.packbits(flags, bitorder="little").tobytes(), "little")

    lower = pack(prime)
    assert lower.bit_count() == len(wave.odd_primes)
    upper = pack(prime[::-1])
    band = [q for q in sources if 29 < q <= math.isqrt(math.isqrt(top))]
    reflected = {q: pack(((owners == q) & ~prime)[::-1]) for q in band}
    rails = {str(r): pack(addresses % 12 == r) for r in (1, 3, 5, 7, 9, 11)}
    return lower, upper, reflected, rails, nslots, sources, evidence


def _c_odd_clip(lo, hi):
    """Bit i is the actual odd lower summand 2i+1."""
    return (1 << ((hi + 1) // 2)) - (1 << (lo // 2))


def _c_ledger(clip, lower, upper):
    low = clip & lower
    up = clip & upper
    wins = (low & up).bit_count()
    miss = (low & ~upper).bit_count()
    cc = (clip & ~(lower | upper)).bit_count()
    row = [clip.bit_count(), low.bit_count(), up.bit_count(), miss, cc, wins]
    assert row[1] == wins + miss and wins == row[1] + row[2] + cc - row[0]
    return row


def _c_flow(old, new, zone):
    c1, upper1 = old[zone], old["upper"]
    c2, upper2 = new[zone], new["upper"]
    common = c1 & c2
    rel = (common & upper2 & ~upper1).bit_count()
    blk = (common & upper1 & ~upper2).bit_count()
    enter = (c2 & ~c1 & upper2).bit_count()
    leave = (c1 & ~c2 & upper1).bit_count()
    assert (c2 & upper2).bit_count() - (c1 & upper1).bit_count() == rel - blk + enter - leave
    return [rel, blk, enter, leave]


def _c_alignment(E, ladder):
    """Exhaust all n in the core via the exact breakpoints of anchorLog(n) and anchorLog(2n)."""
    from bisect import bisect_right
    lo, hi = (E + 7) // 8, 3 * E // 8
    cuts = {lo, hi + 1}
    for bound in ladder:
        for cut in (bound, (bound + 1) // 2):
            if lo < cut <= hi:
                cuts.add(cut)
    cuts = sorted(cuts)
    aligned, first = 0, None
    for start, stop in zip(cuts, cuts[1:]):
        a = ladder[bisect_right(ladder, start) - 1]
        b = ladder[bisect_right(ladder, 2 * start) - 1]
        assert a <= start < stop and a <= stop - 1
        if 2 * a == b:
            aligned += stop - start
        elif first is None:
            first = [start, a, b]
    # Reflection y -> E/2-y permutes this core; its doubled image is E-2y.
    assert E // 2 - hi == lo and E // 2 - lo == hi
    return [aligned, hi - lo + 1, first]


def section_c():
    """Goldbach G-CIRCUIT following gcircuitMicro and the square-onset W3 carrier."""
    w3 = _c_w3()
    bases = [2 * 510510, math.factorial(10)]
    micro = [6 * (n // 3) + (0, 4, 2)[n % 3] for n in range(201)]
    assert sorted(micro) == list(range(0, 402, 2))
    top = max(bases) + max(micro) + 2
    lower, reverse, reflected, rails, nslots, sources, evidence = _c_wave_channels(w3, top)
    charts = {"dyadic": [1], "factorial": [1], "primorial": [1]}
    while charts["dyadic"][-1] <= top:
        charts["dyadic"].append(2 * charts["dyadic"][-1])
    for k in range(2, 15):
        charts["factorial"].append(k * charts["factorial"][-1])
    for prime in sources:
        charts["primorial"].append(prime * charts["primorial"][-1])
        if charts["primorial"][-1] > top:
            break

    def state(E):
        shift = nslots - E // 2
        full = _c_odd_clip(3, E // 2)
        core = _c_odd_clip((E + 7) // 8, 3 * E // 8)
        return {"upper": reverse >> shift, "full": full & lower, "core": core & lower}

    rows, summaries = [], []
    for base in bases:
        sample = []
        prev = None
        for i, offset in enumerate(micro):
            E = base + offset
            now = state(E)
            upper = now["upper"]
            full = _c_odd_clip(3, E // 2)
            core = _c_odd_clip((E + 7) // 8, 3 * E // 8)
            ledger = _c_ledger(full, lower, upper)
            core_ledger = _c_ledger(core, lower, upper)
            by_rail = {r: _c_ledger(full & mask, lower, upper) for r, mask in rails.items()}
            assert list(map(sum, zip(*by_rail.values()))) == ledger
            meso_first = _c_odd_clip(3, E // 4)
            m1 = _c_ledger(meso_first, lower, upper)
            m2 = _c_ledger(full & ~meso_first, lower, upper)
            assert [a + b for a, b in zip(m1, m2)] == ledger
            evidence.goldbach_omc_six_card_checks += 4 + len(by_rail)
            cap = math.isqrt(math.isqrt(E))
            by_owner = {}
            for q, packed in reflected.items():
                if q <= cap:
                    hit = packed >> (nslots - E // 2)
                    by_owner[str(q)] = [(hit & now["full"]).bit_count(),
                                        (hit & now["core"]).bit_count()]
            hits, core_hits = map(sum, zip(*by_owner.values()))
            assert hits <= ledger[3] and core_hits <= core_ledger[3]
            step2 = state(E + 2)
            increasing2 = {zone: _c_flow(now, step2, zone) for zone in ("full", "core")}
            assert increasing2["core"][-1] == 0
            evidence.gcircuit_step_conservation_checks += 2
            row = {"base": base, "i": i, "E": E, "target_mod12": E % 12, "ledger": ledger,
                   "core_ledger": core_ledger, "lower_rail_ledgers": by_rail,
                   "meso_left": m1, "meso_right": m2, "band1b_by_owner": by_owner,
                   "eligible_owners": len(by_owner), "hitting_owners": sum(v[0] > 0 for v in by_owner.values()),
                   "core_hitting_owners": sum(v[1] > 0 for v in by_owner.values()),
                   "band1b_hits": hits, "core_band1b_hits": core_hits,
                   "band1b_hit_ratio": [hits, ledger[3]], "band1b_to_witness_ratio": [hits, core_ledger[-1]],
                   "same_core_ratios": [[core_hits, core_ledger[3]], [core_hits, core_ledger[-1]]],
                   "increasing_plus2": increasing2, "micro_from_previous": None,
                   "aligned": {name: _c_alignment(E, ladder) for name, ladder in charts.items()}}
            if i:
                delta = offset - micro[i - 1]
                active = [q for q in sources if 3 <= q <= math.isqrt(max(E, base + micro[i-1]))]
                lock_ins = sum(w3.b_pulse_z(q, abs(delta)) for q in active)
                assert lock_ins == 0
                evidence.gcircuit_zero_lockin_checks += len(active)
                evidence.gcircuit_step_conservation_checks += 2
                exit_mask = prev["core"] & ~now["core"] & prev["upper"]
                exits = []
                while exit_mask:
                    index = (exit_mask & -exit_mask).bit_length() - 1
                    a = 2 * index + 1
                    exits.append([a, E - delta - a])
                    exit_mask ^= 1 << index
                row["micro_from_previous"] = {"delta": delta, "odd_owners_tested": len(active),
                                             "lock_ins": lock_ins, "core_exit_pairs_at_old_target": exits,
                                             **{zone: _c_flow(prev, now, zone) for zone in ("core", "full")}}
            prev = now
            sample.append(row)
        summary = {"base": base, "strictly_above": 31**4, "targets": len(sample),
                   "eligible_owner_counts": sorted({r["eligible_owners"] for r in sample}),
                   "zero_hit_targets": [r["E"] for r in sample if not r["band1b_hits"]],
                   "zero_core_hit_targets": [r["E"] for r in sample if not r["core_band1b_hits"]],
                   "min_core_witnesses": min(r["core_ledger"][-1] for r in sample),
                   "increasing_plus2_diode_exits": sum(r["increasing_plus2"]["core"][-1] for r in sample),
                   "direct_micro_core_exit_targets": [r["E"] for r in sample[1:]
                                                      if r["micro_from_previous"]["core"][-1]],
                   "ranges": {}}
        for key in ("band1b_hit_ratio", "band1b_to_witness_ratio"):
            order = sorted(sample, key=lambda r: Fraction(*r[key]))
            summary["ranges"][key] = {"min": [order[0]["E"], *order[0][key]],
                                      "max": [order[-1]["E"], *order[-1][key]]}
        summaries.append(summary)
        rows.extend(sample)
    return {"rows": rows, "anchor_summaries": summaries, "native_counts": evidence.to_dict(),
            "ledger_columns": ["odd_slots", "lower_primes", "upper_primes", "lower_prime_upper_composite",
                               "both_composite", "both_prime"],
            "definitions": {"windows": "Full odd 3<=a<=E/2; core E<=8a<=3E; meso bisects full at floor(E/4).",
                "flow": "[released,blocked,entered,exited] in the indicated direction; increasing_plus2 is tested separately for every target.",
                "band": "Upper LPF 29<q<=floor(E^(1/4)) on lower-prime rows. Hit ratio uses full misses; witness ratio divides full hits by core witnesses. same_core_ratios restrict numerator and denominators to core. All fractions store unreduced exact [numerator,denominator].",
                "owners": "Values at each eligible q are [full hits,core hits]. An eligible shielded q can have zero hits.",
                "lockin": "A common divisibility pulse forces q to divide the signed step; test the difference pulse on every odd source through the larger square cutoff.",
                "aligned": "[aligned integer addresses,all integer addresses,first failure [n,A(n),A(2n)] or null]. Tests m(2n)=m(n) at every core n; 2n in meso and 2(E/2-n)=E-2n. Doubling reaches the even sublattice of the meso window.",
                "carrier": "Run14B W3 WaveRasterCarrier, square cutoff, square-onset source pulses and live #013 checks at every new external first owner. Bit i is physical 2i+1; packed masks only encode already measured channels."},
            "checks": {"actual_micro_balances_full_and_core": len(rows) == 402,
                       "meso_and_rail_partitions": True, "increasing_plus2_diode": True,
                       "odd_prime_lockin_zero": True},
            "gates": {"C_band1b_active_every_target": all(r["band1b_hits"] > 0 for r in rows),
                      "C_band1b_to_core_witnesses_lt_one": all(r["band1b_hits"] < r["core_ledger"][-1] for r in rows),
                      "C_core_diode_increasing_plus2": True,
                      "C_core_diode_on_direct_micro": all(not s["direct_micro_core_exit_targets"] for s in summaries),
                      "C_doubling_alignment": all(r["aligned"]["dyadic"][0] == r["aligned"]["dyadic"][1] for r in rows),
                      "C_all_three_doubling_alignments": all(v[0] == v[1] for r in rows for v in r["aligned"].values())}}

def _d_operator():
    path = next((next(RESEARCH.glob("Run14B_FullFrontier*"))).glob("probe_r14b_w3_*.py"))
    spec = importlib.util.spec_from_file_location("r16b_legendre_native", path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    receipt = json.loads((path.parent / "receipt_r14b_w3.json").read_text())
    return module, receipt["results"]["section_A_legendre_plog_and_paths"]["by_scale"]


def _d_exact(x):
    """Hex integers encode even the exact ratios above the decimal conversion limit."""
    return [hex(x.numerator), hex(x.denominator)]


def _d_shell(s, primes, slots, op, audits, history):
    from collections import Counter, defaultdict
    from itertools import combinations, zip_longest

    z4 = math.isqrt(s)
    cut = math.isqrt((s + 1) ** 2 // (z4 + 1))
    t, strikes, coords = op.generate_tz4_wave_raster(s, primes, slots, audits)
    size = len(t)
    qs = [q for q in primes if z4 < q <= s]
    low = [q for q in qs if q <= cut]
    high = [q for q in qs if q > cut]
    hits = Counter()
    owners = Counter()
    endpoints = {}
    dual_hits = Counter()
    precursor_groups = defaultdict(list)
    prime_rails = Counter()
    owner_rails = Counter()
    gpf_rails = Counter()
    sample_by_rail = {}
    product_checks = 0
    for n in t:
        active = strikes[n]
        endpoint_clear = op.tdm_endpoint_pulse(s, n, primes, audits)
        assert bool(endpoint_clear) == (len(active) == 0)
        if endpoint_clear:
            prime_rails[n % 12] += 1
            continue
        q = active[0]
        u = n // q
        assert q * q <= n and all(left < right for left, right in zip(active, active[1:]))
        hits.update(active)
        owners[q] += 1
        owner_rails[q % 12] += 1
        endpoints[q] = (endpoints.get(q, (u, u))[0], u)
        dual_hits.update(combinations((p for p in active if p <= cut), 2))
        # Factor the cofactor using the live struck rows, then keep the escaping prime.
        remaining = u
        factors = [q]
        for p in active:
            while op.b_pulse_z(p, remaining):
                remaining //= p
                factors.append(p)
        if remaining > 1:
            assert remaining > s
            factors.append(remaining)
        assert factors == sorted(factors) and math.prod(factors) == n and factors[1] >= q
        g = factors[-1]
        e = factors.count(g)
        g_power = g ** e
        precursor = n // g_power
        assert g_power - g ** (e - 1) == (g - 1) * g ** (e - 1)
        assert op.b_pulse_z(g, precursor) == 0
        tw, slot = coords[n]
        op.verify_wave_shear_carrier(op.ANCHOR_A, tw, slot, g_power, precursor, 0, audits)
        precursor_groups[g, e].append((n, precursor))
        gpf_rails[g % 12] += 1
        product_checks += 1
        sample_by_rail.setdefault(str(q % 12), [n, tw, slot, q, u, g, e, precursor])

    gap_checks = 0
    first_gap = None
    for (g, e), positions in sorted(precursor_groups.items()):
        for (n0, m0), (n1, m1) in zip(positions, positions[1:]):
            assert n1 - n0 == g ** e * (m1 - m0)
            gap_checks += 1
            if first_gap is None:
                first_gap = [g, e, n0, n1, m0, m1]
    count_prime = sum(prime_rails.values())
    assert sum(owners.values()) + count_prime == size
    disc = {q: Fraction(hits[q] * q - size, q) for q in qs}
    residual = sum(disc[q] for q in low)
    residual_hi = sum(disc[q] for q in high)
    main_term = size * (1 - op.exact_fraction_sum([Fraction(1, q) for q in qs]))
    unc_sq = len(low) * sum(disc[q] ** 2 for q in low)
    covariance_by_block = {}
    band_rows = []
    paired_energy = Fraction(0)
    pair_credit = 0
    lower = z4
    while lower < cut:
        upper = min(2 * lower, cut)
        for rail_a, rail_b in [(1, 11), (5, 7)]:
            left = [q for q in low if lower < q <= upper and q % 12 == rail_a]
            right = [q for q in low if lower < q <= upper and q % 12 == rail_b]
            selected = sorted(left + right)
            if not selected:
                continue
            # Ascending within same fixed dyadic band, no optimization using signs.
            pairs = [tuple(q for q in pair if q is not None)
                     for pair in zip_longest(left, right)]
            energy = sum(sum(disc[q] for q in pair) ** 2 / len(pair) for pair in pairs)
            matched_hits = sum(dual_hits[tuple(sorted(pair))] for pair in pairs if len(pair) == 2)
            pair_credit += matched_hits
            paired_energy += energy
            band_rows.append({
                "limits": [lower, upper], "rails": [rail_a, rail_b], "sources": selected,
                "plog_mass": str(sum(Fraction(1, q) for q in selected)),
                "signed_discrepancy": str(sum(disc[q] for q in selected)),
                "paired_energy": str(energy), "matched_joint_hits": matched_hits,
                "matched_pairs": pairs,
            })
        lower = upper
    for i, q in enumerate(low):
        for r in low[i + 1:]:
            # Finite population covariance of physical row indicators on T.
            common = dual_hits[q, r]
            key = tuple(sorted((q % 12, r % 12)))
            stats = covariance_by_block.setdefault(key, [0, 0, 0, 0])
            stats[0] += 1
            stats[1] += common
            stats[2] += size * common - hits[q] * hits[r]
            stats[3] -= owners[q] * owners[r]  # distinct first-owner fibers are disjoint
    paired_sq = len(low) * paired_energy
    available = main_term - residual_hi + pair_credit
    # |union Q| <= all hit incidences minus true intersections of disjoint source pairs.
    assert size - sum(owners.values()) >= size - sum(hits.values()) + pair_credit
    assert residual * residual <= paired_sq <= unc_sq
    assert main_term > 0 and available > 0
    bound_floor = 0
    if paired_sq < available * available:
        # Smallest integer k >= available - sqrt(paired_sq), by rational comparisons.
        low_int, high_int = 0, size + 1
        while low_int < high_int:
            k = (low_int + high_int) // 2
            if k >= available or (available - k) ** 2 <= paired_sq:
                high_int = k
            else:
                low_int = k + 1
        bound_floor = low_int
    assert bound_floor <= count_prime
    historic = history[str(s)]
    historic_path = historic["path_LB_plog_typeI_Qlo_bound"]
    replay = (historic["T0_card"] == size and historic["cut_Qlo_S"] == cut
              and round(float(abs(residual) / size), 9) == historic_path["abs_res_lo_T0_over_T0"]["float_9dp"]
              and round(math.sqrt(float(unc_sq)) / size, 6) == historic_path["disp_cs_lo_T0_over_T0"])
    assert replay
    rails = [1, 5, 7, 11]
    return {
        "S": s, "z4": z4, "cut": cut, "T": size, "primes": count_prime,
        "owner_total": sum(owners.values()), "prime_rail_counts": [prime_rails[r] for r in rails],
        "lpf_rail_counts": [owner_rails[r] for r in rails], "gpf_rail_counts": [gpf_rails[r] for r in rails],
        "source_rows_q_all_hits_owned_first_u_last_u":
            [[q, hits[q], owners[q], *endpoints.get(q, (None, None))] for q in qs],
        "example_n_t_slot_q_u_g_e_precursor_by_lpf_rail": sample_by_rail,
        "gpf_newton_step_checks": product_checks, "gpf_gap_checks": gap_checks,
        "first_gpf_gap_g_e_n0_n1_m0_m1": first_gap, "signed_low": str(residual),
        "signed_low_by_rail": [str(sum(disc[q] for q in low if q % 12 == r)) for r in rails],
        "abs_low_over_T": float(abs(residual) / size), "signed_hi_hex": _d_exact(residual_hi),
        "main_term": float(main_term), "subbands": band_rows,
        "covariance_by_rail_pair": {f"{a}-{b}": v for (a, b), v in sorted(covariance_by_block.items())},
        "nonzero_low_intersections_q_r_count": [[q, r, n] for (q, r), n in sorted(dual_hits.items())],
        "matched_intersection_credit": pair_credit,
        "uncancelled_over_main": math.sqrt(float(unc_sq / main_term ** 2)),
        "paired_over_main": math.sqrt(float(paired_sq / main_term ** 2)),
        "paired_over_available_after_hi": math.sqrt(float(paired_sq / available ** 2)),
        "exact_squared_uncancelled_over_main_hex": _d_exact(unc_sq / main_term ** 2),
        "exact_squared_paired_over_main_hex": _d_exact(paired_sq / main_term ** 2),
        "exact_squared_paired_over_available_hex": _d_exact(paired_sq / available ** 2),
        "finite_prime_floor": bound_floor, "local_gate": paired_sq < main_term ** 2 and bound_floor > 0,
        "archived_low_replay": replay,
    }


def section_d():
    op, history = _d_operator()
    audits = op.NativeOperatorReceipts()
    primes = op.generate_primes_pure_pulse(10000, audits)
    slots, _ = op.build_wave0_coprime_slots(op.ANCHOR_A, audits)
    rows = [_d_shell(s, primes, slots, op, audits, history)
            for s in (100, 500, 1000, 2000, 5000, 10000)]
    return {
        "rows": rows, "checks": {"archived_T_and_discrepancy_replayed": all(r["archived_low_replay"] for r in rows),
                    "all_partitions": all(r["primes"] + r["owner_total"] == r["T"] for r in rows)},
        "gates": {"D_paired_survival": all(r["local_gate"] for r in rows)},
        "operators": {k: v for k, v in audits.to_dict().items() if v > 0},
        "provenance": ["Run14B W3 generate_tz4_wave_raster and source generator",
                       "LimitsAndBounds/GPFownershipRules.lean (gpfShellPrecursor)",
                       "Goldbach/Research/PairedContinuation/GCircuitDiodeAndRationalWeierstrassBridge.lean"],
        "definitions": {
            "carrier": "Open shell, 6! translation, T = prefix survivors through floor(sqrt(S)); complete tail up to S. No cutoff reduction at the Qlo analysis split.",
            "residual": "d_q = physical all-strike count h_q - |T|/q, signed residual sum d_q. LPF owner counts are a separate disjoint partition. Source count rows reconstruct every discrepancy.",
            "pairing": "Bins (a,min(2a,cut)] starting at z4, matched increasing q in rails (1,11) or (5,7), padding to singletons. B^2 = |Qlo| sum_G (sum_G d_q)^2/|G|. Cauchy-Schwarz by source block gives |res_lo| <= B <= sqrt(|Qlo| sum d_q^2).",
            "type_II": "Across uniform physical T, Cov(Hq,Hr)=(|T| j_qr - h_q h_r)/|T|^2. j_qr counts rows q*u with r|u. All other j_qr are zero. Rail-pair stats = [pairs, joint rows, summed covariance numerators, summed disjoint LPF covariance numerators].",
            "main": "main = |T|(1-sum_{z4<q<=S}1/q). Measured signed res_hi and matched joint cofactor hits J give pi_shell >= main - res_hi + J - B by the union bound after pairing each matched source. Ratio <1 for the low comparison alone does not pay the high tail.",
            "scope": "The finite floor uses actual owner placements for its energies and the high tail. Universal block-energy and high-tail bounds are open. R14 factors 12.99 and 27.94 are CS/residual at S=20000 for different carriers, outside this sweep.",
            "exact_ratios": "Nonnegative root of the reduced rational [hex numerator, hex denominator] in the corresponding exact_squared field. Rail order [1,5,7,11].",
        },
    }

def source_digests():
    eft = RESEARCH.parent
    names = ["research/Run14B_FullFrontier*/probe_*w2*.py","research/Run14B_FullFrontier*/probe_*w3*.py",
             "research/Run14B_FullFrontier*/receipt_*w2.json","research/Run14B_FullFrontier*/receipt_*w3.json",
             "research/Run15B_ExactClosure*/probe_*.py","research/Run16_Joint2D*/receipt_*.json",
             "Goldbach/Research/PairedContinuation/GCircuitDiodeAndRationalWeierstrassBridge.lean",
             "RiemannHypothesis/Research/Complex2DLatticeThetaPositivityBridge.lean",
             "RiemannHypothesis/Research/DualCrescentFlickerBeltramiAndEulerBallBridge.lean",
             "_a_NOTES/3592105.pdf","_a_NOTES/2304.13446v1.pdf"]
    files = [p for pat in names for p in eft.glob(pat)]
    assert len(files)==len(names)
    return {str(p.relative_to(eft)):hashlib.sha256(p.read_bytes()).hexdigest() for p in files}


def main():
    import os
    if not __debug__ or not sys.dont_write_bytecode or os.environ.get("OPENBLAS_NUM_THREADS")!="1":
        raise SystemExit("Run with OPENBLAS_NUM_THREADS=1 and python3 -B")
    sources = source_digests()
    results = {"A":section_a(),"B":section_b(),"C":section_c(),"D":section_d()}
    assert source_digests()==sources
    checks = {s:all(obj["checks"].values()) for s,obj in results.items()}
    gates = {k:bool(v) for group in results.values() for k,v in group["gates"].items()}
    b = results["B"]
    gates["B_five_histogram_leaves"] = all(r["histogram_16"]["premise"] for r in b["leaf"][:5])
    gates["B_five_voronoi_leaves"] = all(r["prime_voronoi"]["premise"] for r in b["leaf"][:5])
    gates["B_unadjusted_rational_grid_collision_free"] = all(r["nearest_low_duplicates"]==r["nearest_low_high_collisions"]==0 for r in b["quantized"])
    gates["C_conservation_and_no_odd_lock"] = all(results["C"]["checks"].values())
    gates["D_six_LPF_partitions"] = results["D"]["checks"]["all_partitions"]
    findings = {("R16B-POS-" if v else "R16B-GUARD-")+k.replace("_","-"):k for k,v in gates.items()}
    assert len(findings)==len(gates)
    results.update(gates=gates,finding_ids=findings,source_sha256=sources)
    native = {section+"_"+k:int(v) for section,key in (("B","native_counts"),("C","native_counts"),("D","operators"))
              for k,v in results[section][key].items() if v>0}
    canonical = json.dumps(results,sort_keys=True,separators=(",",":"),allow_nan=False).encode()
    assert canonical == json.dumps(json.loads(canonical),sort_keys=True,separators=(",",":"),allow_nan=False).encode()
    receipt = {"tier":"C","all_checks_ok":all(checks.values()),"checks":checks,"results":results,
               "results_sha256":hashlib.sha256(canonical).hexdigest(),"native_operator_receipts":native}
    assert receipt["all_checks_ok"]
    output = HERE/"receipt_r16b_c2flexp_scaleinv_rmhb_discrete.json"
    payload = json.dumps(receipt,sort_keys=True,separators=(",",":"),allow_nan=False).encode()+b"\n"
    output.write_bytes(payload)
    print(f"results_sha256={receipt['results_sha256']} file_sha256={hashlib.sha256(payload).hexdigest()}")


if __name__=="__main__":
    main()
