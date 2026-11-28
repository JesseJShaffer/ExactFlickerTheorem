"""Verify the degree, inventory and cubic signs for the three completed functions."""
from fractions import Fraction as F
from math import ceil, comb, floor, isqrt

from zero_free_sector import log_bounds, sector_floor


def matching_bounds(q, height, constant, below, above):
    """Bounds apply simultaneously to every potentially unsafe pair and every donor."""
    old = sector_floor(q, height, constant)
    degree = sector_floor(q, height + above, constant)
    if not 2 < old < degree or not 0 < below < height:
        raise ValueError("Invalid initial degree or height interval")
    # Use both sides of the classical 3 < pi < 22/7 enclosure.
    donor_slope = log_bounds(q * (height-below) / F(44, 7))[0] / F(44, 7)
    pair_slope = log_bounds(q * (height+above) / 6)[1] / 6
    if q == 1:
        top = ceil(log_bounds(height+above)[1])
        error = F(1038, 10000)*top + F(2573, 10000)*log_bounds(F(top))[1] + F(93675, 10000)
    else:
        ell = ceil(log_bounds(q*(height+above+2)/6)[1])
        if log_bounds(q*(height-below+2)/F(44, 7))[0] <= F(1567, 1000):
            raise ValueError("Conductor zero-count theorem outside its range")
        error = (F(22737, 100000)*ell + 2*log_bounds(F(1+ell))[1] - F(1, 2))/2
    err = ceil(error)
    donors = ceil(below*donor_slope-2*err)
    pairs = floor((above*pair_slope+2*err)/2)
    beta = F(degree*(degree-old), old-1)
    root_bound = isqrt(floor(beta))+1
    strip = 1/(4*height**2)
    inv_ratio_lo = ((height-below)/(height+above))**2*(1-strip)/(1+strip)**2
    if not 0 < root_bound < degree or not 0 < inv_ratio_lo <= 1:
        raise ValueError("Invalid cubic parameter range")
    test = root_bound*(1-inv_ratio_lo + F(root_bound+2, degree-root_bound))
    if pairs > donors or not 0 < test < 1:
        raise ValueError("Insufficient donor count or cubic sign margin")
    return old, degree, donors, pairs, root_bound, ceil(test*1000)


def cubic_controls():
    """Independent exact Sturm tests, including a missed conjugate pair and a contact."""
    from sympy import Poly, symbols
    x = symbols("x")
    cases = 0
    for d in (4, 7, 13, 64, 257):
        for excess in (F(-1, 4), F(0), F(1, 8), F(1), F(4), F(81, 4)):
            w = (1+excess/d)/(d-1)
            for ratio in (F(1, 4), F(1), F(4)):
                symbol = x**3+d*(2+ratio)*x**2+d*(d-1)*(1+w+2*ratio)*x+d*(d-1)*(d-2)*ratio*(1+w)
                cubic = Poly(symbol, x)
                count = sum(mult for _, mult in cubic.intervals())
                if excess <= 0 and count != 3:
                    raise ValueError("A sector-safe block lost reality")
                if excess > 0:
                    h = F(isqrt(ceil(excess)*10**6)+1, 1000)
                    if h < d and h*(abs(1/ratio-1)+(h+2)/(d-h)) < 1 and count != 3:
                        raise ValueError("Cubic sign test overstated its scope")
                cases += 1
    # The isolated bad quadratic itself must have a conjugate pair for positive excess.
    for d in (5, 13, 64):
        if Poly((x+d)**2+1, x).count_roots() != 0:
            raise ValueError("Bad quadratic control failed")
    return cases


def shift_conditions(degree, shift):
    """Certify the increasing-shift Bessel bounds using both ends of the log interval."""
    if shift < 10**6:
        return False
    lo, hi = log_bounds(F(shift))
    u, v = 3*lo/4, 3*hi/4
    if degree*v**4 <= 9*shift**2 and 4*degree*v**2 <= shift*(shift-1):
        return True
    if degree*u**4 > 9*shift**2 or 4*degree*u**2 > shift*(shift-1):
        return False
    raise ValueError("Log precision cannot decide the proposed shift")


def rotated_shift_conditions(degree, shift):
    """Test D U²/[n(n-1)] <= 1-n^(-1/8), U = log(32 n log n)/2."""
    if shift < 10**6:
        return False
    scale = 10**32
    def bracket(x):
        lo, hi = log_bounds(x)
        return F(floor(lo*scale),scale), F(ceil(hi*scale),scale)
    lo, hi = bracket(F(shift))
    lo = bracket(32*shift*lo)[0]/2
    hi = bracket(32*shift*hi)[1]/2
    def fits(u):
        slack = 1-degree*u*u/(shift*(shift-1))
        return slack >= 0 and shift*slack**8 >= 1
    if fits(hi):
        return True
    if not fits(lo):
        return False
    raise ValueError("Log enclosures do not resolve the rotated head threshold")


def first_rotated_shift(degree, upper):
    lower = 10**6-1
    if not rotated_shift_conditions(degree, upper):
        raise ValueError("Old shift does not bracket the new threshold")
    while upper-lower > 1:
        mid = (upper+lower)//2
        if rotated_shift_conditions(degree,mid):
            upper = mid
        else:
            lower = mid
    return upper


def phase_controls():
    """Check the real curvature, phase derivative, and the three signed envelopes."""
    from sympy import I, simplify, symbols
    a,b,u = symbols('a b u',real=True)
    c=a+I*b
    v=c*u**2/(1+c*u**2)
    logarithmic_slope=2*c*u/(1+c*u**2)
    if simplify(logarithmic_slope.diff(u)*u**2-2*(v-2*v**2)) != 0:
        raise ValueError("Complex product curvature identity failed")
    if simplify(logarithmic_slope.as_real_imag()[1]-2*b*u/((1+a*u*u)**2+(b*u*u)**2)) != 0:
        raise ValueError("Complex product phase derivative failed")
    # e>2 suffices for the first omitted source and all successive-term bounds.
    if not (F(16,2**9)<F(1,4) and F(3,2)**4/2**15<F(1,2)
            and F(3,2**6)<F(1,4) and F(4,3)/2**5<F(1,2)
            and F(1,2**6)<F(1,4) and 1/F(2**2)<F(1,2)):
        raise ValueError("Native theta-tail comparison failed")
    base=10**6
    L=log_bounds(F(base))[1]
    if not (L<14 and 32*L<isqrt(base) and (3*L/4)**2 < isqrt(base)
            and rotated_shift_conditions(64,base)):
        raise ValueError("Initial cutoff/variance constants failed")


def edge_model_controls():
    """Exact checks for the single source 0F1(;n+1/2;n²w) at the limiting edge."""
    for n, outer in ((16,F(1,2)),(64,F(1,3)),(256,F(7,25))):
        for x, desired in ((F(1,4),1),(outer,-1)):
            term = total = F(1)
            for k in range(1,20*n):
                term *= -n*n*x/(k*(n+F(1,2)+k-1))
                total += term
                ratio = n*n*x/((k+1)*(n+F(1,2)+k))
                if ratio <= 1 and abs(total) > abs(term)*ratio:
                    break
            else:
                raise ValueError("No certified alternating remainder")
            if total*desired <= 0:
                raise ValueError("Bessel edge sign disagrees")
        # At w=2 the limiting saddle solves t(1+t)=2. Bound both sums' tails.
        term = mass = F(1)
        moment = F(0)
        for k in range(1,2*n+1):
            term *= F(2*n*n)/(k*(n+F(1,2)+k-1))
            mass += term
            moment += k*term
        ratio=F(2*n*n)/((k+1)*(n+F(1,2)+k))
        tail=term*ratio/(1-ratio)
        moment_tail=k*tail+tail/(1-ratio)
        if not (F(97,100)<moment/(n*(mass+tail))
                <=(moment+moment_tail)/(n*mass)<F(103,100)):
            raise ValueError("Positive-axis saddle enclosure failed")


def catalan_controls():
    # Beta moments of the limiting inverse-zero measure, and their independent
    # quadratic-series recurrence from 1-h = w*h^2.
    moments = [F(1)]
    for k in range(20):
        beta_ratio = F(2*(2*k+1),k+2)
        moment = moments[-1]*beta_ratio
        if moment != sum(moments[i]*moments[k-i] for i in range(k+1)):
            raise ValueError("Saddle equation and density moments disagree")
        if moment != F(comb(2*k+2,k+1),k+2):
            raise ValueError("Central binomial normalization failed")
        moments.append(moment)


def smooth_comparison_controls():
    from sympy import Integer, Poly, expand, symbols
    x=symbols("x")
    def second_derivative(p):
        return expand(4*((x*x-1)*(p.diff(x,2)-2*p.diff(x)+p)+x*(p.diff(x)-p)))
    p=second_derivative(Integer(1))
    q=second_derivative(p)
    if p != 4*x*x-4*x-4 or q != 16*x**4-96*x**3+80*x*x+80*x-48:
        raise ValueError("Even physical derivative polynomials failed")
    if min(Poly(q.subs(x,x+8),x).all_coeffs()) <= 0:
        raise ValueError("Large-address sign of the fourth derivative failed")
    if 1-F(8,1024)-F(49200,1024**2) <= F(1,2):
        raise ValueError("Finite-address kernel debit failed")
    # A finite genus-zero analogue checks the all-real derivative and persistent
    # conjugate pair independently of the Bessel K differential equation.
    h=(x+2)*(x+5)*(x+11)
    eps=F(1,16)
    perturbed=Poly(((x+7)**2+eps**2)*h,x)
    deriv=perturbed.diff()
    if (perturbed.count_roots()!=3 or deriv.count_roots()!=4 or
            deriv.count_roots(-7-eps,-7+eps)!=1):
        raise ValueError("Conjugate-disk derivative regression")


def main():
    cases = cubic_controls()
    phase_controls()
    edge_model_controls()
    catalan_controls()
    smooth_comparison_controls()
    for name, q, t, c, below, above, start in (
        ("xi", 1, F(3_000_175_332_800), F(5558691, 10**6), 3072, 4096, 663525796887077),
        ("chi4", 4, F(10**8, 4), F(28, 5), 64, 80, 2213294266),
        ("chi12", 12, F(10**8, 12), F(28, 5), 54, 48, 656813372),
    ):
        old, d, donors, pairs, k, permille = matching_bounds(q, t, c, below, above)
        if not shift_conditions(d, start) or shift_conditions(d, start-1):
            raise ValueError("Documented shift transition changed")
        print(f"{name}: D={d}, gain={d-old}, donors>={donors}, pairs<={pairs}, "
              f"sqrt(B)<{k}, sign debit<={permille}/1000, shifts>={start}, all shifts through {d-start+1}")
        better = first_rotated_shift(d,start)
        if not rotated_shift_conditions(d,better) or rotated_shift_conditions(d,better-1):
            raise ValueError("Rotated shift boundary failed")
        print(f"{name}: rotated shift {better}, all shifts through {d-better+1}, "
              f"extra complete degrees {start-better}")
    print(f"{cases} exact cubic controls, 6 edge signs, 3 positive-axis means, 20 Catalan moments, phase/envelope and smooth-kernel controls passed")


if __name__ == "__main__":
    main()
