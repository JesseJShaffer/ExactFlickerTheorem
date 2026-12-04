"""Run 15B. Native integer carrier, coupled RMHB, independent Weil sides, clipped Euler tails."""
import bisect
import hashlib
import json
import math
import multiprocessing as multi
import time
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np
from mpmath import mp

LAB = Path(__file__).resolve().parent
LIMIT = 4 * 256**2
ANCHOR = math.factorial(6)
DIMS = (16, 32, 64, 128, 256)
CHARS = {"zeta": (1,), "m4": (0, 1, 0, -1), "m3": (0, 1, -1),
         "p12": (0, 1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 1)}
DELTAS = ("0.01", "0.05", "0.10", "0.25")
SIGMAS = ("0.60", "0.55", "0.52")


def b_pulse_z(d, x):
    return x // d - (x - 1) // d


def tdm_endpoint_pulse(x, primes, counts):
    t_wave,r_slot=divmod(x,ANCHOR)
    for d in primes:
        if d * d > x:
            break
        counts["b_pulse_z"] += 1
        addr=transport(t_wave,r_slot,d)
        counts["wave_shear_013"] += 1
        if b_pulse_z(d, addr):
            return 0
    return int(x >= 2)


def transport(t_wave, r_slot, d):
    x = ANCHOR * t_wave + r_slot
    # Transport the frozen tile's origin and its slot through the divisor grid.
    base_q, base_r = divmod(ANCHOR, d)
    delta, rem = divmod(t_wave * base_r + r_slot, d)
    u_cof = t_wave * base_q + delta
    assert ANCHOR * t_wave + r_slot == d * u_cof + rem and 0 <= rem < d
    return d * u_cof + rem


def carrier():
    counts = Counter()
    primes, powers = [], []
    for t in range(LIMIT // ANCHOR + 1):
        for r in range(max(0, 2 - t * ANCHOR), min(ANCHOR, LIMIT - t * ANCHOR + 1)):
            x = transport(t, r, 12)
            counts["wave_shear_013"] += 1
            counts["tdm_endpoint_pulse"] += 1
            if tdm_endpoint_pulse(x, primes, counts):
                primes.append(x)
    for p in primes:
        n, k = p, 1
        while n <= LIMIT:
            t, r = divmod(n, ANCHOR)
            addr = transport(t, r, p)
            assert b_pulse_z(p**k, addr) and not b_pulse_z(p**(k+1), addr)
            counts["b_pulse_z"] += 2
            counts["wave_shear_013"] += 1
            powers.append((addr, p, k))
            n *= p
            k += 1
    return primes, sorted(powers), counts


def rail_angles(primes):
    allowed = set(primes[2:])
    angle = {}
    for a in range(2, math.isqrt(LIMIT) + 1):
        for b in range(1, a):
            n = a*a + b*b
            if n in allowed:
                assert n not in angle
                angle[n] = 2*math.atan2(b, a) + (math.pi/2 if n % 12 == 5 else 0)
            n = a*a + a*b + b*b
            if n % 12 == 7 and n in allowed:
                assert n not in angle
                angle[n] = math.pi + 3*math.atan2(math.sqrt(3)*b, 2*a+b)
            n = 3*a*a - b*b
            if n % 12 == 11 and n in allowed:
                assert n not in angle
                angle[n] = 1.5*math.pi + (math.pi/2)*math.atanh(b/(a*math.sqrt(3)))/math.atanh(1/math.sqrt(3))
    assert angle.keys() == allowed
    return angle


def stieltjes(x, prime, weights):
    """Degree 0..7, normalized against the prime probability measure, P0 = 1."""
    mu = weights[prime] / weights[prime].sum()
    polys = [np.ones_like(x)]
    beta = 0.0
    for _ in range(7):
        v = polys[-1]
        alpha = np.dot(mu, x[prime]*v[prime]**2)
        u = (x - alpha) * v
        if len(polys) > 1:
            u -= beta * polys[-2]
        beta = math.sqrt(np.dot(mu, u[prime]**2))
        polys.append(u/beta)
    P = np.stack(polys, axis=1)
    gram = P[prime].T @ (mu[:, None]*P[prime])
    return P, float(np.max(abs(gram-np.eye(8))))


def congruence_blocks(phases, pol, weights, copies):
    """Exactly the paired azimuth block at difference k_j-k_i, evaluated only once."""
    pair = np.einsum('ni,nj->nij', pol[:, :4], pol).reshape(len(pol), 32)
    moments = (np.exp(1j*np.outer(np.arange(copies), phases)) @ (weights[:,None]*pair)).reshape(copies,4,8)
    diff = np.arange(copies)[None,:] - np.arange(copies)[:,None]
    blocks = moments[abs(diff)]
    blocks = np.where((diff < 0)[:,:,None,None], blocks.conj(), blocks)
    return tuple(blocks[:,:,:,i:i+4].transpose(0,2,1,3).reshape(4*copies,4*copies) for i in (0,4))


def part_a(powers, angles):
    rows, lift = [], None
    for m in DIMS:
        H = max(5000,4*m*m)
        node = [(n,p,k) for n,p,k in powers if p>3 and n<=H]
        n,p,k = np.array(node).T
        phi = np.array([e*angles[int(q)] % (2*math.pi) for q,e in zip(p,k)])
        prime = k==1
        w = np.log(p)/np.sqrt(n)*np.exp(-2*n/H)
        rank = np.searchsorted(n[prime], n, side="right")
        cdf = np.cumsum(w[prime]); cdf /= cdf[-1]
        psi = math.pi*cdf[rank-1]
        P, pure_err = stieltjes(np.cos(psi), prime, w)
        if m == 16:
            ids = np.searchsorted(cdf,[.125,.375,.625,.875])
            lift = (n[prime][ids].tolist(), P[prime][ids,:4].tolist())
        anchor = max(math.factorial(j) for j in range(1,12) if math.factorial(j)<=H//2)
        variants = {"weighted":P, "Plog_step":np.cos(np.outer(math.pi*(rank-.5)/sum(prime),np.arange(8))),
                    "Flog":np.cos(np.outer(2*np.arctan2(np.sqrt(n),math.sqrt(anchor)),np.arange(8)))}
        az = np.exp(1j*np.outer(phi,np.arange(1,m//4+1)))
        rng = np.random.default_rng(1400+m)
        def coeff():
            v = rng.standard_normal(m)+1j*rng.standard_normal(m)
            return v/np.linalg.norm(v)
        lo,hi,pp = coeff(),coeff(),coeff()
        for name,pol in variants.items():
            gram,cross = congruence_blocks(phi,pol,w,m//4)
            gpp,_ = congruence_blocks(phi[~prime],pol[~prime],w[~prime],m//4)
            eig = np.linalg.eigvalsh(gram-gpp)
            kap = float(eig[-1]/eig[0])
            dual = np.linalg.solve(gram,np.column_stack((gram,cross,gpp)))
            identity,mer,power = np.hsplit(dual,3)
            # Independent node-space RMHB test vector, including co-owned power rows.
            signal = np.zeros(len(n),dtype=complex)
            for ell in range(4):
                signal += pol[:,ell]*(az @ lo[ell::4]) + pol[:,ell+4]*(az @ hi[ell::4])
                signal += (~prime)*pol[:,ell]*(az @ pp[ell::4])
            rhs = az.conj().T @ ((w*signal)[:,None]*pol[:,:4])
            split = np.max(abs(np.linalg.solve(gram,rhs.ravel()) - (lo+mer@hi+power@pp)))
            ia,ib = np.unravel_index(np.argmax(abs(mer)),mer.shape)
            rec = {"M":m,"P_max":H,"basis":name,"n_prime":int(sum(prime)),"n_power":int(sum(~prime)),
                   "lambda_min":float(eig[0]),"lambda_max":float(eig[-1]),"kappa":kap,
                   "kappa_over_576M2":kap/(576*m*m),"dual_identity_max":float(np.max(abs(identity-np.eye(m)))),
                   "RMHB_split_max":float(split),"mer":float(np.max(abs(mer))),"pp":float(np.max(abs(power))),
                   "mer_peak_low_high":[[int(ia//4+1),int(ia%4)],[int(ib//4+1),int(4+ib%4)]]}
            rec["combined"]=max(rec["mer"],rec["pp"])
            if name=="weighted":
                rec["unmodulated_prime_orthogonality_error"]=pure_err
            rows.append(rec)
    return rows,lift


# Run 14B seed ordinals and Gaussian explicit-formula quadrature, reused read-only.
CHI_M4_ZERO_SEEDS = (
    "6.0209", "10.2438", "12.9881", "16.3426", "18.2920",
    "21.4506", "23.2784", "25.7288", "28.3596", "29.6564",
    "32.5922", "34.2000", "36.1429", "38.5119", "40.3227",
    "41.8071", "44.6179", "45.5996", "47.7416", "49.7231",
    "51.6861", "52.7688", "55.2675", "56.9344", "58.1167",
    "60.4217", "62.0086", "63.7146", "64.9762", "67.6369",
    "68.3659", "70.1859", "72.1555", "73.7676", "75.1431",
    "76.6963", "78.8100", "80.2101", "81.2140", "83.6667",
    "84.7317", "86.5777", "87.6297", "89.8011", "91.3497",
    "92.2375", "94.1666", "96.1360", "96.9617", "98.7553",
    "100.1349", "102.1414", "103.2881", "104.3333", "106.6945",
)

CHI_P12_ZERO_SEEDS = (
    "3.8046", "6.6922", "8.8906", "11.1884", "12.9662",
    "15.1815", "16.6326", "18.8844", "20.1039", "22.2858",
    "23.5613", "25.4116", "27.0139", "28.4422", "30.2040",
    "31.6481", "33.0371", "35.0274", "35.7780", "37.9268",
    "38.9740", "40.4842", "42.2351", "43.1928", "44.9488",
    "46.2434", "47.6464", "48.9437", "50.6825", "51.5014",
    "53.2530", "54.6647", "55.5580", "57.4628", "58.4499",
    "59.7153", "61.4686", "62.2828", "63.8743", "65.0861",
    "66.5593", "67.5067", "69.1301", "70.3522", "71.3828",
    "72.9307", "74.3657", "74.9521", "77.0656", "77.6499",
    "79.1231", "80.4680", "81.7219", "82.7429", "84.2275",
)


class DigammaTable60dps:
    """Shared 60-dps lookup table of `Re digamma((1/2 + a + i * j * h) / 2)` for `a in {0, 1}`."""

    def __init__(self, h_str: str = "0.05") -> None:
        mp.dps = 60
        self.h = mp.mpf(h_str)
        self.h_flt = float(h_str)
        self._cache: dict[int, list[object]] = {0: [], 1: []}

    def ensure_up_to(self, a_par: int, k_max: int) -> None:
        mp.dps = 60
        arr = self._cache[a_par]
        cur_len = len(arr)
        if k_max < cur_len:
            return
        half_plus_a = mp.mpf("0.5") + mp.mpf(a_par)
        for j in range(cur_len, k_max + 1):
            arr.append(mp.re(mp.digamma((half_plus_a + 1j * (j * self.h)) / 2)))

    def get(self, a_par: int, j: int) -> object:
        return self._cache[a_par][abs(j)]


def weil_system(chi, a_par, zeros, alpha_mp, xs_mp, ws_mp, pp_list, digamma_tbl, mixing):
    """
    Exact 60-dps Guinand-Weil explicit-formula matrix builder using Gaussian-modulated QAM basis:
      Phi_m(u) = (2*alpha/pi)^(1/4) * exp(-alpha*(u - x_m)^2 - i*w_m*u),
      Phi_hat_m(r) = (2*pi/alpha)^(1/4) * exp(-(r - w_m)^2/(4*alpha) + i*(r - w_m)*x_m),
      H_{mn}(r) = Phi_hat_m(r) * conj(Phi_hat_n(conj(r))).

    Exact Sign Convention (matching `GuinandWeilExplicitFormulaBridge.lean` & `14A-M2`):
      Z_{mn} = sum_rho H_{mn}((rho - 1/2) / i)
             = W_Arch[m, n] - (W_Prime_k1[m, n] + W_Prime_kge2[m, n]) - W_Pole_signed[m, n],
    where:
      W_Arch[m, n]        = log(q / pi) * g_{mn}(0) + (1 / (2*pi)) * int H_{mn}(t) Re psi((1/2 + a + i t)/2) dt,
      W_Prime_k1[m, n]    = sum_{p} (log p / sqrt(p)) * (chi(p) g_{mn}(log p) + conj(chi(p)) g_{mn}(-log p)),
      W_Prime_kge2[m, n]  = sum_{p^k, k>=2} (log p / p^(k/2)) * (chi(p^k) g_{mn}(k log p) + conj(chi(p^k)) g_{mn}(-k log p)),
      W_Pole_signed[m, n] = -(H_{mn}(i/2) + H_{mn}(-i/2)) for zeta (q = 1), and 0 for primitive chi (q >= 2).
    """
    mp.dps = 60
    q = len(chi)
    params = [(x, w) for w in ws_mp for x in xs_mp]
    M_full = len(params)
    c_hat = (2 * mp.pi / alpha_mp) ** mp.mpf("0.25")
    c_arch_pref = mp.sqrt(2 * mp.pi / alpha_mp)

    def phi_hat(m: int, r: object) -> object:
        xm, wm = params[m]
        return c_hat * mp.exp(-((r - wm) ** 2) / (4 * alpha_mp) + 1j * (r - wm) * xm)

    # Deduplicate (|dx|, mu_w) pairs exploiting exact conjugacy symmetry under dx -> -dx
    pair_keys: dict[tuple[int, int], tuple[object, object]] = {}
    idx_map: list[list[tuple[tuple[int, int], int]]] = [
        [((0, 0), 1)] * M_full for _ in range(M_full)
    ]
    for m in range(M_full):
        xm, wm = params[m]
        for n in range(m, M_full):
            xn, wn = params[n]
            dx = xm - xn
            mu = (wm + wn) / 2
            if dx < 0:
                dx_abs = -dx
                sgn = -1
            else:
                dx_abs = dx
                sgn = 1
            key = (int(round(float(dx_abs) * 1e9)), int(round(float(mu) * 1e9)))
            if key not in pair_keys:
                pair_keys[key] = (dx_abs, mu)
            idx_map[m][n] = (key, sgn)

    dx_vals = {k[0]: pair_keys[k][0] for k in pair_keys}
    mu_vals = {k[1]: pair_keys[k][1] for k in pair_keys}

    # 1. Prime-power sums W_Prime_k1 (k=1) and W_Prime_kge2 (k>=2) via #013 carrier
    max_dx = max(float(v) for v in dx_vals.values())
    y_cut = max_dx + math.sqrt(265.0 / float(alpha_mp))
    n_cut = min(LIMIT, int(math.exp(min(y_cut, math.log(LIMIT)))) + 1)

    S_k1: dict[tuple[int, int], object] = {k: mp.mpc(0) for k in pair_keys}
    S_k2: dict[tuple[int, int], object] = {k: mp.mpc(0) for k in pair_keys}
    used_k1_count = 0
    used_k2_count = 0
    for n_val, p_val, k_pow in pp_list:
        if n_val > n_cut:
            break
        c_val = chi[n_val % q]
        if c_val == 0:
            continue
        if k_pow == 1:
            used_k1_count += 1
        else:
            used_k2_count += 1
        yn = mp.log(n_val)
        bw = (mp.log(p_val) / mp.sqrt(n_val)) * mp.exp(-(alpha_mp / 2) * yn * yn) * (2 * c_val)
        ch_d: dict[int, object] = {}
        sh_d: dict[int, object] = {}
        for dk, dv in dx_vals.items():
            if dv == 0:
                ch_d[dk] = mp.mpf(1)
                sh_d[dk] = mp.mpf(0)
            else:
                ez = mp.exp(alpha_mp * dv * yn)
                ezi = 1 / ez
                ch_d[dk] = (ez + ezi) / 2
                sh_d[dk] = (ez - ezi) / 2
        co_m: dict[int, object] = {}
        si_m: dict[int, object] = {}
        for mk, mv in mu_vals.items():
            if mv == 0:
                co_m[mk] = mp.mpf(1)
                si_m[mk] = mp.mpf(0)
            else:
                co_m[mk] = mp.cos(mv * yn)
                si_m[mk] = mp.sin(mv * yn)
        tgt = S_k1 if k_pow == 1 else S_k2
        for key in pair_keys:
            dk, mk = key
            tgt[key] += bw * mp.mpc(ch_d[dk] * co_m[mk], -sh_d[dk] * si_m[mk])

    # 2. Archimedean integral via locally centered exponentially convergent trapezoidal rule
    R_int = math.sqrt(250.0 * float(alpha_mp))
    max_t_need = max(abs(float(v)) for v in mu_vals.values()) + R_int + 1.0
    k_grid_max = int(math.ceil(max_t_need / digamma_tbl.h_flt)) + 1
    digamma_tbl.ensure_up_to(a_par, k_grid_max)

    h_mp = digamma_tbl.h
    scale = h_mp / (2 * mp.pi)
    I_arch: dict[tuple[int, int], object] = {}
    for mk, mv in mu_vals.items():
        j_lo = int(math.floor((float(mv) - R_int) / digamma_tbl.h_flt))
        j_hi = int(math.ceil((float(mv) + R_int) / digamma_tbl.h_flt))
        gp = [
            mp.exp(-((j * h_mp - mv) ** 2) / (2 * alpha_mp)) * digamma_tbl.get(a_par, j)
            for j in range(j_lo, j_hi + 1)
        ]
        for dk, dv in dx_vals.items():
            if (dk, mk) not in pair_keys:
                continue
            if dv == 0:
                I_arch[(dk, mk)] = scale * mp.fsum(gp)
            else:
                step_e = mp.exp(1j * dv * h_mp)
                cur_e = mp.exp(1j * dv * (j_lo * h_mp))
                s_acc = mp.mpc(0)
                for val in gp:
                    s_acc += val * cur_e
                    cur_e *= step_e
                I_arch[(dk, mk)] = scale * s_acc

    # 3. Assemble full M_full x M_full matrices at 60-dps and extract exact nested principal blocks
    log_q_pi = mp.log(mp.mpf(q) / mp.pi)
    ph_ip = [phi_hat(m, mp.mpc(0, "0.5")) for m in range(M_full)]
    ph_im = [phi_hat(m, mp.mpc(0, "-0.5")) for m in range(M_full)]
    ph_z_pos = [[phi_hat(m, g) for g in zeros] for m in range(M_full)]
    ph_z_neg = [[phi_hat(m, -g) for g in zeros] for m in range(M_full)]

    T = mp.matrix(mixing)
    W, Z = mp.matrix(M_full), mp.matrix(M_full)
    pos, neg = mp.matrix(M_full), mp.matrix(M_full)
    for m,(xm,wm) in enumerate(params):
        for n in range(m,M_full):
            xn,wn = params[n]
            key,sgn = idx_map[m][n]
            pick = (lambda a:a) if sgn==1 else mp.conj
            g0 = mp.exp(-alpha_mp*(xm-xn)**2/2-(wm-wn)**2/(8*alpha_mp)-1j*(wm-wn)*(xm+xn)/2)
            arch = c_arch_pref * mp.exp(-(wm-wn)**2/(8*alpha_mp)-1j*(wm*xm-wn*xn))
            positive = log_q_pi*g0 + arch*pick(I_arch[key])
            negative = g0*pick(S_k1[key]+S_k2[key])
            if q==1:
                positive += ph_ip[m]*mp.conj(ph_im[n])+ph_im[m]*mp.conj(ph_ip[n])
            zval = mp.fsum(ph_z_pos[m][j]*mp.conj(ph_z_pos[n][j])+ph_z_neg[m][j]*mp.conj(ph_z_neg[n][j])
                           for j in range(len(zeros)))
            val = positive-negative
            W[m,n],W[n,m] = val,mp.conj(val)
            pos[m,n],pos[n,m] = positive,mp.conj(positive)
            neg[m,n],neg[n,m] = negative,mp.conj(negative)
            Z[m,n],Z[n,m] = zval,mp.conj(zval)
    W,Z = T*W*T.H,T*Z*T.H
    top = lambda a: max(abs(v) for v in a)
    out = {"M":M_full,"prime_cutoff":n_cut,"prime_rows":used_k1_count,"power_rows":used_k2_count,
           "alpha":float(alpha_mp),"W_minus_Z":float(top(W-Z)),"lambda_on":float(mp.eighe(W,eigvals_only=True)[0]),
           "synthetic":{}}
    for ds in DELTAS:
        d = mp.mpf(ds)
        delta = mp.matrix(M_full)
        for g in (zeros[0],-zeros[0]):
            plus = mp.matrix([phi_hat(i,g+1j*d) for i in range(M_full)])
            minus = mp.matrix([phi_hat(i,g-1j*d) for i in range(M_full)])
            delta += plus*minus.H+minus*plus.H
        pert = W + T*delta*T.H
        eig,vec = mp.eighe(pert)
        v = vec[:,0]
        disc = mp.re((v.H*(T*pos*T.H)*v)[0]-(v.H*(T*(neg-delta)*T.H)*v)[0])
        assert abs(disc-eig[0])<mp.mpf('1e-50')
        out["synthetic"][ds] = {"lambda_min":float(eig[0]),"signed_discrepancy":float(disc)}
    return out


def weighted_lift(primes):
    """Linear combination of four entire Gaussian packets by the sampled Stieltjes columns."""
    mp.dps=60
    ps=[p for p in primes if 5<=p<=5000]
    w=[mp.log(p)/mp.sqrt(p)*mp.exp(-mp.mpf(p)/2500) for p in ps]
    total=mp.fsum(w)
    mu=[v/total for v in w]
    cum=mp.mpf(0); coords=[]; quantiles=[]
    for i,v in enumerate(mu):
        cum+=v; coords.append(mp.cos(mp.pi*cum))
        if len(quantiles)<4 and cum>=(2*len(quantiles)+1)/mp.mpf(8):
            quantiles.append(i)
    polys=[[mp.mpf(1)]*len(ps)]
    beta=mp.mpf(0)
    for j in range(3):
        last=polys[j]
        alpha=mp.fsum(a*x*y*y for a,x,y in zip(mu,coords,last))
        prev=polys[j-1] if j else [0]*len(ps)
        u=[(x-alpha)*y-beta*z for x,y,z in zip(coords,last,prev)]
        beta=mp.sqrt(mp.fsum(a*t*t for a,t in zip(mu,u)))
        polys.append([t/beta for t in u])
    return [ps[i] for i in quantiles], [[row[i]/2 for i in quantiles] for row in polys]


def part_b(channel):
    mp.dps=60
    chi=CHARS[channel]
    fun=mp.zeta if channel=="zeta" else lambda s:mp.dirichlet(s,chi)
    if channel=="zeta":
        roots=[mp.zetazero(j) for j in range(1,56)]
    else:
        seeds=CHI_M4_ZERO_SEEDS if channel=="m4" else CHI_P12_ZERO_SEEDS
        roots=[mp.findroot(fun,mp.mpc("0.5",g)) for g in seeds]
    zeros=[r.imag for r in roots]
    assert all(a<b for a,b in zip(zeros,zeros[1:]))
    err=max(abs(fun(r)) for r in roots)
    dev=max(abs(r.real-mp.mpf(".5")) for r in roots)
    assert max(err,dev)<mp.mpf("1e-48")
    ints=DigammaTable60dps("0.04")
    par=int(channel=="m4")
    nodes,mix=weighted_lift(PRIMES)
    a=mp.mpf("3.5")
    weighted=weil_system(chi,par,zeros,a,[-mp.mpf(".22"),mp.mpf(".22")],[-mp.mpf(8),mp.mpf(8)],POWERS,ints,mix)
    gap=mp.mpf(f"{float((zeros[1]-zeros[0])**2/14):.6f}")
    targeted=weil_system(chi,par,zeros,gap,[-mp.mpf("1.10"),mp.mpf("1.10")],[-zeros[0],zeros[0]],POWERS,ints,mp.eye(4))
    return channel,{"positive_zero_count":len(zeros),"ordinates":[mp.nstr(g,58) for g in zeros],
                    "max_L_residual":float(err),"max_real_deviation":float(dev),"weight_lift_addresses":nodes,
                    "weighted":weighted,"node":targeted}


def fixed(z):
    return int(mp.nint(z.real*SCALE)), int(mp.nint(z.imag*SCALE))


def times(a,b):
    x,y=a; u,v=b
    return (x*u-y*v)//SCALE,(x*v+y*u)//SCALE


def unfixed(a):
    return mp.mpc(*a)/SCALE


def higher_terminal(s, label, factors, zeta_cache):
    """Möbius inversion of absolutely convergent Euler logs for Re(ms)>1, m>=2."""
    chi=CHARS[label]
    exponents=[]
    for m in range(2,20):
        divisors=[p for p in PRIMES[:8] if p<=m and b_pulse_z(p,m)]
        if any(b_pulse_z(p*p,m) for p in divisors):
            continue
        mu=(-1)**len(divisors)
        exponents.append((m,mu))
    # At the terminal cut all ramified factors have been stripped. For even m all
    # three characters have the same filtered zeta, including the conductor primes.
    need=[m for m,_ in exponents if m%2 or m not in zeta_cache]
    bit_positions={m:[j for j in range(5) if m & (1<<j)] for m in need}
    filters={m:(SCALE,0) for m in need}
    for p,z in zip(PRIMES,factors):
        signs=chi[p%len(chi)]
        sq=times(z,z)
        # Binary powering shares z^2,z^4,z^8,z^16 across the squarefree exponents.
        fourth=times(sq,sq); eighth=times(fourth,fourth); sixteenth=times(eighth,eighth)
        pow2=(z,sq,fourth,eighth,sixteenth)
        for m in need:
            c=1 if m%2==0 else signs
            if not c: continue
            bits=bit_positions[m]
            value=pow2[bits[0]]
            for j in bits[1:]:
                value=times(value,pow2[j])
            a,b=value
            filters[m]=times(filters[m],(SCALE-c*a,-c*b))
    logs={}
    for m in need:
        value=mp.zeta(m*s) if m%2==0 else mp.dirichlet(m*s,chi)
        logs[m]=mp.log(value*unfixed(filters[m]))
        if m%2==0: zeta_cache[m]=logs[m]
    logs.update(zeta_cache)
    H=mp.mpf(LIMIT)
    alpha=20*s.real
    radius=H**(1-alpha)/(20*(alpha-1)*(1-H**(-s.real))*(1-H**(-alpha)))
    # A real Euler majorant at 2 sigma controls principal log branches for every m.
    assert mp.log(mp.zeta(2*s.real)*(1-2**(-2*s.real))*(1-3**(-2*s.real)))<mp.pi
    return -mp.fsum(mu*logs[m]/m for m,mu in exponents),radius


def track_one(s, label, height, factors, zeta_cache):
    """Stream the canonical analytic L times its finite filter. No Euler product in the open strip is assumed."""
    chi=CHARS[label]
    val=fixed(mp.dirichlet(s,chi))
    prefix=(0,0)
    prev=None; inside0=None; transitions=[]; last_bad=None; first_good=None
    smallest_margin=2*SCALE*SCALE
    checkpoints={3, 101, 769, 50000, LIMIT}
    log_turn=0
    saved={}
    for j,(p,z) in enumerate(zip(PRIMES,factors)):
        c=chi[p%len(chi)]
        if c:
            a,b=z
            old=val
            val=times(val,(SCALE-c*a,-c*b))
            prefix=(prefix[0]+c*a,prefix[1]+c*b)
            # Euler step arg(1-c*z) lies in (-pi/2,pi/2). Detect its branch cut crossing.
            if old[1]>=0>val[1] and old[0]*val[1]-old[1]*val[0]>0: log_turn+=1
            if old[1]<0<=val[1] and old[0]*val[1]-old[1]*val[0]<0: log_turn-=1
        if p<3: continue
        radius2=(val[0]-SCALE)**2+val[1]**2
        inside=radius2<SCALE*SCALE
        smallest_margin=min(smallest_margin,abs(radius2-SCALE*SCALE))
        if p==3: inside0=inside
        if inside and first_good is None: first_good=p
        if not inside: last_bad=(PRIMES[j+1]-1 if j+1<len(PRIMES) else LIMIT)
        changed=prev is not None and inside!=prev
        if changed: transitions.append([int(p),inside])
        following=PRIMES[j+1] if j+1<len(PRIMES) else LIMIT+1
        if changed or any(p<=b<following for b in checkpoints):
            saved[p]=(val,prefix,log_turn)
        prev=inside
    l_end=mp.log(unfixed(val))+2j*mp.pi*log_turn
    he,omitted=higher_terminal(s,label,factors,zeta_cache)
    # Recompute every clipped crossing independently from an ordinary complex product.
    p_arr=np.array(PRIMES)
    chars=np.array(chi)[p_arr%len(chi)]
    z_np=chars*np.exp(-complex(s)*np.log(p_arr))
    scan=complex(mp.dirichlet(s,chi))*np.cumprod(1-z_np)
    states=abs(scan-1)<1
    expected=[[int(p_arr[i]),bool(states[i])] for i in range(2,len(states)) if states[i]!=states[i-1]]
    assert expected==transitions and bool(states[1])==inside0
    checkpoint_delta=max(abs(complex(unfixed(v))-scan[bisect.bisect_left(PRIMES,p)]) for p,(v,_,_) in saved.items())
    assert checkpoint_delta<1e-8 and smallest_margin/SCALE**2>1e-9
    # Tier C numerical allowance, distinct from the proven analytic truncation bound.
    error=omitted+mp.mpf("1e-47")
    samples=[]
    for p,(value,pr,tr) in saved.items():
        log_here=mp.log(unfixed(value))+2j*mp.pi*tr
        linear=unfixed((prefix[0]-pr[0],prefix[1]-pr[1]))
        higher=log_here-l_end-linear+he
        first=l_end-he+linear
        assert abs(mp.exp(first+higher)-unfixed(value))<mp.mpf('1e-45')
        ux,uy=float(higher.real),float(higher.imag)
        samples.append({"p":p,"ball_distance":float(abs(unfixed(value)-1)),
                        "linear_finite":[float(linear.real),float(linear.imag)],
                        "S1_continued_center":[float(first.real),float(first.imag)],
                        "Sge2_center":[ux,uy],"Sge2_50dps":[mp.nstr(higher.real,50),mp.nstr(higher.imag,50)],"S1_continued_50dps":[mp.nstr(first.real,50),mp.nstr(first.imag,50)],"Sge2_abs_upper":float(abs(higher)+error),
                        "Sge2_outside_disk2_certified":bool(abs(higher-mp.mpf(".5"))-error>mp.mpf(".5"))})
    # The disk belongs to u(ks); the exact identity has this sign for every integer k >= 2.
    surplus=(2*s.real-1)/abs(s)**2
    assert surplus>0
    for k in (2,3,5):
        u=1-1/(k*s)
        assert abs(abs(u-(1-mp.mpf(1)/k))**2-1/mp.mpf(k)**2+surplus/k**2)<mp.mpf('1e-45')
    return {"sigma":str(s.real),"t":height,"chi":label,"first_entry":first_good,"start_inside":inside0,
            "last_outside_integer_B":last_bad,"B_ub":3 if last_bad is None else (last_bad+1 if last_bad<LIMIT else None),
            "outside_at_horizon":not prev,"transitions":transitions,"min_squared_threshold_margin":smallest_margin/SCALE**2,
            "independent_product_max_delta":float(checkpoint_delta),"mobius_omitted_bound":float(omitted),"H_remainder_radius":float(error),"newtonian_disk_margin_k2":float(surplus/4),"samples":samples}


def part_c(task):
    height,labels=task
    mp.dps=55
    t=mp.mpf(height)
    logs=[mp.log(p) for p in PRIMES]
    phases=[mp.exp(-1j*t*l) for l in logs]
    result=[]
    for sig in SIGMAS:
        s=mp.mpc(sig,t)
        factors=[fixed(z*mp.exp(-s.real*l)) for z,l in zip(phases,logs)]
        zeta_cache={}
        for name in labels:
            result.append(track_one(s,name,height,factors,zeta_cache))
    return result


def parallax(rows):
    """Matched-B comparison. A phase-blind function of B cannot distinguish opposite labels."""
    p=np.array(PRIMES)
    w=np.log(p)/np.sqrt(p)*np.exp(-2*p/LIMIT)
    cum=np.cumsum(w)/sum(w)
    def compress(r):
        return r/(1+r)
    bset={3,101,769,50000,LIMIT}
    for row in rows:
        bset.update(b for b,_ in row["transitions"])
    examples=[]
    mixed=0
    for b in sorted(bset):
        pos=bisect.bisect_right(PRIMES,b)
        labels={}
        for row in rows:
            state=row["start_inside"]
            for addr,new in row["transitions"]:
                if addr>b: break
                state=new
            labels.setdefault(state,[row["chi"],row["sigma"],row["t"]])
        if len(labels)==2:
            mixed+=1
            if len(examples)<4:
                examples.append({"B":b,"Plog_minus_log":compress(pos)-compress(math.log1p(b)),
                                 "CDF_minus_Plog":compress(cum[pos-1]/max(1e-300,1-cum[pos-1]))-compress(pos),
                                 "inside":labels[True],"outside":labels[False]})
    return {"tested_addresses":len(bset),"mixed_addresses":mixed,"examples":examples}


def main():
    global PRIMES, POWERS, SCALE
    start=time.monotonic()
    SCALE=10**55
    PRIMES,POWERS,counts=carrier()
    angles=rail_angles(PRIMES)
    counts["four_rail_factorizations"]=len(angles)
    labels=["m4","m3","p12"]
    tasks=[(str(t),labels) for t in (10,50,100,250,500,1000,2000)]
    # First positive line-zero heights (rounded), plus the archived chi12 phase stress case.
    tasks.extend([("6.020948904697596",["m4"]),("8.039737155681466",["m3"]),
                  ("3.804627633100",["p12"]),("785.65",["p12"])])
    with ProcessPoolExecutor(max_workers=6,mp_context=multi.get_context("fork")) as pool:
        b_jobs=[pool.submit(part_b,c) for c in ("zeta","m4","p12")]
        c_jobs=[pool.submit(part_c,key) for key in tasks]
        a,lift=part_a(POWERS,angles)
        b=dict(f.result() for f in b_jobs)
        c=[row for f in c_jobs for row in f.result()]
    assert all(item["weight_lift_addresses"]==lift[0] for item in b.values())
    counts["verified_zero_residuals"]=sum(x["positive_zero_count"] for x in b.values())
    counts["paired_matrix_cells"]=len(a)
    counts["deep_strip_rows"]=len(c)
    counters=dict(counts)
    assert all(type(x) is int and x>0 for x in counters.values())
    floor=[x for x in a if x["basis"]=="weighted"]
    checks={"all_duals_and_splits":all(x["dual_identity_max"]<1e-10 and x["RMHB_split_max"]<1e-12 for x in a),
            "gate_A":all(x["mer"]<.10 and x["kappa_over_576M2"]<1 for x in floor),
            "combined_below_historical_floor":all(x["combined"]<.68 for x in floor),
            "B_all_WZ":all(y["W_minus_Z"]<1e-25 for x in b.values() for y in (x["weighted"],x["node"])),
            "B_all_online_positive":all(y["lambda_on"]>0 for x in b.values() for y in (x["weighted"],x["node"])),
            "B_all_synthetic_negative":all(v["signed_discrepancy"]<0 for x in b.values() for y in (x["weighted"],x["node"]) for v in y["synthetic"].values())}
    assert checks["all_duals_and_splits"]
    baseline_file = LAB.parent/"Run14B_FullFrontier_Parallax_3DQAM_GCircuit_Lab"/"receipt_r14b_w1.json"
    def old_rows(obj):
        if isinstance(obj,dict):
            for key,value in obj.items():
                if key=="ii_plog_step_equator" and isinstance(value,list) and "E_A_combined" in value[0]:
                    return value
                match=old_rows(value)
                if match: return match
        return None
    archived=old_rows(json.loads(baseline_file.read_text()))
    plog={x["M"]:x["combined"] for x in a if x["basis"]=="Plog_step"}
    historical_diff=max(abs(plog[x["M"]]-x["E_A_combined"]["norm_max"]) for x in archived)
    assert historical_diff<1e-12
    out={"run14_plog_replay_max_delta":historical_diff,"tier":"C","anchor":ANCHOR,"horizon":LIMIT,"rail_counts":{str(r):sum(p%12==r for p in angles) for r in (1,5,7,11)},
         "native_operator_receipts":counters,"A":a,"B":b,"C":c,"parallax":parallax(c),"gates":checks}
    digest=hashlib.sha256(json.dumps(out,sort_keys=True,separators=(",",":"),allow_nan=False).encode()).hexdigest()
    receipt={"all_checks_ok":True,"native_operator_receipts":counters,"results":out,"results_sha256":digest}
    (LAB/"receipt_r15b_weighted_cdf_c1_c3.json").write_text(json.dumps(receipt,sort_keys=True,indent=2,allow_nan=False)+"\n")
    print(json.dumps({"results_sha256":digest,"elapsed_seconds":round(time.monotonic()-start,3),"gates":checks}),flush=True)


if __name__=="__main__":
    main()
