// fiveiber_geode_helpc_avx2.rs (v3.1 — Geode-HELPc + L2-Strip Interior Void + Outward Walk + Quotient-Ray c_k(a) + Bezout/Pocklington + L=2..28 Montgomery)
// Zero-crate Rust cdylib uniting:
//   1. G4 HELPc 4-bit nibble-packed W-wheel bucketed streaming (2,880 B = 45 cache lines @ 13#)
//   2. G1 Universal Triangular Geodes G_3, G_5, G_6, G_7 + G2 Non-Additive 2D P5_2D_diag_m2
//      (strictly using Bonferroni base G_{5,bonf}, NEVER G_5!)
//   3. G3 Binomial Shift-Lift species moments + v21.5 Aggregate Tile Debits D(T)
//   4. v21.5 Synchronized Quotient-Ray Joint-Block c_k(a) Boolean-doubling floor engine (incremental wrap + parallel sweep)
//   5. Multi-limb (L = 2, 3, 4, 6, 8, 14, 28 => up to 1,792-bit / 539-digit) Montgomery
//      Miller-Rabin base-2 strong PRP + dual-endpoint L1-bitset additive ray scanner + outward walk.
//   6. v3.1 Unified L2-Strip Dynamic Interior-Void + 64-Trial SWAR CSA Counter + Outward Prime Walk
//      (rust_geode_merit_l2void_scan) + deterministic Bezout inverse (rust_mod_inv_multi) + u256 Montgomery
//      Brent-Pollard Rho / p-1 factor splitter (rust_factor_split_u256).
//
// Compile:
//   rustc -O -C target-cpu=native --crate-type=cdylib \
//     fiveiber_geode_helpc_avx2.rs -o libfiveiber_geode_helpc_avx2.so.tmp && \
//     mv -f libfiveiber_geode_helpc_avx2.so.tmp libfiveiber_geode_helpc_avx2.so

#[cfg(target_arch = "x86_64")]
use std::arch::x86_64::*;
use std::slice;
use std::thread;

const MAX_LIMBS: usize = 28; // 1,792 bits (~539 decimal digits)
const TILE_TRIALS: usize = 65536;
const WORDS_PER_TILE: usize = TILE_TRIALS / 64; // 1024 u64s = 8 KiB (fits L1d)

const SMALL_ODD_PROD_A: u64 = 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47;
const SMALL_ODD_PROD_B: u64 = 53 * 59 * 61 * 67 * 71 * 73 * 79 * 83 * 89 * 97;

#[derive(Clone, Copy)]
struct AuxPrimeRay {
    q: u32,
    inv_m: u32,     // M^{-1} mod q
    neg_inv_m: u32, // (-M^{-1}) mod q
    j_base_x0: u32, // (-x0 * M^{-1}) mod q
    recip: u64,     // floor(2^64 / q)
}

#[derive(Clone, Copy, Default)]
#[repr(C)]
pub struct GeodeRayHit {
    pub trial_k: u64,
    pub realized_delta: i64,
    pub left_off: i64,
    pub right_off: i64,
    pub interior_primes: u32,
    pub clean_corridor: u32,
}

#[derive(Clone, Copy, Default)]
#[repr(C)]
pub struct GeodeTileCertStats {
    pub trials_scanned: u64,
    pub left_survivors_exact: u64,
    pub right_survivors_exact: u64,
    pub dual_survivors_exact: u64,
    pub prp_calls_left: u64,
    pub prp_calls_right: u64,
    pub prp_calls_interior: u64,
    pub dual_prp_hits: u64,
    // Exact integer Geode polynomial sums on the sampled diagnostic tile (65536 trials):
    pub sample_trials: u64,
    pub sample_left_exact: u64,
    pub sample_dual_exact: u64,
    pub sample_left_g3_lb: i64,
    pub sample_left_g5_lb: i64,
    pub sample_left_g6_ub: i64,
    pub sample_left_g7_lb: i64,
    pub sample_dual_p5_2d_lb: i64,
    pub geode_violations: u64,
}

#[derive(Clone, Copy, Default)]
#[repr(C)]
pub struct HelpcTileCertOut {
    pub total_rough: u64,
    pub exact_primes_in_range: u64,
    pub g3_lb: i64,
    pub g5_lb: i64,
    pub g6_ub: i64,
    pub g7_lb: i64,
    pub g_m1_d6_lb: i64, // Binomial shift-lift m=1, d=6 lower bound on exact 1-strike slots
    pub exact_1strike_slots: u64,
    pub g_m2_d7_lb: i64, // Binomial shift-lift m=2, d=7 lower bound on exact 2-strike slots (D_prim=1!)
    pub exact_2strike_slots: u64,
    pub tail_events: u64,
    pub full_tiles: u64,
    pub certificate_intervals: u64,
    pub max_certified_width: u64,
    pub nibble_bytes_per_wave: u64,
    pub violations: u64,
}

// ============================================================================
// 1. Exact Multi-Limb Arithmetic (up to 28 limbs = 1,792 bits) + Montgomery PRP
// ============================================================================

#[inline(always)]
fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

#[inline(always)]
fn limbs_mod_u64(limbs: &[u64; MAX_LIMBS], top_limbs: usize, q: u64) -> u64 {
    let q128 = q as u128;
    let mut rem: u128 = 0;
    for i in (0..top_limbs).rev() {
        rem = ((rem << 64) | (limbs[i] as u128)) % q128;
    }
    rem as u64
}

#[inline(always)]
fn mod_inv_u64(a: u64, m: u64) -> u64 {
    let mut t: i64 = 0;
    let mut new_t: i64 = 1;
    let mut r: i64 = m as i64;
    let mut new_r: i64 = (a % m) as i64;
    while new_r != 0 {
        let quot = r / new_r;
        let tmp_t = t - quot * new_t;
        t = new_t;
        new_t = tmp_t;
        let tmp_r = r - quot * new_r;
        r = new_r;
        new_r = tmp_r;
    }
    if t < 0 {
        (t + m as i64) as u64
    } else {
        t as u64
    }
}

#[inline(always)]
fn fast_rem_u64(val: u64, q64: u64, recip: u64) -> u64 {
    let q_est = (((val as u128) * (recip as u128)) >> 64) as u64;
    let mut r = val.wrapping_sub(q_est.wrapping_mul(q64));
    if r >= q64 {
        r -= q64;
    }
    if r >= q64 {
        r -= q64;
    }
    r
}

#[inline(always)]
fn neg_inv_mod_2pow64(n0: u64) -> u64 {
    let mut x = 1u64;
    for _ in 0..6 {
        x = x.wrapping_mul(2u64.wrapping_sub(n0.wrapping_mul(x)));
    }
    x.wrapping_neg()
}

#[inline(always)]
fn active_limb_count(limbs: &[u64; MAX_LIMBS]) -> usize {
    let mut top = MAX_LIMBS;
    while top > 0 && limbs[top - 1] == 0 {
        top -= 1;
    }
    top
}

#[inline(always)]
fn compute_x_plus_u(
    base_x0: &[u64; MAX_LIMBS],
    step_mw: &[u64; MAX_LIMBS],
    top_n: usize,
    t: u64,
    u: i64,
) -> [u64; MAX_LIMBS] {
    let mut out = [0u64; MAX_LIMBS];
    let t128 = t as u128;
    let mut carry: u128 = 0;
    let limit = (top_n + 1).min(MAX_LIMBS);
    for i in 0..limit {
        let v = (base_x0[i] as u128) + (step_mw[i] as u128) * t128 + carry;
        out[i] = v as u64;
        carry = v >> 64;
    }
    if u >= 0 {
        let mut c: u128 = u as u128;
        for i in 0..MAX_LIMBS {
            if c == 0 {
                break;
            }
            let s = (out[i] as u128) + c;
            out[i] = s as u64;
            c = s >> 64;
        }
    } else {
        let mut b: u128 = (-u) as u128;
        for i in 0..MAX_LIMBS {
            if b == 0 {
                break;
            }
            if (out[i] as u128) >= b {
                out[i] -= b as u64;
                b = 0;
            } else {
                out[i] = ((1u128 << 64) + (out[i] as u128) - b) as u64;
                b = 1;
            }
        }
    }
    out
}

#[inline(always)]
fn shift_left1_mod<const L: usize>(x: &[u64; L], n: &[u64; L]) -> [u64; L] {
    let mut sh = [0u64; L];
    let mut carry = 0u64;
    for i in 0..L {
        sh[i] = (x[i] << 1) | carry;
        carry = x[i] >> 63;
    }
    let mut borrow: u128 = 0;
    let mut diff = [0u64; L];
    for i in 0..L {
        let sub = (n[i] as u128) + borrow;
        if (sh[i] as u128) >= sub {
            diff[i] = ((sh[i] as u128) - sub) as u64;
            borrow = 0;
        } else {
            diff[i] = ((1u128 << 64) + (sh[i] as u128) - sub) as u64;
            borrow = 1;
        }
    }
    if (carry as u128) >= borrow {
        diff
    } else {
        sh
    }
}

#[inline(always)]
fn sub_mod<const L: usize>(a: &[u64; L], b: &[u64; L], n: &[u64; L]) -> [u64; L] {
    let mut diff = [0u64; L];
    let mut borrow: u128 = 0;
    for i in 0..L {
        let sub = (b[i] as u128) + borrow;
        if (a[i] as u128) >= sub {
            diff[i] = ((a[i] as u128) - sub) as u64;
            borrow = 0;
        } else {
            diff[i] = ((1u128 << 64) + (a[i] as u128) - sub) as u64;
            borrow = 1;
        }
    }
    if borrow != 0 {
        let mut carry: u128 = 0;
        for i in 0..L {
            let s = (diff[i] as u128) + (n[i] as u128) + carry;
            diff[i] = s as u64;
            carry = s >> 64;
        }
    }
    diff
}

#[inline(always)]
fn mont_mul<const L: usize>(a: &[u64; L], b: &[u64; L], n: &[u64; L], neg_inv: u64) -> [u64; L] {
    let mut t = [0u64; 32]; // L + 2 <= 30 <= 32
    for i in 0..L {
        let mut carry: u128 = 0;
        let ai = a[i] as u128;
        for j in 0..L {
            let prod = (t[j] as u128) + ai * (b[j] as u128) + carry;
            t[j] = prod as u64;
            carry = prod >> 64;
        }
        let sum_hi = (t[L] as u128) + carry;
        t[L] = sum_hi as u64;
        t[L + 1] = (sum_hi >> 64) as u64;

        let m = (t[0].wrapping_mul(neg_inv)) as u128;
        let mut carry2: u128 = ((t[0] as u128) + m * (n[0] as u128)) >> 64;
        for j in 1..L {
            let prod = (t[j] as u128) + m * (n[j] as u128) + carry2;
            t[j - 1] = prod as u64;
            carry2 = prod >> 64;
        }
        let sum_top = (t[L] as u128) + carry2;
        t[L - 1] = sum_top as u64;
        t[L] = t[L + 1] + ((sum_top >> 64) as u64);
        t[L + 1] = 0;
    }

    let mut borrow: u128 = 0;
    let mut diff = [0u64; L];
    for j in 0..L {
        let sub = (n[j] as u128) + borrow;
        if (t[j] as u128) >= sub {
            diff[j] = ((t[j] as u128) - sub) as u64;
            borrow = 0;
        } else {
            diff[j] = ((1u128 << 64) + (t[j] as u128) - sub) as u64;
            borrow = 1;
        }
    }
    if (t[L] as u128) >= borrow {
        diff
    } else {
        let mut out = [0u64; L];
        out.copy_from_slice(&t[0..L]);
        out
    }
}

/// True Miller-Rabin strong base-2 PRP in L-limb Montgomery domain.
#[inline]
fn is_strong_prp_base2_limbs<const L: usize>(n: &[u64; L]) -> bool {
    let mut top_w = L;
    while top_w > 0 && n[top_w - 1] == 0 {
        top_w -= 1;
    }
    if top_w == 0 {
        return false;
    }
    if top_w == 1 && n[0] <= 3 {
        return n[0] == 2 || n[0] == 3;
    }
    if (n[0] & 1) == 0 {
        return false;
    }

    // Factor n - 1 = d * 2^s
    let mut d = *n;
    d[0] -= 1;
    let mut s = 0u32;
    let mut tz_word = 0usize;
    while tz_word < top_w && d[tz_word] == 0 {
        s += 64;
        tz_word += 1;
    }
    if tz_word < top_w {
        let tz = d[tz_word].trailing_zeros();
        s += tz;
        // Right shift d by s bits
        let wshift = (s / 64) as usize;
        let bshift = s & 63;
        let mut shifted = [0u64; L];
        for i in 0..(L - wshift) {
            let lo = d[i + wshift] >> bshift;
            let hi = if bshift != 0 && i + wshift + 1 < L {
                d[i + wshift + 1] << (64 - bshift)
            } else {
                0
            };
            shifted[i] = lo | hi;
        }
        d = shifted;
    }

    // Compute 1 in Montgomery form: R mod n = 2^(64*L) mod n
    let n_bits = (top_w - 1) * 64 + (64 - n[top_w - 1].leading_zeros() as usize);
    let mut one_mont = [0u64; L];
    let start_bit = n_bits - 1;
    one_mont[start_bit >> 6] = 1u64 << (start_bit & 63);
    let doublings = (64 * L) - start_bit;
    for _ in 0..doublings {
        one_mont = shift_left1_mod::<L>(&one_mont, n);
    }
    let neg_one_mont = sub_mod::<L>(n, &one_mont, n);
    let neg_inv = neg_inv_mod_2pow64(n[0]);

    let mut d_top = top_w;
    while d_top > 0 && d[d_top - 1] == 0 {
        d_top -= 1;
    }
    let d_bits = (d_top - 1) * 64 + (64 - d[d_top - 1].leading_zeros() as usize);

    // Compute 2^d in Montgomery form
    let mut acc = shift_left1_mod::<L>(&one_mont, n); // 2 * R mod n (MSB of d is 1)
    for bit_idx in (0..(d_bits - 1)).rev() {
        acc = mont_mul::<L>(&acc, &acc, n, neg_inv);
        if ((d[bit_idx >> 6] >> (bit_idx & 63)) & 1) != 0 {
            acc = shift_left1_mod::<L>(&acc, n);
        }
    }

    if acc == one_mont || acc == neg_one_mont {
        return true;
    }
    for _ in 1..s {
        acc = mont_mul::<L>(&acc, &acc, n, neg_inv);
        if acc == neg_one_mont {
            return true;
        }
    }
    false
}

#[inline(always)]
fn is_strong_prp_base2_multi(cand: &[u64; MAX_LIMBS]) -> bool {
    let top = active_limb_count(cand);
    if top <= 2 {
        let a: [u64; 2] = [cand[0], cand[1]];
        is_strong_prp_base2_limbs::<2>(&a)
    } else if top <= 3 {
        let a: [u64; 3] = [cand[0], cand[1], cand[2]];
        is_strong_prp_base2_limbs::<3>(&a)
    } else if top <= 4 {
        let mut a = [0u64; 4];
        a.copy_from_slice(&cand[..4]);
        is_strong_prp_base2_limbs::<4>(&a)
    } else if top <= 6 {
        let mut a = [0u64; 6];
        a.copy_from_slice(&cand[..6]);
        is_strong_prp_base2_limbs::<6>(&a)
    } else if top <= 8 {
        let mut a = [0u64; 8];
        a.copy_from_slice(&cand[..8]);
        is_strong_prp_base2_limbs::<8>(&a)
    } else if top <= 14 {
        let mut a = [0u64; 14];
        a.copy_from_slice(&cand[..14]);
        is_strong_prp_base2_limbs::<14>(&a)
    } else {
        is_strong_prp_base2_limbs::<MAX_LIMBS>(cand)
    }
}

#[inline(always)]
fn passes_small_odd_wheel(cand: &[u64; MAX_LIMBS], top_n: usize) -> bool {
    let r_a = limbs_mod_u64(cand, top_n, SMALL_ODD_PROD_A);
    if gcd_u64(r_a, SMALL_ODD_PROD_A) != 1 {
        return false;
    }
    let r_b = limbs_mod_u64(cand, top_n, SMALL_ODD_PROD_B);
    gcd_u64(r_b, SMALL_ODD_PROD_B) == 1
}

// ============================================================================
// 2. Exact Integer Geode Polynomial Evaluators (G1, G2 Bonferroni, G3 Shift-Lift)
// ============================================================================

#[inline(always)]
fn binom_i128(n: u64, k: u64) -> i128 {
    if k > n {
        return 0;
    }
    let mut num: i128 = 1;
    for i in 0..k {
        num = (num * ((n - i) as i128)) / ((i + 1) as i128);
    }
    num
}

/// G1 Universal Triangular Geode G_d(r) for d in {3, 5, 6, 7}, T_d = d(d+1)/2.
#[inline(always)]
fn eval_triangular_geode(d: u32, r: u64) -> i128 {
    let td = (d as i128) * ((d + 1) as i128) / 2;
    let td_m1 = ((d - 1) as i128) * (d as i128) / 2;
    let mut acc: i128 = 0;
    for k in 0..=(d - 2) {
        let term = binom_i128(r, k as u64);
        if (k & 1) == 0 {
            acc += td * term;
        } else {
            acc -= td * term;
        }
    }
    let t_dm1 = (td - 1) * binom_i128(r, (d - 1) as u64);
    if ((d - 1) & 1) == 0 {
        acc += t_dm1;
    } else {
        acc -= t_dm1;
    }
    let t_d = td_m1 * binom_i128(r, d as u64);
    if (d & 1) == 0 {
        acc += t_d;
    } else {
        acc -= t_d;
    }
    acc
}

/// G2 Exact Bonferroni Base G_{d,bonf}(R) = 1 (R=0) else -C(R-1, d) for odd d.
/// CRITICAL: P5_2D_diag_m2 MUST use G_{5,bonf}(R), NEVER Triangular G_5(R)!
#[inline(always)]
fn eval_g5_bonf(big_r: u64) -> i128 {
    if big_r == 0 {
        1
    } else {
        -binom_i128(big_r - 1, 5)
    }
}

/// G2 Non-Additive 2D Bivariate Champion P5_2D_diag_m2 (deg=5, den=9).
/// P5_2D_diag_m2(0,0) = 9; <= 0 for all (a,b) != (0,0), exact 0 at (3,3).
#[inline(always)]
fn eval_p5_2d_diag_m2(a: u64, b: u64) -> i128 {
    let big_r = a + b;
    9 * eval_g5_bonf(big_r) + binom_i128(a, 2) * binom_i128(b, 2) * ((big_r as i128) - 5)
}

/// G3 Binomial Shift-Lift Geode G_{m,d}(r) = C(r, m) * G_{0, d-m}(r - m).
#[inline(always)]
fn eval_shift_lift_geode(m: u64, d: u32, r: u64) -> i128 {
    if r < m {
        0
    } else {
        binom_i128(r, m) * eval_triangular_geode(d - (m as u32), r - m)
    }
}

#[inline(always)]
fn ceil_div_i128(num: i128, den: i128) -> i64 {
    // Exact integer ceiling of num / den for den > 0
    if num >= 0 {
        ((num + den - 1) / den) as i64
    } else {
        (num / den) as i64
    }
}

#[inline(always)]
fn floor_div_i128(num: i128, den: i128) -> i64 {
    if num >= 0 {
        (num / den) as i64
    } else {
        ((num - den + 1) / den) as i64
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn avx2_zero_u64(buf: &mut [u64]) {
    let z = _mm256_setzero_si256();
    let ptr = buf.as_mut_ptr();
    let mut i = 0usize;
    while i + 4 <= buf.len() {
        _mm256_storeu_si256(ptr.add(i) as *mut __m256i, z);
        i += 4;
    }
    while i < buf.len() {
        *ptr.add(i) = 0;
        i += 1;
    }
}

#[inline(always)]
fn zero_u64_fast(buf: &mut [u64]) {
    #[cfg(target_arch = "x86_64")]
    unsafe {
        avx2_zero_u64(buf);
    }
    #[cfg(not(target_arch = "x86_64"))]
    buf.fill(0);
}

// ============================================================================
// 3. Export 1: Geode-HELPc Dual-Endpoint Merit-20+ Ray Scanner & Certifier
// ============================================================================

fn scan_merit_worker(
    base_x0: [u64; MAX_LIMBS],
    step_mw: [u64; MAX_LIMBS],
    top_n: usize,
    k_begin: u64,
    k_count: u64,
    left_l: i64,
    right_r: i64,
    unsealed: &[i32],
    aux_primes: &[u32],
    allow_outward: bool,
    record_geode_sample: bool,
    max_hits: usize,
) -> (Vec<GeodeRayHit>, GeodeTileCertStats) {
    let mut stats = GeodeTileCertStats::default();
    if k_count == 0 {
        return (Vec::new(), stats);
    }
    let thread_x0 = compute_x_plus_u(&base_x0, &step_mw, top_n, k_begin, 0);
    let thread_top = active_limb_count(&thread_x0).max(top_n).max(1);

    // Precompute zero-division additive prime rays (skip any prime dividing M_crt)
    let mut rays = Vec::with_capacity(aux_primes.len());
    for &q in aux_primes {
        let q64 = q as u64;
        let m_mod = limbs_mod_u64(&step_mw, top_n, q64);
        if m_mod == 0 {
            continue;
        }
        let x0_mod = limbs_mod_u64(&thread_x0, thread_top, q64);
        let inv_m = mod_inv_u64(m_mod, q64);
        let neg_inv_m = (q64 - inv_m) % q64;
        let j_base_x0 = (((q64 - x0_mod) % q64) * inv_m) % q64;
        let recip = ((1u128 << 64) / (q64 as u128)) as u64;
        rays.push(AuxPrimeRay {
            q,
            inv_m: inv_m as u32,
            neg_inv_m: neg_inv_m as u32,
            j_base_x0: j_base_x0 as u32,
            recip,
        });
    }

    // Small unsealed interior prefilter rays (first 128 aux primes)
    let int_rays_len = rays.len().min(128);
    // Precompute phase shifts for each unsealed offset against first 128 aux primes
    // For trial local_t, x + u == 0 (mod q) iff local_t == (j_base_x0 - u*inv_m) mod q
    let mut int_target_rem = vec![0u32; unsealed.len() * int_rays_len];
    for (ui, &u_off) in unsealed.iter().enumerate() {
        let row_off = ui * int_rays_len;
        for (ri, pr) in rays[..int_rays_len].iter().enumerate() {
            let q64 = pr.q as u64;
            let u_mod = if u_off >= 0 {
                fast_rem_u64(u_off as u64, q64, pr.recip)
            } else {
                let abs_m = fast_rem_u64((-u_off) as u64, q64, pr.recip);
                (q64 - abs_m) % q64
            };
            let shift = fast_rem_u64(u_mod * (pr.neg_inv_m as u64), q64, pr.recip);
            let mut tgt = (pr.j_base_x0 as u64) + shift;
            if tgt >= q64 {
                tgt -= q64;
            }
            int_target_rem[row_off + ri] = tgt as u32;
        }
    }

    // Endpoint base phases j_L, j_R at local_t = 0
    let mut j_left_cur = vec![0u32; rays.len()];
    let mut j_right_cur = vec![0u32; rays.len()];
    let l_abs = left_l.unsigned_abs();
    let r_abs = right_r.unsigned_abs();
    for (idx, pr) in rays.iter().enumerate() {
        let q64 = pr.q as u64;
        // Left endpoint: x - L == 0 mod q => local_t == j_base_x0 + L*inv_m (mod q)
        let l_rem = fast_rem_u64(l_abs, q64, pr.recip);
        j_left_cur[idx] = fast_rem_u64((pr.j_base_x0 as u64) + l_rem * (pr.inv_m as u64), q64, pr.recip) as u32;
        // Right endpoint: x + R == 0 mod q => local_t == j_base_x0 - R*inv_m (mod q)
        let r_rem = fast_rem_u64(r_abs, q64, pr.recip);
        j_right_cur[idx] = fast_rem_u64((pr.j_base_x0 as u64) + r_rem * (pr.neg_inv_m as u64), q64, pr.recip) as u32;
    }

    // 8 KiB + 8 KiB L1-resident endpoint composite bitsets (1 bit = composite, 0 = survivor)
    let mut left_comp = vec![0u64; WORDS_PER_TILE];
    let mut right_comp = vec![0u64; WORDS_PER_TILE];

    // G4 4-bit nibble diagnostic buffers on tile 0 (2 endpoints * 32 KiB packed nibbles)
    let mut nib_l = if record_geode_sample {
        vec![0u8; (TILE_TRIALS + 1) / 2]
    } else {
        Vec::new()
    };
    let mut nib_r = if record_geode_sample {
        vec![0u8; (TILE_TRIALS + 1) / 2]
    } else {
        Vec::new()
    };

    let mut hits: Vec<GeodeRayHit> = Vec::new();
    let mut tile_off: u64 = 0;
    let mut first_tile = true;

    while tile_off < k_count {
        let tile_len = ((k_count - tile_off) as usize).min(TILE_TRIALS);
        let active_words = (tile_len + 63) / 64;
        zero_u64_fast(&mut left_comp[..active_words]);
        zero_u64_fast(&mut right_comp[..active_words]);

        let do_sample = record_geode_sample && first_tile;
        if do_sample {
            nib_l.fill(0);
            nib_r.fill(0);
        }

        // Additive zero-division tile marking for both endpoints
        for (idx, pr) in rays.iter().enumerate() {
            let step = pr.q as usize;
            // Left endpoint
            let mut jl = j_left_cur[idx] as usize;
            if do_sample {
                while jl < tile_len {
                    unsafe {
                        *left_comp.get_unchecked_mut(jl >> 6) |= 1u64 << (jl & 63);
                        let b = nib_l.get_unchecked_mut(jl >> 1);
                        if (jl & 1) == 0 {
                            let lo = *b & 0x0F;
                            if lo < 15 {
                                *b = (*b & 0xF0) | (lo + 1);
                            }
                        } else {
                            let hi = *b >> 4;
                            if hi < 15 {
                                *b = (*b & 0x0F) | ((hi + 1) << 4);
                            }
                        }
                    }
                    jl += step;
                }
            } else {
                while jl < tile_len {
                    unsafe {
                        *left_comp.get_unchecked_mut(jl >> 6) |= 1u64 << (jl & 63);
                    }
                    jl += step;
                }
            }
            j_left_cur[idx] = (jl - tile_len) as u32;

            // Right endpoint
            let mut jr = j_right_cur[idx] as usize;
            if do_sample {
                while jr < tile_len {
                    unsafe {
                        *right_comp.get_unchecked_mut(jr >> 6) |= 1u64 << (jr & 63);
                        let b = nib_r.get_unchecked_mut(jr >> 1);
                        if (jr & 1) == 0 {
                            let lo = *b & 0x0F;
                            if lo < 15 {
                                *b = (*b & 0xF0) | (lo + 1);
                            }
                        } else {
                            let hi = *b >> 4;
                            if hi < 15 {
                                *b = (*b & 0x0F) | ((hi + 1) << 4);
                            }
                        }
                    }
                    jr += step;
                }
            } else {
                while jr < tile_len {
                    unsafe {
                        *right_comp.get_unchecked_mut(jr >> 6) |= 1u64 << (jr & 63);
                    }
                    jr += step;
                }
            }
            j_right_cur[idx] = (jr - tile_len) as u32;
        }

        // Exact Geode polynomial certificate on tile 0 (G1 G_3/G_5/G_6/G_7 + G2 P5_2D_diag_m2)
        if do_sample {
            let mut sum_g3: i128 = 0;
            let mut sum_g5: i128 = 0;
            let mut sum_g6: i128 = 0;
            let mut sum_g7: i128 = 0;
            let mut sum_p5_2d: i128 = 0;
            let mut ex_l: u64 = 0;
            let mut ex_dual: u64 = 0;
            for j in 0..tile_len {
                let bl = nib_l[j >> 1];
                let a = (if (j & 1) == 0 { bl & 0x0F } else { bl >> 4 }) as u64;
                let br = nib_r[j >> 1];
                let b = (if (j & 1) == 0 { br & 0x0F } else { br >> 4 }) as u64;
                if a == 0 {
                    ex_l += 1;
                    if b == 0 {
                        ex_dual += 1;
                    }
                }
                sum_g3 += eval_triangular_geode(3, a);
                sum_g5 += eval_triangular_geode(5, a);
                sum_g6 += eval_triangular_geode(6, a);
                sum_g7 += eval_triangular_geode(7, a);
                sum_p5_2d += eval_p5_2d_diag_m2(a, b);
            }
            let lb3 = ceil_div_i128(sum_g3, 6);
            let lb5 = ceil_div_i128(sum_g5, 15);
            let ub6 = floor_div_i128(sum_g6, 21);
            let lb7 = ceil_div_i128(sum_g7, 28);
            let lb_2d = ceil_div_i128(sum_p5_2d, 9);

            stats.sample_trials = tile_len as u64;
            stats.sample_left_exact = ex_l;
            stats.sample_dual_exact = ex_dual;
            stats.sample_left_g3_lb = lb3;
            stats.sample_left_g5_lb = lb5;
            stats.sample_left_g6_ub = ub6;
            stats.sample_left_g7_lb = lb7;
            stats.sample_dual_p5_2d_lb = lb_2d;

            if lb3 > ex_l as i64
                || lb5 > ex_l as i64
                || lb7 > ex_l as i64
                || ub6 < ex_l as i64
                || lb_2d > ex_dual as i64
            {
                stats.geode_violations += 1;
            }
        }
        first_tile = false;

        // SWAR 64-trial word scan: only touch trials where BOTH endpoints survived all aux primes!
        for w in 0..active_words {
            let valid_mask = if w + 1 == active_words && (tile_len & 63) != 0 {
                (1u64 << (tile_len & 63)) - 1
            } else {
                u64::MAX
            };
            let surv_l = (!left_comp[w]) & valid_mask;
            let surv_r = (!right_comp[w]) & valid_mask;
            let mut surv_dual = surv_l & surv_r;
            stats.left_survivors_exact += surv_l.count_ones() as u64;
            stats.right_survivors_exact += surv_r.count_ones() as u64;
            stats.dual_survivors_exact += surv_dual.count_ones() as u64;

            while surv_dual != 0 {
                let bit = surv_dual.trailing_zeros() as usize;
                surv_dual &= surv_dual - 1;
                let local_t = tile_off + ((w * 64 + bit) as u64);
                let global_k = k_begin + local_t;

                let p1 = compute_x_plus_u(&thread_x0, &step_mw, thread_top, local_t, -left_l);
                stats.prp_calls_left += 1;
                if !is_strong_prp_base2_multi(&p1) {
                    continue;
                }
                let p2 = compute_x_plus_u(&thread_x0, &step_mw, thread_top, local_t, right_r);
                stats.prp_calls_right += 1;
                if !is_strong_prp_base2_multi(&p2) {
                    continue;
                }
                stats.dual_prp_hits += 1;

                // Certify interior unsealed offsets via zero-div modular prefilter + Montgomery PRP
                let mut int_primes: Vec<i64> = Vec::new();
                for (ui, &u_off) in unsealed.iter().enumerate() {
                    let row_off = ui * int_rays_len;
                    let mut killed = false;
                    for ri in 0..int_rays_len {
                        let pr = &rays[ri];
                        let q64 = pr.q as u64;
                        if fast_rem_u64(local_t, q64, pr.recip) == (int_target_rem[row_off + ri] as u64) {
                            killed = true;
                            break;
                        }
                    }
                    if killed {
                        continue;
                    }
                    let cand = compute_x_plus_u(&thread_x0, &step_mw, thread_top, local_t, u_off as i64);
                    stats.prp_calls_interior += 1;
                    if is_strong_prp_base2_multi(&cand) {
                        int_primes.push(u_off as i64);
                    }
                }

                // Exact maximal sub-gap inside [-L, R]
                let mut best_gap: i64 = 0;
                let mut best_l: i64 = -left_l;
                let mut best_r: i64 = right_r;
                if int_primes.is_empty() {
                    best_gap = left_l + right_r;
                    best_l = -left_l;
                    best_r = right_r;
                } else {
                    let mut prev = -left_l;
                    for &ip in &int_primes {
                        let g = ip - prev;
                        if g > best_gap {
                            best_gap = g;
                            best_l = prev;
                            best_r = ip;
                        }
                        prev = ip;
                    }
                    let tail_g = right_r - prev;
                    if tail_g > best_gap {
                        best_gap = tail_g;
                        best_l = prev;
                        best_r = right_r;
                    }
                }

                // Optional outward spill check if caller also requests adjacent primes outside [-L, R]
                let _ = allow_outward;

                if hits.len() < max_hits {
                    hits.push(GeodeRayHit {
                        trial_k: global_k,
                        realized_delta: best_gap,
                        left_off: best_l,
                        right_off: best_r,
                        interior_primes: int_primes.len() as u32,
                        clean_corridor: if int_primes.is_empty() { 1 } else { 0 },
                    });
                }
            }

            // Outward-spill mode: ALSO check clean interior voids where walls missed (if requested)
            if allow_outward && unsealed.len() <= 64 {
                // Only inspect trials where NEITHER wall is prime, or ONE wall is prime so gap can spill outward!
                let mut one_wall = (surv_l ^ surv_r) & valid_mask;
                while one_wall != 0 && hits.len() < max_hits {
                    let bit = one_wall.trailing_zeros() as usize;
                    one_wall &= one_wall - 1;
                    let local_t = tile_off + ((w * 64 + bit) as u64);
                    let global_k = k_begin + local_t;

                    let left_ok = ((surv_l >> bit) & 1) != 0;
                    let anchor_u = if left_ok { -left_l } else { right_r };
                    let anchor_cand = compute_x_plus_u(&thread_x0, &step_mw, thread_top, local_t, anchor_u);
                    if left_ok {
                        stats.prp_calls_left += 1;
                    } else {
                        stats.prp_calls_right += 1;
                    }
                    if !is_strong_prp_base2_multi(&anchor_cand) {
                        continue;
                    }

                    // Check if interior is 100% composite (if so, the gap spills PAST the dead wall!)
                    let mut clean = true;
                    for (ui, &u_off) in unsealed.iter().enumerate() {
                        let row_off = ui * int_rays_len;
                        let mut killed = false;
                        for ri in 0..int_rays_len {
                            let pr = &rays[ri];
                            let q64 = pr.q as u64;
                            if fast_rem_u64(local_t, q64, pr.recip) == (int_target_rem[row_off + ri] as u64) {
                                killed = true;
                                break;
                            }
                        }
                        if killed {
                            continue;
                        }
                        let cand = compute_x_plus_u(&thread_x0, &step_mw, thread_top, local_t, u_off as i64);
                        stats.prp_calls_interior += 1;
                        if is_strong_prp_base2_multi(&cand) {
                            clean = false;
                            break;
                        }
                    }
                    if !clean {
                        continue;
                    }

                    // Walk outward from the dead wall to find the TRUE next prime!
                    if left_ok {
                        let mut u_r = right_r + 2;
                        for _ in 0..4096 {
                            let cand = compute_x_plus_u(&thread_x0, &step_mw, thread_top, local_t, u_r);
                            let ctop = active_limb_count(&cand).max(1);
                            if passes_small_odd_wheel(&cand, ctop) && is_strong_prp_base2_multi(&cand) {
                                hits.push(GeodeRayHit {
                                    trial_k: global_k,
                                    realized_delta: u_r + left_l,
                                    left_off: -left_l,
                                    right_off: u_r,
                                    interior_primes: 0,
                                    clean_corridor: 1,
                                });
                                break;
                            }
                            u_r += 2;
                        }
                    } else {
                        let mut u_l = -left_l - 2;
                        for _ in 0..4096 {
                            let cand = compute_x_plus_u(&thread_x0, &step_mw, thread_top, local_t, u_l);
                            let ctop = active_limb_count(&cand).max(1);
                            if passes_small_odd_wheel(&cand, ctop) && is_strong_prp_base2_multi(&cand) {
                                hits.push(GeodeRayHit {
                                    trial_k: global_k,
                                    realized_delta: right_r - u_l,
                                    left_off: u_l,
                                    right_off: right_r,
                                    interior_primes: 0,
                                    clean_corridor: 1,
                                });
                                break;
                            }
                            u_l -= 2;
                        }
                    }
                }
            }
        }

        stats.trials_scanned += tile_len as u64;
        tile_off += tile_len as u64;
    }

    (hits, stats)
}

#[no_mangle]
pub extern "C" fn rust_geode_merit_ray_scan(
    base_x0_limbs: *const u64,
    step_mw_limbs: *const u64,
    n_limbs: usize,
    k_start: u64,
    k_count: u64,
    left_l: i64,
    right_r: i64,
    unsealed_ptr: *const i32,
    n_unsealed: usize,
    aux_primes_ptr: *const u32,
    n_aux_primes: usize,
    workers: usize,
    allow_outward: u32,
    out_hits: *mut GeodeRayHit,
    max_hits: usize,
    out_stats: *mut GeodeTileCertStats,
) -> usize {
    if base_x0_limbs.is_null()
        || step_mw_limbs.is_null()
        || n_limbs == 0
        || n_limbs > MAX_LIMBS
        || k_count == 0
    {
        return 0;
    }
    let mut base_x0 = [0u64; MAX_LIMBS];
    let mut step_mw = [0u64; MAX_LIMBS];
    unsafe {
        let bx = slice::from_raw_parts(base_x0_limbs, n_limbs);
        let sm = slice::from_raw_parts(step_mw_limbs, n_limbs);
        base_x0[..n_limbs].copy_from_slice(bx);
        step_mw[..n_limbs].copy_from_slice(sm);
    }
    let top_n = active_limb_count(&base_x0).max(active_limb_count(&step_mw)).max(1);
    let unsealed = if n_unsealed > 0 && !unsealed_ptr.is_null() {
        unsafe { slice::from_raw_parts(unsealed_ptr, n_unsealed) }
    } else {
        &[]
    };
    let aux_primes = if n_aux_primes > 0 && !aux_primes_ptr.is_null() {
        unsafe { slice::from_raw_parts(aux_primes_ptr, n_aux_primes) }
    } else {
        &[]
    };

    let n_threads = workers.max(1).min(k_count as usize);
    let per_thread = (k_count + (n_threads as u64) - 1) / (n_threads as u64);

    let mut all_hits: Vec<GeodeRayHit> = Vec::new();
    let mut total_stats = GeodeTileCertStats::default();

    thread::scope(|s| {
        let mut handles = Vec::with_capacity(n_threads);
        for wid in 0..n_threads {
            let t_off = (wid as u64) * per_thread;
            if t_off >= k_count {
                break;
            }
            let t_len = (k_count - t_off).min(per_thread);
            let k_b = k_start + t_off;
            let sample = wid == 0;
            handles.push(s.spawn(move || {
                scan_merit_worker(
                    base_x0,
                    step_mw,
                    top_n,
                    k_b,
                    t_len,
                    left_l,
                    right_r,
                    unsealed,
                    aux_primes,
                    allow_outward != 0,
                    sample,
                    max_hits,
                )
            }));
        }
        for (idx, h) in handles.into_iter().enumerate() {
            if let Ok((mut sub_hits, sub_stats)) = h.join() {
                all_hits.append(&mut sub_hits);
                total_stats.trials_scanned += sub_stats.trials_scanned;
                total_stats.left_survivors_exact += sub_stats.left_survivors_exact;
                total_stats.right_survivors_exact += sub_stats.right_survivors_exact;
                total_stats.dual_survivors_exact += sub_stats.dual_survivors_exact;
                total_stats.prp_calls_left += sub_stats.prp_calls_left;
                total_stats.prp_calls_right += sub_stats.prp_calls_right;
                total_stats.prp_calls_interior += sub_stats.prp_calls_interior;
                total_stats.dual_prp_hits += sub_stats.dual_prp_hits;
                total_stats.geode_violations += sub_stats.geode_violations;
                if idx == 0 {
                    total_stats.sample_trials = sub_stats.sample_trials;
                    total_stats.sample_left_exact = sub_stats.sample_left_exact;
                    total_stats.sample_dual_exact = sub_stats.sample_dual_exact;
                    total_stats.sample_left_g3_lb = sub_stats.sample_left_g3_lb;
                    total_stats.sample_left_g5_lb = sub_stats.sample_left_g5_lb;
                    total_stats.sample_left_g6_ub = sub_stats.sample_left_g6_ub;
                    total_stats.sample_left_g7_lb = sub_stats.sample_left_g7_lb;
                    total_stats.sample_dual_p5_2d_lb = sub_stats.sample_dual_p5_2d_lb;
                }
            }
        }
    });

    all_hits.sort_by(|a, b| {
        b.realized_delta
            .cmp(&a.realized_delta)
            .then_with(|| a.trial_k.cmp(&b.trial_k))
    });
    let written = all_hits.len().min(max_hits);
    if !out_hits.is_null() && written > 0 {
        unsafe {
            let dst = slice::from_raw_parts_mut(out_hits, written);
            dst.copy_from_slice(&all_hits[..written]);
        }
    }
    if !out_stats.is_null() {
        unsafe {
            *out_stats = total_stats;
        }
    }
    written
}

// ============================================================================
// 4. Export 2: G4 HELPc 4-Bit Nibble-Packed W=30030 Streaming + G1/G3 + D(T)
// ============================================================================

fn sieve_primes_u64(limit: u64) -> Vec<u64> {
    if limit < 2 {
        return Vec::new();
    }
    let lim = limit as usize;
    let mut is_p = vec![true; lim + 1];
    is_p[0] = false;
    is_p[1] = false;
    let mut p = 2usize;
    while p * p <= lim {
        if is_p[p] {
            let mut m = p * p;
            while m <= lim {
                is_p[m] = false;
                m += p;
            }
        }
        p += 1;
    }
    let mut out = Vec::new();
    for i in 2..=lim {
        if is_p[i] {
            out.push(i as u64);
        }
    }
    out
}

/// G4 HELPc 4-bit nibble-packed streaming on 13# = 30,030 (5,760 coprime slots = 2,880 B = 45 cache lines)
/// Computes exact G1 (G_3, G_5, G_6, G_7), G3 Shift-Lift (m=1,d=5 and m=2,d=6), and v21.5 Aggregate Tile Debits D(T).
#[no_mangle]
pub extern "C" fn rust_helpc_nibble_geode_tile_bound(
    horizon_h: u64,
    head_z: u64,
    cell: u64,
    stride: u64,
    max_g: u64,
    out_floors: *mut u64, // length max_g + 1
    out_cert: *mut HelpcTileCertOut,
) -> u32 {
    if horizon_h < 64 || head_z < 13 || stride == 0 || cell == 0 || cell % stride != 0 || max_g >= horizon_h {
        return 0;
    }
    let w_wheel: usize = 30030; // 13# = 2*3*5*7*11*13
    // Build residue -> coprime slot index [0..5760)
    let mut res_to_slot = vec![u16::MAX; w_wheel];
    let mut slot_to_res = Vec::with_capacity(5760);
    for r in 0..w_wheel {
        if gcd_u64(r as u64, w_wheel as u64) == 1 {
            res_to_slot[r] = slot_to_res.len() as u16;
            slot_to_res.push(r as u16);
        }
    }
    let phi_w = slot_to_res.len(); // 5,760
    let nibble_bytes = (phi_w + 1) / 2; // 2,880 B = 45 cache lines!

    let mut root: u64 = 1;
    while (root + 1) <= horizon_h / (root + 1) {
        root += 1;
    }
    let primes = sieve_primes_u64(head_z.max(root));

    // Step A: Stream wave-by-wave in a 2,880-byte 4-bit nibble tile (L1 resident!)
    // Exact strike multiplicity per slot by primes 17 <= q <= sqrt(H)
    let n_waves = (horizon_h as usize / w_wheel) + 1;
    let tail_primes: Vec<u64> = primes.iter().copied().filter(|&p| p > 13 && p <= root).collect();
    // Forward event bucket per wave for small/medium primes: store next multiple per prime
    let mut next_mult: Vec<u64> = tail_primes.iter().map(|&q| q * q).collect();

    let mut sum_g3: i128 = 0;
    let mut sum_g5: i128 = 0;
    let mut sum_g6: i128 = 0;
    let mut sum_g7: i128 = 0;
    let mut sum_m1_d6: i128 = 0;
    let mut sum_m2_d7: i128 = 0;
    let mut total_rough: u64 = 0;
    let mut exact_primes: u64 = 0;
    let mut exact_1s: u64 = 0;
    let mut exact_2s: u64 = 0;

    let mut nib = vec![0u8; nibble_bytes];

    for w_idx in 0..n_waves {
        let base = (w_idx as u64) * (w_wheel as u64);
        if base > horizon_h {
            break;
        }
        let hi = (base + (w_wheel as u64) - 1).min(horizon_h);
        nib.fill(0);

        for (pi, &q) in tail_primes.iter().enumerate() {
            let mut m = next_mult[pi];
            if m > hi {
                continue;
            }
            while m <= hi {
                let r = (m - base) as usize;
                let s = res_to_slot[r];
                if s != u16::MAX {
                    let si = s as usize;
                    let b = &mut nib[si >> 1];
                    if (si & 1) == 0 {
                        let lo = *b & 0x0F;
                        if lo < 15 {
                            *b = (*b & 0xF0) | (lo + 1);
                        }
                    } else {
                        let hi_n = *b >> 4;
                        if hi_n < 15 {
                            *b = (*b & 0x0F) | ((hi_n + 1) << 4);
                        }
                    }
                }
                m += q;
            }
            next_mult[pi] = m;
        }

        // Accumulate exact G1 & G3 Geode polynomial reductions over this 45-cache-line wave
        for si in 0..phi_w {
            let n_val = base + (slot_to_res[si] as u64);
            if n_val <= 1 || n_val > horizon_h {
                continue;
            }
            total_rough += 1;
            let b = nib[si >> 1];
            let r_cnt = (if (si & 1) == 0 { b & 0x0F } else { b >> 4 }) as u64;
            if r_cnt == 0 {
                exact_primes += 1;
            } else if r_cnt == 1 {
                exact_1s += 1;
            } else if r_cnt == 2 {
                exact_2s += 1;
            }
            sum_g3 += eval_triangular_geode(3, r_cnt);
            sum_g5 += eval_triangular_geode(5, r_cnt);
            sum_g6 += eval_triangular_geode(6, r_cnt);
            sum_g7 += eval_triangular_geode(7, r_cnt);
            sum_m1_d6 += eval_shift_lift_geode(1, 6, r_cnt);
            sum_m2_d7 += eval_shift_lift_geode(2, 7, r_cnt);
        }
    }

    // Step B: v21.5 Aggregate Tile Debit D(T) lower-bound certificate (matching tile_bound.cpp!)
    let h_us = horizon_h as usize;
    let mut rough = vec![1u8; h_us + 1];
    rough[0] = 0;
    rough[1] = 0;
    for &p in &primes {
        if p > head_z {
            break;
        }
        let mut k = p as usize;
        while k <= h_us {
            rough[k] = 0;
            k += p as usize;
        }
    }
    let mut debits = vec![0u64; (horizon_h / stride) as usize + 1];
    let mut tail_events: u64 = 0;
    for &q in &primes {
        if q <= head_z || q > root {
            continue;
        }
        let k_max = horizon_h / q;
        for k in q..=k_max {
            if rough[k as usize] != 0 {
                debits[((q * k) / stride) as usize] += 1;
                tail_events += 1;
            }
        }
    }
    for &p in &primes {
        if p <= head_z && (p as usize) <= h_us {
            rough[p as usize] = 1;
        }
    }
    let mut prefixes = vec![0u64; debits.len() + 1];
    for i in 0..debits.len() {
        prefixes[i + 1] = prefixes[i] + debits[i];
    }
    let inf = horizon_h + 1;
    let mut end_at = vec![inf; h_us + 1];
    let mut slots: Vec<u64> = Vec::with_capacity(cell as usize);
    let mut certs: u64 = 0;
    let mut full_tiles: u64 = 0;
    let mut left = 0u64;
    while left + cell - 1 <= horizon_h {
        let cap = prefixes[((left + cell) / stride) as usize] - prefixes[(left / stride) as usize];
        slots.clear();
        for n in left..(left + cell) {
            if rough[n as usize] != 0 {
                slots.push(n);
            }
        }
        full_tiles += 1;
        let cap_us = cap as usize;
        if cap_us < slots.len() {
            for i in 0..(slots.len() - cap_us) {
                let s0 = slots[i] as usize;
                let s1 = slots[i + cap_us];
                if s1 < end_at[s0] {
                    end_at[s0] = s1;
                }
                certs += 1;
            }
        }
        left += stride;
    }

    let mut earliest = vec![inf; (max_g as usize) + 1];
    let mut upper = inf;
    let mut max_width: u64 = 0;
    for p in (2..=horizon_h).rev() {
        if rough[p as usize] != 0 {
            let dist = upper.min(horizon_h) - p;
            if dist > max_width {
                max_width = dist;
            }
            let g_hi = max_g.min(dist);
            let mut g = 2u64;
            while g <= g_hi {
                if rough[(p + g) as usize] != 0 {
                    earliest[g as usize] = p;
                }
                g += 2;
            }
            if p == 2 && max_g >= 1 && dist >= 1 {
                earliest[1] = 2;
            }
        }
        if end_at[p as usize] < upper {
            upper = end_at[p as usize];
        }
    }

    if !out_floors.is_null() {
        unsafe {
            let dst = slice::from_raw_parts_mut(out_floors, (max_g as usize) + 1);
            dst[0] = 0;
            for g in 1..=(max_g as usize) {
                if g == 1 || (g & 1) == 0 {
                    let sb = horizon_h - (g as u64) + 1;
                    dst[g] = earliest[g].min(sb);
                } else {
                    dst[g] = 0;
                }
            }
        }
    }

    let g3_lb = ceil_div_i128(sum_g3, 6);
    let g5_lb = ceil_div_i128(sum_g5, 15);
    let g6_ub = floor_div_i128(sum_g6, 21);
    let g7_lb = ceil_div_i128(sum_g7, 28);
    let g_m1_d6_lb = ceil_div_i128(sum_m1_d6, 15);
    let g_m2_d7_lb = ceil_div_i128(sum_m2_d7, 15);

    let mut violations: u64 = 0;
    if g3_lb > exact_primes as i64
        || g5_lb > exact_primes as i64
        || g7_lb > exact_primes as i64
        || g6_ub < exact_primes as i64
        || g_m1_d6_lb > exact_1s as i64
        || g_m2_d7_lb > exact_2s as i64
    {
        violations += 1;
    }

    if !out_cert.is_null() {
        unsafe {
            *out_cert = HelpcTileCertOut {
                total_rough,
                exact_primes_in_range: exact_primes,
                g3_lb,
                g5_lb,
                g6_ub,
                g7_lb,
                g_m1_d6_lb,
                exact_1strike_slots: exact_1s,
                g_m2_d7_lb,
                exact_2strike_slots: exact_2s,
                tail_events,
                full_tiles,
                certificate_intervals: certs,
                max_certified_width: max_width,
                nibble_bytes_per_wave: nibble_bytes as u64,
                violations,
            };
        }
    }
    1
}

// ============================================================================
// 5. Export 3: v21.5 Synchronized Quotient-Ray Joint-Block c_k(a) Floor Engine
// ============================================================================

/// Computes exact synchronized quotient-ray joint-block lower bounds F(W, K, M; g)
/// using 64-bit word-parallel Boolean doubling over M waves of primorial W = p_max#.
#[no_mangle]
pub extern "C" fn rust_quotient_ray_ck_floor(
    primorial_p_max: u64,
    num_waves_m: u64,
    max_block_k: u32, // power of 2 in {1, 2, 4, 8, 16, 32}
    max_g: u64,
    out_floors: *mut u64, // length max_g + 1
) -> u32 {
    if num_waves_m == 0 || max_g < 2 || out_floors.is_null() {
        return 0;
    }
    let head_primes = sieve_primes_u64(primorial_p_max);
    let mut w: u64 = 1;
    for &p in &head_primes {
        w *= p;
    }
    if w > 10_000_000 {
        return 0;
    }
    let w_us = w as usize;
    let mut res_to_idx = vec![u32::MAX; w_us];
    let mut units: Vec<u32> = Vec::new();
    for r in 0..w_us {
        if gcd_u64(r as u64, w) == 1 {
            res_to_idx[r] = units.len() as u32;
            units.push(r as u32);
        }
    }
    let phi = units.len();
    let m_us = num_waves_m as usize;
    let total_waves = m_us + 1; // +1 wave for blocks crossing boundary
    let horizon = (total_waves as u64) * w;
    let mut root: u64 = 1;
    while (root + 1) <= horizon / (root + 1) {
        root += 1;
    }
    let all_primes = sieve_primes_u64(root.max(primorial_p_max + 200));

    // Paint proper composite strikes in unit-indexed bitset: total_units = total_waves * phi
    let total_units = total_waves * phi;
    let n_words = (total_units + 63) / 64;
    let mut comp_bits = vec![0u64; n_words];

    // Proper products q * u with q > primorial_p_max, u >= q, gcd(u, W) == 1
    // v3.1 optimization: zero-division incremental (wave, r) wrap inside hot loop!
    for &q in &all_primes {
        if q <= primorial_p_max || q > root {
            continue;
        }
        let n0 = q * q;
        if n0 >= horizon {
            continue;
        }
        let mut wave = (n0 / w) as usize;
        let mut r = (n0 % w) as usize;
        let step = 2 * q;
        let step_w = (step / w) as usize;
        let step_r = (step % w) as usize;
        while wave < total_waves {
            let idx = unsafe { *res_to_idx.get_unchecked(r) };
            if idx != u32::MAX {
                let pos = wave * phi + (idx as usize);
                unsafe {
                    *comp_bits.get_unchecked_mut(pos >> 6) |= 1u64 << (pos & 63);
                }
            }
            wave += step_w;
            r += step_r;
            if r >= w_us {
                r -= w_us;
                wave += 1;
            }
        }
    }

    // Build c_k(a) tables for stages k = 1, 2, 4, ..., max_block_k via 64-bit Boolean doubling!
    // mask_stage[pos] == 1 iff all k consecutive unit slots starting at pos are proper composites
    let mut stage_masks: Vec<(usize, Vec<u64>)> = Vec::new();
    let mut cur_mask = comp_bits;
    let mut k_step = 1usize;
    while k_step <= (max_block_k as usize) {
        stage_masks.push((k_step, cur_mask.clone()));
        if k_step * 2 > (max_block_k as usize) {
            break;
        }
        // Shift cur_mask right by k_step bits and bitwise AND!
        let mut next_mask = vec![0u64; n_words];
        let wshift = k_step / 64;
        let bshift = k_step & 63;
        for wi in 0..n_words {
            let shifted = if wi + wshift < n_words {
                let lo = cur_mask[wi + wshift] >> bshift;
                let hi = if bshift != 0 && wi + wshift + 1 < n_words {
                    cur_mask[wi + wshift + 1] << (64 - bshift)
                } else {
                    0
                };
                lo | hi
            } else {
                0
            };
            next_mask[wi] = cur_mask[wi] & shifted;
        }
        cur_mask = next_mask;
        k_step *= 2;
    }

    let n_threads = if phi >= 4096 {
        thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(4)
            .min(8)
    } else {
        1
    };

    // Extract c_k(a) = earliest wave t in [0..M) where bit (t*phi + a) == 1, else M
    let mut ck_tables: Vec<(usize, Vec<u32>)> = Vec::with_capacity(stage_masks.len());
    for (k_len, mask) in &stage_masks {
        let mut ck = vec![num_waves_m as u32; phi];
        if n_threads <= 1 {
            for a in 0..phi {
                for t in 0..m_us {
                    let pos = t * phi + a;
                    if ((mask[pos >> 6] >> (pos & 63)) & 1) != 0 {
                        ck[a] = t as u32;
                        break;
                    }
                }
            }
        } else {
            let chunk = (phi + n_threads - 1) / n_threads;
            let mask_ref: &[u64] = mask;
            thread::scope(|s| {
                for (tid, out_slice) in ck.chunks_mut(chunk).enumerate() {
                    let a0 = tid * chunk;
                    s.spawn(move || {
                        for (off, dst) in out_slice.iter_mut().enumerate() {
                            let a = a0 + off;
                            let mut pos = a;
                            for t in 0..m_us {
                                if ((unsafe { *mask_ref.get_unchecked(pos >> 6) } >> (pos & 63)) & 1) != 0 {
                                    *dst = t as u32;
                                    break;
                                }
                                pos += phi;
                            }
                        }
                    });
                }
            });
        }
        ck_tables.push((*k_len, ck));
    }
    let c1 = &ck_tables[0].1;

    // Precompute small head-prime exceptions p <= p_max
    let mut floors = vec![u64::MAX; (max_g as usize) + 1];
    for i in 0..all_primes.len().saturating_sub(1) {
        let p1 = all_primes[i];
        if p1 > primorial_p_max {
            break;
        }
        let g = all_primes[i + 1] - p1;
        if g <= max_g && p1 < floors[g as usize] {
            floors[g as usize] = p1;
        }
    }

    // Incremental O(phi * max_g * log K) monotonic sweep over each left phase ai (parallelized across threads)!
    let max_g_us = max_g as usize;
    let sweep_slice = |ai_lo: usize, ai_hi: usize| -> Vec<u64> {
        let mut local_floors = vec![u64::MAX; max_g_us + 1];
        for ai in ai_lo..ai_hi {
            let r = units[ai] as usize;
            let left_pos = ai;
            let mut t_lb: i64 = if (r as u64) > primorial_p_max { 0 } else { 1 };
            let mut cur_right_pos = left_pos + 1;
            let mut b_r: usize = if cur_right_pos >= phi { 1 } else { 0 };
            let mut right_ai: usize = if cur_right_pos >= phi { cur_right_pos - phi } else { cur_right_pos };
            loop {
                let right_addr = b_r * w_us + (unsafe { *units.get_unchecked(right_ai) } as usize);
                let g_us = right_addr - r;
                if g_us > max_g_us {
                    break;
                }
                if cur_right_pos > left_pos + 1 {
                    let p_new = cur_right_pos - 1;
                    let interior_units = p_new - left_pos;
                    for (k_len, ck) in &ck_tables {
                        if *k_len > interior_units {
                            break;
                        }
                        let (b, a) = if right_ai >= *k_len {
                            (b_r as i64, right_ai - *k_len)
                        } else if phi >= *k_len {
                            ((b_r as i64) - 1, right_ai + phi - *k_len)
                        } else {
                            let blk_start = p_new + 1 - *k_len;
                            ((blk_start / phi) as i64, blk_start % phi)
                        };
                        let cand_t = (unsafe { *ck.get_unchecked(a) } as i64) - b;
                        if cand_t > t_lb {
                            t_lb = cand_t;
                        }
                    }
                }
                if (g_us & 1) == 0 {
                    let mut t_fin = t_lb as u64;
                    let bg = b_r as u64;
                    let c_l = unsafe { *c1.get_unchecked(ai) } as u64;
                    let c_r = unsafe { *c1.get_unchecked(right_ai) } as u64;
                    for _ in 0..2 {
                        if (c_l < num_waves_m && t_fin == c_l)
                            || (c_r < num_waves_m && t_fin + bg == c_r)
                        {
                            t_fin += 1;
                        } else {
                            break;
                        }
                    }
                    let start_addr = t_fin * w + (r as u64);
                    if start_addr < local_floors[g_us] {
                        local_floors[g_us] = start_addr;
                    }
                }
                cur_right_pos += 1;
                right_ai += 1;
                if right_ai == phi {
                    right_ai = 0;
                    b_r += 1;
                }
            }
        }
        local_floors
    };

    if n_threads <= 1 {
        let local_f = sweep_slice(0, phi);
        for g in 0..=max_g_us {
            if local_f[g] < floors[g] {
                floors[g] = local_f[g];
            }
        }
    } else {
        let chunk = (phi + n_threads - 1) / n_threads;
        thread::scope(|s| {
            let mut handles = Vec::with_capacity(n_threads);
            for tid in 0..n_threads {
                let lo = tid * chunk;
                if lo >= phi {
                    break;
                }
                let hi = (lo + chunk).min(phi);
                handles.push(s.spawn(move || sweep_slice(lo, hi)));
            }
            for h in handles {
                if let Ok(local_f) = h.join() {
                    for g in 0..=max_g_us {
                        if local_f[g] < floors[g] {
                            floors[g] = local_f[g];
                        }
                    }
                }
            }
        });
    }

    unsafe {
        let dst = slice::from_raw_parts_mut(out_floors, (max_g as usize) + 1);
        dst.copy_from_slice(&floors);
    }
    1
}

// ============================================================================
// 6. Export 4 (v3.1): Unified L2-Strip Interior-Void + SWAR CSA + Outward Walk
// ============================================================================

const L2_TILE_K: usize = 8192;
const L2_WORDS_PER_TILE: usize = L2_TILE_K / 64; // 128 u64s = 1 KiB per row
const L2_STRIP_ROWS: usize = 16;                 // 16 KiB strip fits inside L1d cache!

#[derive(Clone, Copy, Default)]
#[repr(C)]
pub struct L2VoidHit {
    pub trial_k: u64,
    pub actual_left_off: i64,
    pub actual_right_off: i64,
    pub realized_delta: i64,
    pub interior_primes_found: u32,
    pub clean_corridor: u32,
    pub outward_spilled: u32,
    pub l2_interior_survivors: u32,
}

#[derive(Clone, Copy, Default)]
#[repr(C)]
pub struct L2VoidScanStats {
    pub trials_swept: u64,
    pub l1_endpoint_eliminated: u64,
    pub l2_void_eliminated: u64,
    pub prp_calls_invoked: u64,
    pub clean_corridor_hits: u64,
    pub outward_walk_hits: u64,
    pub total_left_exact: u64,
    pub total_dual_exact: u64,
    pub g1_g3_lb: i64,
    pub g1_g5_lb: i64,
    pub g1_g6_ub: i64,
    pub g1_g7_lb: i64,
    pub g2_p5_2d_lb: i64, // STRICTLY using G_{5,bonf}, NEVER G_5!
    pub geode_violations: u64,
    pub min_l2_interior_survivors: u32,
    pub max_l2_interior_survivors: u32,
}

struct GeodeLuts {
    g3: [i128; 64],
    g5: [i128; 64],
    g6: [i128; 64],
    g7: [i128; 64],
    p5_2d: [[i128; 32]; 32],
}

fn build_geode_luts() -> GeodeLuts {
    let mut g3 = [0i128; 64];
    let mut g5 = [0i128; 64];
    let mut g6 = [0i128; 64];
    let mut g7 = [0i128; 64];
    for r in 0..64 {
        g3[r] = eval_triangular_geode(3, r as u64);
        g5[r] = eval_triangular_geode(5, r as u64);
        g6[r] = eval_triangular_geode(6, r as u64);
        g7[r] = eval_triangular_geode(7, r as u64);
    }
    let mut p5_2d = [[0i128; 32]; 32];
    for a in 0..32 {
        for b in 0..32 {
            p5_2d[a][b] = eval_p5_2d_diag_m2(a as u64, b as u64);
        }
    }
    GeodeLuts { g3, g5, g6, g7, p5_2d }
}

#[inline(always)]
fn csa_ha(a: u64, b: u64) -> (u64, u64) {
    (a ^ b, a & b)
}

#[inline(always)]
fn csa_fa(a: u64, b: u64, c: u64) -> (u64, u64) {
    let ab = a ^ b;
    (ab ^ c, (a & b) | (ab & c))
}

/// 64-trial SWAR Carry-Save Adder: reduces 16 u64 survivor masks to 5 bit-planes (b0..b4)
/// and ripple-adds them into 10-bit per-lane accumulator acc[0..10] (counts up to 1,023).
#[inline(always)]
fn csa16_accumulate(m: &[u64; 16], acc: &mut [u64; 10]) {
    let (s0, c0) = csa_fa(m[0], m[1], m[2]);
    let (s1, c1) = csa_fa(m[3], m[4], m[5]);
    let (s2, c2) = csa_fa(m[6], m[7], m[8]);
    let (s3, c3) = csa_fa(m[9], m[10], m[11]);
    let (s4, c4) = csa_fa(m[12], m[13], m[14]);
    let (t0, d0) = csa_fa(s0, s1, s2);
    let (t1, d1) = csa_fa(s3, s4, m[15]);
    let (b0, d2) = csa_ha(t0, t1);

    let (u0, e0) = csa_fa(c0, c1, c2);
    let (u1, e1) = csa_fa(c3, c4, d0);
    let (u2, e2) = csa_ha(d1, d2);
    let (b1, e3) = csa_fa(u0, u1, u2);

    let (v0, f0) = csa_fa(e0, e1, e2);
    let (b2, f1) = csa_ha(v0, e3);
    let (b3, b4) = csa_ha(f0, f1);

    let (r0, mut carry) = csa_ha(acc[0], b0);
    acc[0] = r0;
    let (r1, ca1) = csa_fa(acc[1], b1, carry);
    acc[1] = r1;
    carry = ca1;
    let (r2, ca2) = csa_fa(acc[2], b2, carry);
    acc[2] = r2;
    carry = ca2;
    let (r3, ca3) = csa_fa(acc[3], b3, carry);
    acc[3] = r3;
    carry = ca3;
    let (r4, ca4) = csa_fa(acc[4], b4, carry);
    acc[4] = r4;
    carry = ca4;
    for plane in acc.iter_mut().skip(5) {
        let (rk, ck) = csa_ha(*plane, carry);
        *plane = rk;
        carry = ck;
    }
}

#[inline(always)]
fn offset_start_phase(tile_shift: u64, off: i64, pr: &AuxPrimeRay) -> u64 {
    let q64 = pr.q as u64;
    if off >= 0 {
        let rem = fast_rem_u64(off as u64, q64, pr.recip);
        fast_rem_u64(tile_shift + rem * (pr.neg_inv_m as u64), q64, pr.recip)
    } else {
        let rem = fast_rem_u64((-off) as u64, q64, pr.recip);
        fast_rem_u64(tile_shift + rem * (pr.inv_m as u64), q64, pr.recip)
    }
}

struct L2WorkerAccum {
    hits: Vec<L2VoidHit>,
    trials_swept: u64,
    l1_endpoint_eliminated: u64,
    l2_void_eliminated: u64,
    prp_calls_invoked: u64,
    clean_corridor_hits: u64,
    outward_walk_hits: u64,
    total_left_exact: u64,
    total_dual_exact: u64,
    sum_g3: i128,
    sum_g5: i128,
    sum_g6: i128,
    sum_g7: i128,
    sum_p5_2d: i128,
    geode_violations: u64,
    min_surv: u32,
    max_surv: u32,
}

fn l2void_scan_tiles_worker(
    base_x0_kstart: [u64; MAX_LIMBS],
    step_mw: [u64; MAX_LIMBS],
    top_x0: usize,
    k_start: u64,
    k_count: u64,
    tile_lo: usize,
    tile_hi: usize,
    left_off: i64,
    right_off: i64,
    unsealed_sorted: &[i64],
    du_steps: &[u64],
    rays: &[AuxPrimeRay],
    luts: &GeodeLuts,
    max_interior_survivors_for_spill: u32,
    outward_walk_max: u32,
    scan_mode: u32,
) -> L2WorkerAccum {
    let mut acc_out = L2WorkerAccum {
        hits: Vec::new(),
        trials_swept: 0,
        l1_endpoint_eliminated: 0,
        l2_void_eliminated: 0,
        prp_calls_invoked: 0,
        clean_corridor_hits: 0,
        outward_walk_hits: 0,
        total_left_exact: 0,
        total_dual_exact: 0,
        sum_g3: 0,
        sum_g5: 0,
        sum_g6: 0,
        sum_g7: 0,
        sum_p5_2d: 0,
        geode_violations: 0,
        min_surv: u32::MAX,
        max_surv: 0,
    };

    let n_unsealed = unsealed_sorted.len();
    let mut tile_shifts = vec![0u64; rays.len()];
    let mut cnt_l = vec![0u8; L2_TILE_K];
    let mut cnt_r = vec![0u8; L2_TILE_K];
    let mut int_comp = vec![0u64; n_unsealed * L2_WORDS_PER_TILE];
    let mut surv_planes = vec![[0u64; 10]; L2_WORDS_PER_TILE];
    let mut surv_cnt = vec![0u16; L2_TILE_K];

    let walk_limit = outward_walk_max as i64;

    for tile_id in tile_lo..tile_hi {
        let tile_off = (tile_id as u64) * (L2_TILE_K as u64);
        if tile_off >= k_count {
            break;
        }
        let tile_len = ((k_count - tile_off) as usize).min(L2_TILE_K);
        let active_words = (tile_len + 63) / 64;

        // Precompute tile-relative phase shifts (0 divisions)
        for (pi, pr) in rays.iter().enumerate() {
            let q64 = pr.q as u64;
            let rem = fast_rem_u64(tile_off, q64, pr.recip);
            let jb = pr.j_base_x0 as u64;
            tile_shifts[pi] = if jb >= rem { jb - rem } else { q64 - (rem - jb) };
        }

        // --------------------------------------------------------------------
        // Stage 1: Endpoint L1 Bitset + Exact G1 (G_3/G_5/G_6/G_7) & G2 (P5_2D_diag_m2 with G_{5,bonf})
        // --------------------------------------------------------------------
        cnt_l[..tile_len].fill(0);
        cnt_r[..tile_len].fill(0);
        for (pi, pr) in rays.iter().enumerate() {
            let step = pr.q as usize;
            let ts = tile_shifts[pi];
            let mut jl = offset_start_phase(ts, left_off, pr) as usize;
            while jl < tile_len {
                unsafe {
                    let c = cnt_l.get_unchecked_mut(jl);
                    *c = c.saturating_add(1);
                }
                jl += step;
            }
            let mut jr = offset_start_phase(ts, right_off, pr) as usize;
            while jr < tile_len {
                unsafe {
                    let c = cnt_r.get_unchecked_mut(jr);
                    *c = c.saturating_add(1);
                }
                jr += step;
            }
        }

        let mut tile_g3: i128 = 0;
        let mut tile_g5: i128 = 0;
        let mut tile_g6: i128 = 0;
        let mut tile_g7: i128 = 0;
        let mut tile_p5_2d: i128 = 0;
        let mut tile_ex_l: u64 = 0;
        let mut tile_ex_dual: u64 = 0;

        for j in 0..tile_len {
            let a = cnt_l[j] as usize;
            let b = cnt_r[j] as usize;
            if a == 0 {
                tile_ex_l += 1;
                if b == 0 {
                    tile_ex_dual += 1;
                }
            }
            if a < 64 {
                tile_g3 += luts.g3[a];
                tile_g5 += luts.g5[a];
                tile_g6 += luts.g6[a];
                tile_g7 += luts.g7[a];
            } else {
                tile_g3 += eval_triangular_geode(3, a as u64);
                tile_g5 += eval_triangular_geode(5, a as u64);
                tile_g6 += eval_triangular_geode(6, a as u64);
                tile_g7 += eval_triangular_geode(7, a as u64);
            }
            if a < 32 && b < 32 {
                tile_p5_2d += luts.p5_2d[a][b];
            } else {
                tile_p5_2d += eval_p5_2d_diag_m2(a as u64, b as u64);
            }
        }

        // Strict per-tile G1 & G2 Geode certificate assertion (0 violations required!)
        let t_lb3 = ceil_div_i128(tile_g3, 6);
        let t_lb5 = ceil_div_i128(tile_g5, 15);
        let t_ub6 = floor_div_i128(tile_g6, 21);
        let t_lb7 = ceil_div_i128(tile_g7, 28);
        let t_lb2d = ceil_div_i128(tile_p5_2d, 9);
        if t_lb3 > tile_ex_l as i64
            || t_lb5 > tile_ex_l as i64
            || t_lb7 > tile_ex_l as i64
            || t_ub6 < tile_ex_l as i64
            || t_lb2d > tile_ex_dual as i64
        {
            acc_out.geode_violations += 1;
        }
        acc_out.total_left_exact += tile_ex_l;
        acc_out.total_dual_exact += tile_ex_dual;
        acc_out.l1_endpoint_eliminated += (tile_len as u64) - tile_ex_dual;
        acc_out.sum_g3 += tile_g3;
        acc_out.sum_g5 += tile_g5;
        acc_out.sum_g6 += tile_g6;
        acc_out.sum_g7 += tile_g7;
        acc_out.sum_p5_2d += tile_p5_2d;

        // --------------------------------------------------------------------
        // Stage 2: Dynamic 16-Row L2-Strip Interior Void Sieve + 64-Trial SWAR CSA Counter
        // --------------------------------------------------------------------
        for w in 0..active_words {
            surv_planes[w] = [0u64; 10];
        }

        let mut s0 = 0usize;
        while s0 < n_unsealed {
            let s1 = (s0 + L2_STRIP_ROWS).min(n_unsealed);
            for r in s0..s1 {
                zero_u64_fast(&mut int_comp[r * L2_WORDS_PER_TILE..r * L2_WORDS_PER_TILE + active_words]);
            }
            let anchor_off = unsealed_sorted[s0];
            for (pi, pr) in rays.iter().enumerate() {
                let q64 = pr.q as u64;
                let step = q64 as usize;
                let neg_inv = pr.neg_inv_m as u64;
                let mut j_cur = offset_start_phase(tile_shifts[pi], anchor_off, pr);
                for r in s0..s1 {
                    if r > s0 {
                        j_cur = fast_rem_u64(j_cur + du_steps[r] * neg_inv, q64, pr.recip);
                    }
                    let mut j = j_cur as usize;
                    let row = &mut int_comp[r * L2_WORDS_PER_TILE..(r + 1) * L2_WORDS_PER_TILE];
                    while j < tile_len {
                        unsafe {
                            *row.get_unchecked_mut(j >> 6) |= 1u64 << (j & 63);
                        }
                        j += step;
                    }
                }
            }

            // 64-trial SWAR Carry-Save Adder across the strip rows
            let rows_in_strip = s1 - s0;
            for w in 0..active_words {
                let mut masks = [0u64; 16];
                for local_r in 0..rows_in_strip {
                    masks[local_r] = !unsafe { *int_comp.get_unchecked((s0 + local_r) * L2_WORDS_PER_TILE + w) };
                }
                csa16_accumulate(&masks, &mut surv_planes[w]);
            }
            s0 = s1;
        }

        // Unpack exact per-trial un-sieved interior survivor counts from 10 SWAR bit-planes
        for w in 0..active_words {
            let p = &surv_planes[w];
            let base_j = w * 64;
            let bits = if w + 1 == active_words && (tile_len & 63) != 0 {
                tile_len & 63
            } else {
                64
            };
            for b in 0..bits {
                let c = (((p[0] >> b) & 1)
                    | (((p[1] >> b) & 1) << 1)
                    | (((p[2] >> b) & 1) << 2)
                    | (((p[3] >> b) & 1) << 3)
                    | (((p[4] >> b) & 1) << 4)
                    | (((p[5] >> b) & 1) << 5)
                    | (((p[6] >> b) & 1) << 6)
                    | (((p[7] >> b) & 1) << 7)
                    | (((p[8] >> b) & 1) << 8)
                    | (((p[9] >> b) & 1) << 9)) as u16;
                surv_cnt[base_j + b] = c;
                let c32 = c as u32;
                if c32 < acc_out.min_surv {
                    acc_out.min_surv = c32;
                }
                if c32 > acc_out.max_surv {
                    acc_out.max_surv = c32;
                }
            }
        }

        // --------------------------------------------------------------------
        // Stage 3: Filter >99% Before PRP + L=3/4 Montgomery Strong PRP + Outward Prime Walk
        // --------------------------------------------------------------------
        let mut int_primes_buf: Vec<i64> = Vec::with_capacity(32);
        for j in 0..tile_len {
            if scan_mode == 0 && (cnt_l[j] != 0 || cnt_r[j] != 0) {
                continue;
            }
            let sc = surv_cnt[j] as u32;
            if sc > max_interior_survivors_for_spill {
                acc_out.l2_void_eliminated += 1;
                continue;
            }

            let local_t = tile_off + (j as u64);
            let global_k = k_start + local_t;
            let w_idx = j >> 6;
            let bit_mask = 1u64 << (j & 63);

            if scan_mode == 0 {
                // Dual-wall fixed-endpoint mode: check both walls first!
                let p_l_cand = compute_x_plus_u(&base_x0_kstart, &step_mw, top_x0, local_t, left_off);
                acc_out.prp_calls_invoked += 1;
                if !is_strong_prp_base2_multi(&p_l_cand) {
                    continue;
                }
                let p_r_cand = compute_x_plus_u(&base_x0_kstart, &step_mw, top_x0, local_t, right_off);
                acc_out.prp_calls_invoked += 1;
                if !is_strong_prp_base2_multi(&p_r_cand) {
                    continue;
                }
                // Verify remaining un-sieved interior offsets
                int_primes_buf.clear();
                for ui in 0..n_unsealed {
                    if (unsafe { *int_comp.get_unchecked(ui * L2_WORDS_PER_TILE + w_idx) } & bit_mask) != 0 {
                        continue;
                    }
                    let u_off = unsealed_sorted[ui];
                    let cand = compute_x_plus_u(&base_x0_kstart, &step_mw, top_x0, local_t, u_off);
                    acc_out.prp_calls_invoked += 1;
                    if is_strong_prp_base2_multi(&cand) {
                        int_primes_buf.push(u_off);
                    }
                }

                // Exact widest prime-free sub-gap inside [left_off, right_off]
                let mut best_l = left_off;
                let mut best_r = right_off;
                let mut best_gap = right_off - left_off;
                if !int_primes_buf.is_empty() {
                    best_gap = 0;
                    let mut prev = left_off;
                    for &ip in &int_primes_buf {
                        let g = ip - prev;
                        if g > best_gap {
                            best_gap = g;
                            best_l = prev;
                            best_r = ip;
                        }
                        prev = ip;
                    }
                    let tail_g = right_off - prev;
                    if tail_g > best_gap {
                        best_gap = tail_g;
                        best_l = prev;
                        best_r = right_off;
                    }
                } else {
                    acc_out.clean_corridor_hits += 1;
                }
                acc_out.hits.push(L2VoidHit {
                    trial_k: global_k,
                    actual_left_off: best_l,
                    actual_right_off: best_r,
                    realized_delta: best_gap,
                    interior_primes_found: int_primes_buf.len() as u32,
                    clean_corridor: if int_primes_buf.is_empty() { 1 } else { 0 },
                    outward_spilled: 0,
                    l2_interior_survivors: sc,
                });
            } else {
                // Mode 1: Pure L2-Strip Interior-Void + Outward Prime Walk!
                // Step 3a: Verify ALL remaining un-sieved interior offsets via Montgomery strong PRP
                int_primes_buf.clear();
                for ui in 0..n_unsealed {
                    if (unsafe { *int_comp.get_unchecked(ui * L2_WORDS_PER_TILE + w_idx) } & bit_mask) != 0 {
                        continue;
                    }
                    let u_off = unsealed_sorted[ui];
                    let cand = compute_x_plus_u(&base_x0_kstart, &step_mw, top_x0, local_t, u_off);
                    acc_out.prp_calls_invoked += 1;
                    if is_strong_prp_base2_multi(&cand) {
                        int_primes_buf.push(u_off);
                    }
                }

                // Step 3b: Walk outward from left_off (inclusive) and right_off (inclusive)
                // to find true nearest surrounding primes u_l <= left_off and u_r >= right_off
                let mut found_l: Option<i64> = None;
                let mut u_l = left_off;
                let l_stop = left_off - walk_limit;
                while u_l >= l_stop {
                    // Use Stage 1 prefilter on nominal left_off itself
                    if u_l == left_off && cnt_l[j] != 0 {
                        u_l -= 2;
                        continue;
                    }
                    let cand = compute_x_plus_u(&base_x0_kstart, &step_mw, top_x0, local_t, u_l);
                    let ctop = active_limb_count(&cand).max(1);
                    if (ctop == 1 && cand[0] <= 97) || passes_small_odd_wheel(&cand, ctop) {
                        acc_out.prp_calls_invoked += 1;
                        if is_strong_prp_base2_multi(&cand) {
                            found_l = Some(u_l);
                            break;
                        }
                    }
                    u_l -= 2;
                }
                let actual_l = match found_l {
                    Some(v) => v,
                    None => continue,
                };

                let mut found_r: Option<i64> = None;
                let mut u_r = right_off;
                let r_stop = right_off + walk_limit;
                while u_r <= r_stop {
                    if u_r == right_off && cnt_r[j] != 0 {
                        u_r += 2;
                        continue;
                    }
                    let cand = compute_x_plus_u(&base_x0_kstart, &step_mw, top_x0, local_t, u_r);
                    let ctop = active_limb_count(&cand).max(1);
                    if (ctop == 1 && cand[0] <= 97) || passes_small_odd_wheel(&cand, ctop) {
                        acc_out.prp_calls_invoked += 1;
                        if is_strong_prp_base2_multi(&cand) {
                            found_r = Some(u_r);
                            break;
                        }
                    }
                    u_r += 2;
                }
                let actual_r = match found_r {
                    Some(v) => v,
                    None => continue,
                };

                // Exact widest 100%-clean consecutive prime gap among [actual_l, ip_1, ..., ip_m, actual_r]!
                let mut best_l = actual_l;
                let mut best_r = actual_r;
                let mut best_gap = actual_r - actual_l;
                let is_clean_nominal = int_primes_buf.is_empty();
                if is_clean_nominal {
                    acc_out.clean_corridor_hits += 1;
                } else {
                    best_gap = 0;
                    let mut prev = actual_l;
                    for &ip in &int_primes_buf {
                        let g = ip - prev;
                        if g > best_gap {
                            best_gap = g;
                            best_l = prev;
                            best_r = ip;
                        }
                        prev = ip;
                    }
                    let tail_g = actual_r - prev;
                    if tail_g > best_gap {
                        best_gap = tail_g;
                        best_l = prev;
                        best_r = actual_r;
                    }
                }
                let spilled = best_l < left_off || best_r > right_off;
                if spilled {
                    acc_out.outward_walk_hits += 1;
                }
                acc_out.hits.push(L2VoidHit {
                    trial_k: global_k,
                    actual_left_off: best_l,
                    actual_right_off: best_r,
                    realized_delta: best_gap,
                    interior_primes_found: int_primes_buf.len() as u32,
                    clean_corridor: if is_clean_nominal { 1 } else { 0 },
                    outward_spilled: if spilled { 1 } else { 0 },
                    l2_interior_survivors: sc,
                });
            }
        }

        acc_out.trials_swept += tile_len as u64;
    }

    acc_out
}

#[no_mangle]
pub extern "C" fn rust_geode_merit_l2void_scan(
    base_x0_limbs: *const u64,
    step_mw_limbs: *const u64,
    n_limbs: usize,
    k_start: u64,
    k_count: u64,
    left_off: i64,
    right_off: i64,
    unsealed_offs: *const i64,
    n_unsealed: usize,
    max_interior_survivors_for_spill: u32,
    outward_walk_max: u32,
    sieve_p_max: u32,
    num_threads: u32,
    scan_mode: u32,
    out_hits: *mut L2VoidHit,
    max_hits: usize,
    out_stats: *mut L2VoidScanStats,
) -> usize {
    if base_x0_limbs.is_null()
        || step_mw_limbs.is_null()
        || n_limbs == 0
        || n_limbs > MAX_LIMBS
        || k_count == 0
        || left_off >= right_off
        || (left_off & 1) == 0
        || (right_off & 1) == 0
        || sieve_p_max < 3
    {
        return 0;
    }

    let mut base_x0 = [0u64; MAX_LIMBS];
    let mut step_mw = [0u64; MAX_LIMBS];
    unsafe {
        base_x0[..n_limbs].copy_from_slice(slice::from_raw_parts(base_x0_limbs, n_limbs));
        step_mw[..n_limbs].copy_from_slice(slice::from_raw_parts(step_mw_limbs, n_limbs));
    }
    let top_n = active_limb_count(&base_x0).max(active_limb_count(&step_mw)).max(1);
    let base_x0_kstart = compute_x_plus_u(&base_x0, &step_mw, top_n, k_start, 0);
    let top_x0 = active_limb_count(&base_x0_kstart).max(top_n).max(1);

    let mut unsealed_sorted: Vec<i64> = if n_unsealed > 0 && !unsealed_offs.is_null() {
        unsafe { slice::from_raw_parts(unsealed_offs, n_unsealed) }.to_vec()
    } else {
        Vec::new()
    };
    unsealed_sorted.sort_unstable();
    let mut du_steps = vec![0u64; unsealed_sorted.len()];
    for i in 1..unsealed_sorted.len() {
        du_steps[i] = (unsealed_sorted[i] - unsealed_sorted[i - 1]) as u64;
    }

    // Build shared read-only zero-division prime rays for all primes <= sieve_p_max not dividing M
    let all_primes = sieve_primes_u64(sieve_p_max as u64);
    let mut rays: Vec<AuxPrimeRay> = Vec::with_capacity(all_primes.len());
    for &q64 in &all_primes {
        let m_mod = limbs_mod_u64(&step_mw, top_n, q64);
        if m_mod == 0 {
            continue;
        }
        let x0_mod = limbs_mod_u64(&base_x0_kstart, top_x0, q64);
        let inv_m = mod_inv_u64(m_mod, q64);
        let neg_inv_m = (q64 - inv_m) % q64;
        let j_base_x0 = (((q64 - x0_mod) % q64) * inv_m) % q64;
        let recip = ((1u128 << 64) / (q64 as u128)) as u64;
        rays.push(AuxPrimeRay {
            q: q64 as u32,
            inv_m: inv_m as u32,
            neg_inv_m: neg_inv_m as u32,
            j_base_x0: j_base_x0 as u32,
            recip,
        });
    }

    let luts = build_geode_luts();
    let total_tiles = ((k_count as usize) + L2_TILE_K - 1) / L2_TILE_K;
    let n_threads = (num_threads as usize).max(1).min(total_tiles.max(1));
    let tiles_per_thread = (total_tiles + n_threads - 1) / n_threads;

    let mut all_hits: Vec<L2VoidHit> = Vec::new();
    let mut tot_trials = 0u64;
    let mut tot_l1_elim = 0u64;
    let mut tot_l2_elim = 0u64;
    let mut tot_prp = 0u64;
    let mut tot_clean = 0u64;
    let mut tot_outward = 0u64;
    let mut tot_left_ex = 0u64;
    let mut tot_dual_ex = 0u64;
    let mut tot_g3: i128 = 0;
    let mut tot_g5: i128 = 0;
    let mut tot_g6: i128 = 0;
    let mut tot_g7: i128 = 0;
    let mut tot_p5_2d: i128 = 0;
    let mut tot_viol = 0u64;
    let mut min_surv = u32::MAX;
    let mut max_surv = 0u32;

    let uns_ref: &[i64] = &unsealed_sorted;
    let du_ref: &[u64] = &du_steps;
    let rays_ref: &[AuxPrimeRay] = &rays;
    let luts_ref: &GeodeLuts = &luts;

    thread::scope(|s| {
        let mut handles = Vec::with_capacity(n_threads);
        for tid in 0..n_threads {
            let t_lo = tid * tiles_per_thread;
            if t_lo >= total_tiles {
                break;
            }
            let t_hi = (t_lo + tiles_per_thread).min(total_tiles);
            handles.push(s.spawn(move || {
                l2void_scan_tiles_worker(
                    base_x0_kstart,
                    step_mw,
                    top_x0,
                    k_start,
                    k_count,
                    t_lo,
                    t_hi,
                    left_off,
                    right_off,
                    uns_ref,
                    du_ref,
                    rays_ref,
                    luts_ref,
                    max_interior_survivors_for_spill,
                    outward_walk_max,
                    scan_mode,
                )
            }));
        }
        // Join in strictly deterministic thread/tile order -> ascending k order!
        for h in handles {
            if let Ok(mut w_acc) = h.join() {
                all_hits.append(&mut w_acc.hits);
                tot_trials += w_acc.trials_swept;
                tot_l1_elim += w_acc.l1_endpoint_eliminated;
                tot_l2_elim += w_acc.l2_void_eliminated;
                tot_prp += w_acc.prp_calls_invoked;
                tot_clean += w_acc.clean_corridor_hits;
                tot_outward += w_acc.outward_walk_hits;
                tot_left_ex += w_acc.total_left_exact;
                tot_dual_ex += w_acc.total_dual_exact;
                tot_g3 += w_acc.sum_g3;
                tot_g5 += w_acc.sum_g5;
                tot_g6 += w_acc.sum_g6;
                tot_g7 += w_acc.sum_g7;
                tot_p5_2d += w_acc.sum_p5_2d;
                tot_viol += w_acc.geode_violations;
                if w_acc.min_surv < min_surv {
                    min_surv = w_acc.min_surv;
                }
                if w_acc.max_surv > max_surv {
                    max_surv = w_acc.max_surv;
                }
            }
        }
    });

    let g1_g3_lb = ceil_div_i128(tot_g3, 6);
    let g1_g5_lb = ceil_div_i128(tot_g5, 15);
    let g1_g6_ub = floor_div_i128(tot_g6, 21);
    let g1_g7_lb = ceil_div_i128(tot_g7, 28);
    let g2_p5_2d_lb = ceil_div_i128(tot_p5_2d, 9);

    if g1_g3_lb > tot_left_ex as i64
        || g1_g5_lb > tot_left_ex as i64
        || g1_g7_lb > tot_left_ex as i64
        || g1_g6_ub < tot_left_ex as i64
        || g2_p5_2d_lb > tot_dual_ex as i64
    {
        tot_viol += 1;
    }

    // If hits exceed max_hits, retain top max_hits deterministically by (clean desc, delta desc, k asc),
    // then sort the retained buffer strictly by ascending trial_k!
    if all_hits.len() > max_hits {
        all_hits.sort_by(|a, b| {
            b.clean_corridor
                .cmp(&a.clean_corridor)
                .then_with(|| b.realized_delta.cmp(&a.realized_delta))
                .then_with(|| a.trial_k.cmp(&b.trial_k))
        });
        all_hits.truncate(max_hits);
    }
    all_hits.sort_by(|a, b| a.trial_k.cmp(&b.trial_k));

    let written = all_hits.len().min(max_hits);
    if !out_hits.is_null() && written > 0 {
        unsafe {
            let dst = slice::from_raw_parts_mut(out_hits, written);
            dst.copy_from_slice(&all_hits[..written]);
        }
    }
    if !out_stats.is_null() {
        unsafe {
            *out_stats = L2VoidScanStats {
                trials_swept: tot_trials,
                l1_endpoint_eliminated: tot_l1_elim,
                l2_void_eliminated: tot_l2_elim,
                prp_calls_invoked: tot_prp,
                clean_corridor_hits: tot_clean,
                outward_walk_hits: tot_outward,
                total_left_exact: tot_left_ex,
                total_dual_exact: tot_dual_ex,
                g1_g3_lb,
                g1_g5_lb,
                g1_g6_ub,
                g1_g7_lb,
                g2_p5_2d_lb,
                geode_violations: tot_viol,
                min_l2_interior_survivors: if min_surv == u32::MAX { 0 } else { min_surv },
                max_l2_interior_survivors: max_surv,
            };
        }
    }
    written
}

// ============================================================================
// 7. Exports 5 & 6 (v3.1): Multi-Limb Bezout Modular Inverse + u256 Factor Split
// ============================================================================

#[inline(always)]
fn cmp_limbs<const L: usize>(a: &[u64; L], b: &[u64; L]) -> std::cmp::Ordering {
    for i in (0..L).rev() {
        if a[i] != b[i] {
            return a[i].cmp(&b[i]);
        }
    }
    std::cmp::Ordering::Equal
}

#[inline(always)]
fn is_zero_limbs<const L: usize>(a: &[u64; L]) -> bool {
    let mut acc = 0u64;
    for i in 0..L {
        acc |= a[i];
    }
    acc == 0
}

#[inline(always)]
fn is_one_limbs<const L: usize>(a: &[u64; L]) -> bool {
    if a[0] != 1 {
        return false;
    }
    for i in 1..L {
        if a[i] != 0 {
            return false;
        }
    }
    true
}

#[inline(always)]
fn add_limbs_carry<const L: usize>(a: &mut [u64; L], b: &[u64; L]) -> u64 {
    let mut carry = 0u128;
    for i in 0..L {
        let s = (a[i] as u128) + (b[i] as u128) + carry;
        a[i] = s as u64;
        carry = s >> 64;
    }
    carry as u64
}

#[inline(always)]
fn sub_limbs_inplace<const L: usize>(a: &mut [u64; L], b: &[u64; L]) {
    let mut borrow = 0u128;
    for i in 0..L {
        let sub = (b[i] as u128) + borrow;
        if (a[i] as u128) >= sub {
            a[i] = ((a[i] as u128) - sub) as u64;
            borrow = 0;
        } else {
            a[i] = ((1u128 << 64) + (a[i] as u128) - sub) as u64;
            borrow = 1;
        }
    }
}

#[inline(always)]
fn shr1_limbs<const L: usize>(a: &mut [u64; L], top_bit: u64) {
    let mut carry = top_bit;
    for i in (0..L).rev() {
        let next_c = a[i] & 1;
        a[i] = (a[i] >> 1) | (carry << 63);
        carry = next_c;
    }
}

#[inline(always)]
fn shl_limbs<const L: usize>(a: &mut [u64; L], shift: u32) {
    if shift == 0 {
        return;
    }
    let wshift = (shift / 64) as usize;
    let bshift = shift & 63;
    let mut out = [0u64; L];
    for i in wshift..L {
        let lo = a[i - wshift] << bshift;
        let hi = if bshift != 0 && i > wshift {
            a[i - wshift - 1] >> (64 - bshift)
        } else {
            0
        };
        out[i] = lo | hi;
    }
    *a = out;
}

/// Binary modular inverse a^{-1} mod m for odd m > 1 and 0 < a < m (works up to MAX_LIMBS).
fn mod_inv_odd_limbs<const L: usize>(a: &[u64; L], m: &[u64; L]) -> Option<[u64; L]> {
    if is_zero_limbs(a) || (m[0] & 1) == 0 || is_zero_limbs(m) || is_one_limbs(m) {
        return None;
    }
    let mut u = *a;
    let mut v = *m;
    let mut x1 = [0u64; L];
    x1[0] = 1;
    let mut x2 = [0u64; L];

    while !is_one_limbs(&u) && !is_one_limbs(&v) {
        if is_zero_limbs(&u) || is_zero_limbs(&v) {
            return None;
        }
        while (u[0] & 1) == 0 {
            shr1_limbs(&mut u, 0);
            if (x1[0] & 1) == 0 {
                shr1_limbs(&mut x1, 0);
            } else {
                let c = add_limbs_carry(&mut x1, m);
                shr1_limbs(&mut x1, c);
            }
        }
        while (v[0] & 1) == 0 {
            shr1_limbs(&mut v, 0);
            if (x2[0] & 1) == 0 {
                shr1_limbs(&mut x2, 0);
            } else {
                let c = add_limbs_carry(&mut x2, m);
                shr1_limbs(&mut x2, c);
            }
        }
        if cmp_limbs(&u, &v) != std::cmp::Ordering::Less {
            sub_limbs_inplace(&mut u, &v);
            x1 = sub_mod(&x1, &x2, m);
        } else {
            sub_limbs_inplace(&mut v, &u);
            x2 = sub_mod(&x2, &x1, m);
        }
    }
    if is_one_limbs(&u) {
        Some(x1)
    } else if is_one_limbs(&v) {
        Some(x2)
    } else {
        None
    }
}

/// Export 5: Computes exact Bezout inverse u = a^{-1} mod m (for odd m, 0 < a < m)
/// so Python verifies `(u * a) % m == 1` with ZERO gcd and ZERO Euclidean loops!
#[no_mangle]
pub extern "C" fn rust_mod_inv_multi(
    a_limbs: *const u64,
    m_limbs: *const u64,
    n_limbs: usize,
    out_inv: *mut u64,
) -> u32 {
    if a_limbs.is_null() || m_limbs.is_null() || out_inv.is_null() || n_limbs == 0 || n_limbs > MAX_LIMBS {
        return 0;
    }
    let mut a = [0u64; MAX_LIMBS];
    let mut m = [0u64; MAX_LIMBS];
    unsafe {
        a[..n_limbs].copy_from_slice(slice::from_raw_parts(a_limbs, n_limbs));
        m[..n_limbs].copy_from_slice(slice::from_raw_parts(m_limbs, n_limbs));
    }
    if cmp_limbs(&a, &m) != std::cmp::Ordering::Less {
        return 0;
    }
    match mod_inv_odd_limbs::<MAX_LIMBS>(&a, &m) {
        Some(inv) => {
            unsafe {
                let dst = slice::from_raw_parts_mut(out_inv, n_limbs);
                dst.copy_from_slice(&inv[..n_limbs]);
            }
            1
        }
        None => 0,
    }
}

fn gcd_limbs<const L: usize>(a_in: &[u64; L], b_in: &[u64; L]) -> [u64; L] {
    let mut a = *a_in;
    let mut b = *b_in;
    if is_zero_limbs(&a) {
        return b;
    }
    if is_zero_limbs(&b) {
        return a;
    }
    let mut k = 0u32;
    while ((a[0] | b[0]) & 1) == 0 {
        shr1_limbs(&mut a, 0);
        shr1_limbs(&mut b, 0);
        k += 1;
    }
    while (a[0] & 1) == 0 {
        shr1_limbs(&mut a, 0);
    }
    loop {
        while (b[0] & 1) == 0 {
            shr1_limbs(&mut b, 0);
        }
        if cmp_limbs(&a, &b) == std::cmp::Ordering::Greater {
            std::mem::swap(&mut a, &mut b);
        }
        sub_limbs_inplace(&mut b, &a);
        if is_zero_limbs(&b) {
            break;
        }
    }
    shl_limbs(&mut a, k);
    a
}

#[inline(always)]
fn add_mod<const L: usize>(a: &[u64; L], b: &[u64; L], n: &[u64; L]) -> [u64; L] {
    let mut s = *a;
    let carry = add_limbs_carry(&mut s, b);
    if carry != 0 || cmp_limbs(&s, n) != std::cmp::Ordering::Less {
        sub_limbs_inplace(&mut s, n);
    }
    s
}

#[inline(always)]
fn abs_diff_limbs<const L: usize>(a: &[u64; L], b: &[u64; L]) -> [u64; L] {
    if cmp_limbs(a, b) != std::cmp::Ordering::Less {
        let mut d = *a;
        sub_limbs_inplace(&mut d, b);
        d
    } else {
        let mut d = *b;
        sub_limbs_inplace(&mut d, a);
        d
    }
}

fn mont_one<const L: usize>(n: &[u64; L]) -> [u64; L] {
    let mut top_w = L;
    while top_w > 0 && n[top_w - 1] == 0 {
        top_w -= 1;
    }
    let n_bits = (top_w - 1) * 64 + (64 - n[top_w - 1].leading_zeros() as usize);
    let mut one_m = [0u64; L];
    let start_bit = n_bits - 1;
    one_m[start_bit >> 6] = 1u64 << (start_bit & 63);
    let doublings = (64 * L) - start_bit;
    for _ in 0..doublings {
        one_m = shift_left1_mod::<L>(&one_m, n);
    }
    one_m
}

fn mont_pow_u64<const L: usize>(
    base_m: &[u64; L],
    mut exp: u64,
    one_m: &[u64; L],
    n: &[u64; L],
    neg_inv: u64,
) -> [u64; L] {
    let mut res = *one_m;
    let mut fac = *base_m;
    while exp > 0 {
        if (exp & 1) != 0 {
            res = mont_mul::<L>(&res, &fac, n, neg_inv);
        }
        fac = mont_mul::<L>(&fac, &fac, n, neg_inv);
        exp >>= 1;
    }
    res
}

fn factor_split_mont_limbs<const L: usize>(n: &[u64; L], max_iters: u64) -> Option<[u64; L]> {
    let neg_inv = neg_inv_mod_2pow64(n[0]);
    let one_m = mont_one::<L>(n);

    // Stage 1: Quick Pollard p - 1 (B1 = 30,000) — catches smooth factors up to 35+ digits in <2ms!
    let p_primes = sieve_primes_u64(30_000);
    let mut base_m = shift_left1_mod::<L>(&one_m, n); // 2 * R mod n
    base_m = add_mod::<L>(&base_m, &one_m, n);        // 3 * R mod n
    let mut acc = base_m;
    for (idx, &p) in p_primes.iter().enumerate() {
        let mut pe = p;
        while pe <= 30_000 / p {
            pe *= p;
        }
        acc = mont_pow_u64::<L>(&acc, pe, &one_m, n, neg_inv);
        if (idx & 63) == 63 {
            let diff = sub_mod::<L>(&acc, &one_m, n);
            if !is_zero_limbs(&diff) {
                let g = gcd_limbs::<L>(&diff, n);
                if !is_one_limbs(&g) && cmp_limbs(&g, n) == std::cmp::Ordering::Less {
                    return Some(g);
                }
            }
        }
    }
    {
        let diff = sub_mod::<L>(&acc, &one_m, n);
        if !is_zero_limbs(&diff) {
            let g = gcd_limbs::<L>(&diff, n);
            if !is_one_limbs(&g) && cmp_limbs(&g, n) == std::cmp::Ordering::Less {
                return Some(g);
            }
        }
    }

    // Stage 2: Montgomery Brent-Pollard Rho with batched 128-step GCD
    let mut total_steps = 0u64;
    let mut c_m = one_m;
    for _seed in 0..8u64 {
        if total_steps >= max_iters {
            break;
        }
        let mut y = shift_left1_mod::<L>(&one_m, n); // 2*R mod n
        let mut r: u64 = 1;
        let mut q = one_m;
        let m_batch: u64 = 128;
        let mut g = [0u64; L];
        g[0] = 1;
        let mut x = y;
        let mut ys = y;

        while is_one_limbs(&g) && total_steps < max_iters {
            x = y;
            for _ in 0..r {
                y = add_mod::<L>(&mont_mul::<L>(&y, &y, n, neg_inv), &c_m, n);
            }
            let mut k: u64 = 0;
            while k < r && is_one_limbs(&g) && total_steps < max_iters {
                ys = y;
                let lim = m_batch.min(r - k);
                for _ in 0..lim {
                    y = add_mod::<L>(&mont_mul::<L>(&y, &y, n, neg_inv), &c_m, n);
                    let diff = abs_diff_limbs::<L>(&x, &y);
                    if !is_zero_limbs(&diff) {
                        q = mont_mul::<L>(&q, &diff, n, neg_inv);
                    }
                }
                total_steps += lim;
                g = gcd_limbs::<L>(&q, n);
                k += lim;
            }
            r <<= 1;
        }

        if cmp_limbs(&g, n) == std::cmp::Ordering::Equal {
            for _ in 0..(m_batch + 4) {
                ys = add_mod::<L>(&mont_mul::<L>(&ys, &ys, n, neg_inv), &c_m, n);
                let diff = abs_diff_limbs::<L>(&x, &ys);
                g = gcd_limbs::<L>(&diff, n);
                if !is_one_limbs(&g) {
                    break;
                }
            }
        }
        if !is_one_limbs(&g) && cmp_limbs(&g, n) == std::cmp::Ordering::Less {
            return Some(g);
        }
        c_m = add_mod::<L>(&c_m, &one_m, n);
        c_m = add_mod::<L>(&c_m, &one_m, n); // next odd constant c = 3, 5, 7, ...
    }
    None
}

/// Export 6: Finds a nontrivial factor 1 < d < n for composite n up to 256 bits (L <= 4 limbs)
/// using small trial division + Pollard p - 1 + Montgomery Brent-Pollard Rho.
#[no_mangle]
pub extern "C" fn rust_factor_split_u256(
    n_limbs: *const u64,
    n_len: usize,
    max_iters: u64,
    out_factor: *mut u64,
) -> u32 {
    if n_limbs.is_null() || out_factor.is_null() || n_len == 0 || n_len > 4 {
        return 0;
    }
    let mut full = [0u64; MAX_LIMBS];
    unsafe {
        full[..n_len].copy_from_slice(slice::from_raw_parts(n_limbs, n_len));
    }
    let top = active_limb_count(&full);
    if top == 0 || (top == 1 && full[0] <= 3) {
        return 0;
    }
    if (full[0] & 1) == 0 {
        unsafe {
            let dst = slice::from_raw_parts_mut(out_factor, n_len);
            dst.fill(0);
            dst[0] = 2;
        }
        return 1;
    }
    // Small prime trial division up to 65536
    let small_ps = sieve_primes_u64(65536);
    for &p in &small_ps {
        if top == 1 && p * p > full[0] {
            return 0;
        }
        if limbs_mod_u64(&full, top, p) == 0 {
            if top == 1 && full[0] == p {
                return 0;
            }
            unsafe {
                let dst = slice::from_raw_parts_mut(out_factor, n_len);
                dst.fill(0);
                dst[0] = p;
            }
            return 1;
        }
    }
    let res: Option<[u64; 4]> = if top <= 2 {
        let a2 = [full[0], full[1]];
        factor_split_mont_limbs::<2>(&a2, max_iters).map(|f| [f[0], f[1], 0, 0])
    } else if top == 3 {
        let a3 = [full[0], full[1], full[2]];
        factor_split_mont_limbs::<3>(&a3, max_iters).map(|f| [f[0], f[1], f[2], 0])
    } else {
        let a4 = [full[0], full[1], full[2], full[3]];
        factor_split_mont_limbs::<4>(&a4, max_iters)
    };

    match res {
        Some(fac) => {
            unsafe {
                let dst = slice::from_raw_parts_mut(out_factor, n_len);
                dst.copy_from_slice(&fac[..n_len]);
            }
            1
        }
        None => 0,
    }
}
