// fiveiber_gap_ray_avx2.rs
// Compile on S1-Dextop (Ryzen 5 3600 znver2):
//   rustc -O -C opt-level=3 -C target-cpu=znver2 --crate-type cdylib \
//     fiveiber_gap_ray_avx2.rs -o libfiveiber_gap_ray_avx2.so

#[cfg(target_arch = "x86_64")]
use std::arch::x86_64::*;
use std::slice;
use std::thread;

const TILE_TRIALS: usize = 8192;
const WORDS_PER_TILE: usize = TILE_TRIALS / 64; // 128 u64s = 1 KiB per offset

const SMALL_ODD_PROD_A: u64 = 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47;
const SMALL_ODD_PROD_B: u64 = 53 * 59 * 61 * 67 * 71 * 73 * 79 * 83 * 89 * 97;

#[derive(Clone, Copy)]
struct PrimeRay {
    q: u32,
    neg_inv: u32,
    j_base: u32,
    recip: u64, // floor(2^64 / q) for exact 0-div Barrett reduction on val < 2^63
}

#[derive(Clone, Copy)]
struct GapHit {
    delta: i64,
    trial_idx: u64,
    left_u: i64,
    right_u: i64,
}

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
fn limbs_mod_u64(limbs: &[u64; 8], q: u64) -> u64 {
    let q128 = q as u128;
    let mut rem: u128 = 0;
    for &w in limbs.iter().rev() {
        rem = ((rem << 64) | (w as u128)) % q128;
    }
    rem as u64
}

#[inline(always)]
fn mod_inv_u64(a: u64, m: u64) -> u64 {
    let mut t: i64 = 0;
    let mut new_t: i64 = 1;
    let mut r: i64 = m as i64;
    let mut new_r: i64 = a as i64;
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
    let r = val - q_est * q64;
    if r >= q64 { r - q64 } else { r }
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
    if (carry as u128) >= borrow { diff } else { sh }
}

#[inline(always)]
fn mont_mul<const L: usize>(
    a: &[u64; L],
    b: &[u64; L],
    n: &[u64; L],
    neg_inv: u64,
) -> [u64; L] {
    let mut t = [0u64; 10]; // L <= 8 strictly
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

#[inline]
fn is_fermat_base2_limbs<const L: usize>(n: &[u64; L]) -> bool {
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

    let mut e = *n;
    e[0] -= 1; // n is odd > 3

    let n_bits = (top_w - 1) * 64 + (64 - n[top_w - 1].leading_zeros() as usize);
    let mut one_mont = [0u64; L];
    let start_bit = n_bits - 1;
    one_mont[start_bit >> 6] = 1u64 << (start_bit & 63);
    let doublings = (64 * L) - start_bit;
    for _ in 0..doublings {
        one_mont = shift_left1_mod::<L>(&one_mont, n);
    }

    let neg_inv = neg_inv_mod_2pow64(n[0]);
    let mut e_top = top_w;
    while e_top > 0 && e[e_top - 1] == 0 {
        e_top -= 1;
    }
    let e_bits = (e_top - 1) * 64 + (64 - e[e_top - 1].leading_zeros() as usize);

    // Top bit (e_bits - 1) is 1, so initial accumulator represents 2 in Montgomery form
    let mut acc = shift_left1_mod::<L>(&one_mont, n);
    for bit_idx in (0..(e_bits - 1)).rev() {
        acc = mont_mul::<L>(&acc, &acc, n, neg_inv);
        if ((e[bit_idx >> 6] >> (bit_idx & 63)) & 1) != 0 {
            acc = shift_left1_mod::<L>(&acc, n);
        }
    }
    acc == one_mont
}

#[inline(always)]
fn is_fermat_base2_512(cand: &[u64; 8]) -> bool {
    if (cand[4] | cand[5] | cand[6] | cand[7]) == 0 {
        let c4 = [cand[0], cand[1], cand[2], cand[3]];
        is_fermat_base2_limbs::<4>(&c4)
    } else {
        is_fermat_base2_limbs::<8>(cand)
    }
}

#[inline(always)]
fn compute_x_plus_u(base_x0: &[u64; 8], step_mw: &[u64; 8], t: u64, u: i64) -> [u64; 8] {
    let mut out = [0u64; 8];
    let t128 = t as u128;
    let mut carry: u128 = 0;
    for i in 0..8 {
        let v = (base_x0[i] as u128) + (step_mw[i] as u128) * t128 + carry;
        out[i] = v as u64;
        carry = v >> 64;
    }
    if u >= 0 {
        let mut c: u128 = u as u128;
        for i in 0..8 {
            if c == 0 {
                break;
            }
            let s = (out[i] as u128) + c;
            out[i] = s as u64;
            c = s >> 64;
        }
    } else {
        let mut b: u128 = (-u) as u128;
        for i in 0..8 {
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
fn passes_small_odd_wheel(cand: &[u64; 8]) -> bool {
    let r_a = limbs_mod_u64(cand, SMALL_ODD_PROD_A);
    if gcd_u64(r_a, SMALL_ODD_PROD_A) != 1 {
        return false;
    }
    let r_b = limbs_mod_u64(cand, SMALL_ODD_PROD_B);
    gcd_u64(r_b, SMALL_ODD_PROD_B) == 1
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

fn scan_worker_range(
    base_x0: [u64; 8],
    step_mw: [u64; 8],
    t_begin: u64,
    t_count: u64,
    left_off: &[i32],
    right_off: &[i32],
    primes: &[u32],
    top_k: usize,
) -> Vec<GapHit> {
    if t_count == 0 || top_k == 0 {
        return Vec::new();
    }
    let thread_x0 = compute_x_plus_u(&base_x0, &step_mw, t_begin, 0);

    // Precompute division-free Barrett ray constants once per worker thread
    let mut rays = Vec::with_capacity(primes.len());
    for &q in primes {
        let q64 = q as u64;
        let mw_mod = limbs_mod_u64(&step_mw, q64);
        if mw_mod == 0 {
            continue;
        }
        let kw_mod = limbs_mod_u64(&thread_x0, q64);
        let inv_mw = mod_inv_u64(mw_mod, q64);
        let j_base = ((((q64 - kw_mod) % q64) * inv_mw) % q64) as u32;
        let neg_inv = ((q64 - inv_mw) % q64) as u32;
        let recip = ((1u128 << 64) / (q64 as u128)) as u64;
        rays.push(PrimeRay {
            q,
            neg_inv,
            j_base,
            recip,
        });
    }

    let n_left = left_off.len();
    let n_right = right_off.len();
    let n_all = n_left + n_right;
    let mut all_off = Vec::with_capacity(n_all);
    all_off.extend_from_slice(left_off);
    all_off.extend_from_slice(right_off);

    let mut bit_buf = vec![0u64; n_all * WORDS_PER_TILE];
    let mut tile_shifts = vec![0u32; rays.len()];
    let mut col_l = vec![0u64; n_left];
    let mut col_r = vec![0u64; n_right];

    let l_edge: i64 = left_off.last().map(|&v| (v as i64) - 2).unwrap_or(-1);
    let r_edge: i64 = right_off.last().map(|&v| (v as i64) + 2).unwrap_or(1);

    let mut best_hits: Vec<GapHit> = Vec::with_capacity(top_k * 2 + 2);
    let mut min_delta_gate: i64 = 0;

    let mut tile_off: u64 = 0;
    while tile_off < t_count {
        let tile_len = ((t_count - tile_off) as usize).min(TILE_TRIALS);
        let active_words = (tile_len + 63) / 64;

        // 1. Update per-prime phase shift for current tile_off
        for (idx, pr) in rays.iter().enumerate() {
            let q64 = pr.q as u64;
            let rem = fast_rem_u64(tile_off, q64, pr.recip);
            let jb = pr.j_base as u64;
            tile_shifts[idx] = if jb >= rem {
                (jb - rem) as u32
            } else {
                (q64 - (rem - jb)) as u32
            };
        }

        // 2. L1d-pinned ray casting per offset row
        for (o_idx, &u32_off) in all_off.iter().enumerate() {
            let row = &mut bit_buf[o_idx * WORDS_PER_TILE..(o_idx + 1) * WORDS_PER_TILE];
            zero_u64_fast(&mut row[..active_words]);
            let u_i64 = u32_off as i64;
            let u_abs = u_i64.unsigned_abs();

            for (p_idx, pr) in rays.iter().enumerate() {
                let q64 = pr.q as u64;
                let u_rem = if u_abs < q64 {
                    if u_i64 >= 0 { u_abs } else { q64 - u_abs }
                } else {
                    u_i64.rem_euclid(q64 as i64) as u64
                };
                let val = (tile_shifts[p_idx] as u64) + u_rem * (pr.neg_inv as u64);
                let mut j = fast_rem_u64(val, q64, pr.recip) as usize;
                let step = q64 as usize;
                while j < tile_len {
                    unsafe {
                        let w_ptr = row.get_unchecked_mut(j >> 6);
                        *w_ptr |= 1u64 << (j & 63);
                    }
                    j += step;
                }
            }
        }

        // 3. Word-grouped L1d outward Montgomery Fermat endpoint scan
        for w in 0..active_words {
            for k in 0..n_left {
                col_l[k] = bit_buf[k * WORDS_PER_TILE + w];
            }
            for k in 0..n_right {
                col_r[k] = bit_buf[(n_left + k) * WORDS_PER_TILE + w];
            }

            let bits_in_word = if w + 1 == active_words && (tile_len & 63) != 0 {
                tile_len & 63
            } else {
                64
            };

            for b in 0..bits_in_word {
                let mask = 1u64 << b;
                let local_t = tile_off + ((w * 64 + b) as u64);
                let global_t = t_begin + local_t;

                // Walk left outward
                let mut found_l: Option<i64> = None;
                for k in 0..n_left {
                    if (col_l[k] & mask) == 0 {
                        let u_l = left_off[k] as i64;
                        let cand = compute_x_plus_u(&thread_x0, &step_mw, local_t, u_l);
                        if is_fermat_base2_512(&cand) {
                            found_l = Some(u_l);
                            break;
                        }
                    }
                }
                if found_l.is_none() {
                    let mut u_l = if (l_edge & 1) != 0 { l_edge } else { l_edge - 1 };
                    for _ in 0..4096 {
                        let cand = compute_x_plus_u(&thread_x0, &step_mw, local_t, u_l);
                        if passes_small_odd_wheel(&cand) && is_fermat_base2_512(&cand) {
                            found_l = Some(u_l);
                            break;
                        }
                        u_l -= 2;
                    }
                }
                let u_left = match found_l {
                    Some(v) => v,
                    None => continue,
                };

                // Walk right outward
                let mut found_r: Option<i64> = None;
                for k in 0..n_right {
                    if (col_r[k] & mask) == 0 {
                        let u_r = right_off[k] as i64;
                        let cand = compute_x_plus_u(&thread_x0, &step_mw, local_t, u_r);
                        if is_fermat_base2_512(&cand) {
                            found_r = Some(u_r);
                            break;
                        }
                    }
                }
                if found_r.is_none() {
                    let mut u_r = if (r_edge & 1) != 0 { r_edge } else { r_edge + 1 };
                    for _ in 0..4096 {
                        let cand = compute_x_plus_u(&thread_x0, &step_mw, local_t, u_r);
                        if passes_small_odd_wheel(&cand) && is_fermat_base2_512(&cand) {
                            found_r = Some(u_r);
                            break;
                        }
                        u_r += 2;
                    }
                }
                let u_right = match found_r {
                    Some(v) => v,
                    None => continue,
                };

                let delta = u_right - u_left;
                if delta > min_delta_gate {
                    best_hits.push(GapHit {
                        delta,
                        trial_idx: global_t,
                        left_u: u_left,
                        right_u: u_right,
                    });
                    if best_hits.len() >= top_k * 2 {
                        best_hits.sort_by(|a, b| b.delta.cmp(&a.delta));
                        best_hits.truncate(top_k);
                        min_delta_gate = best_hits.last().map(|h| h.delta).unwrap_or(0);
                    }
                }
            }
        }
        tile_off += tile_len as u64;
    }

    best_hits.sort_by(|a, b| b.delta.cmp(&a.delta));
    best_hits.truncate(top_k);
    best_hits
}

#[no_mangle]
pub extern "C" fn rust_hunt_sheared_gaps(
    base_x0_limbs: *const u64,
    step_mw_limbs: *const u64,
    total_trials: u64,
    left_offsets: *const i32,
    n_left: usize,
    right_offsets: *const i32,
    n_right: usize,
    sieve_primes: *const u32,
    n_primes: usize,
    workers: usize,
    top_k: usize,
    out_trials: *mut u64,
    out_deltas: *mut i64,
    out_left_u: *mut i64,
    out_right_u: *mut i64,
) -> usize {
    if base_x0_limbs.is_null()
        || step_mw_limbs.is_null()
        || out_trials.is_null()
        || out_deltas.is_null()
        || out_left_u.is_null()
        || out_right_u.is_null()
        || total_trials == 0
        || top_k == 0
    {
        return 0;
    }

    let mut base_x0 = [0u64; 8];
    let mut step_mw = [0u64; 8];
    unsafe {
        base_x0.copy_from_slice(slice::from_raw_parts(base_x0_limbs, 8));
        step_mw.copy_from_slice(slice::from_raw_parts(step_mw_limbs, 8));
    }
    let l_slice = if n_left > 0 && !left_offsets.is_null() {
        unsafe { slice::from_raw_parts(left_offsets, n_left) }
    } else {
        &[]
    };
    let r_slice = if n_right > 0 && !right_offsets.is_null() {
        unsafe { slice::from_raw_parts(right_offsets, n_right) }
    } else {
        &[]
    };
    let p_slice = if n_primes > 0 && !sieve_primes.is_null() {
        unsafe { slice::from_raw_parts(sieve_primes, n_primes) }
    } else {
        &[]
    };

    let n_threads = workers.max(1).min(total_trials as usize);
    let per_thread = (total_trials + (n_threads as u64) - 1) / (n_threads as u64);

    let mut all_hits: Vec<GapHit> = Vec::new();
    thread::scope(|s| {
        let mut handles = Vec::with_capacity(n_threads);
        for w_id in 0..n_threads {
            let t_start = (w_id as u64) * per_thread;
            if t_start >= total_trials {
                break;
            }
            let t_len = (total_trials - t_start).min(per_thread);
            handles.push(s.spawn(move || {
                scan_worker_range(
                    base_x0, step_mw, t_start, t_len, l_slice, r_slice, p_slice, top_k,
                )
            }));
        }
        for h in handles {
            if let Ok(mut sub) = h.join() {
                all_hits.append(&mut sub);
            }
        }
    });

    all_hits.sort_by(|a, b| b.delta.cmp(&a.delta).then_with(|| a.trial_idx.cmp(&b.trial_idx)));
    let written = all_hits.len().min(top_k);
    unsafe {
        let o_t = slice::from_raw_parts_mut(out_trials, written);
        let o_d = slice::from_raw_parts_mut(out_deltas, written);
        let o_l = slice::from_raw_parts_mut(out_left_u, written);
        let o_r = slice::from_raw_parts_mut(out_right_u, written);
        for (i, hit) in all_hits.iter().take(written).enumerate() {
            o_t[i] = hit.trial_idx;
            o_d[i] = hit.delta;
            o_l[i] = hit.left_u;
            o_r[i] = hit.right_u;
        }
    }
    written
}
