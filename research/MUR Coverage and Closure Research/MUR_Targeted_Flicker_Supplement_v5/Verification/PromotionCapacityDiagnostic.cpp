// Finite numerical diagnostic only. Run through PromotionCapacityDiagnostic.py.
// The frozen anchored diagnostic is read as a comparison and is never modified.
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <sys/resource.h>
#include <vector>

using u32 = std::uint32_t;
using u64 = std::uint64_t;

void require(bool condition, const char* message) {
  if (!condition) throw std::runtime_error(message);
}
bool unit12(u32 n) {
  const auto r = n % 12;
  return r == 1 || r == 5 || r == 7 || r == 11;
}
u32 isqrt(u32 n) {
  u32 r = static_cast<u32>(std::sqrt(n));
  while (u64(r + 1) * (r + 1) <= n) ++r;
  while (u64(r) * r > n) --r;
  return r;
}

struct Sieve {
  const u32 limit;
  std::vector<u64> composite;
  std::vector<std::uint16_t> odd_lpf;
  std::vector<u32> small_primes;

  explicit Sieve(u32 bound)
      : limit(bound), composite((bound / 2 + 64) / 64), odd_lpf(bound / 2 + 1) {
    const u32 root = isqrt(bound);
    require(root < 65536, "uint16 least-factor representation too narrow");
    std::vector<bool> small(root + 1, true);
    small[0] = small[1] = false;
    for (u32 p = 2; p <= root; ++p) {
      if (!small[p]) continue;
      small_primes.push_back(p);
      for (u64 n = u64(p) * p; n <= root; n += p) small[n] = false;
    }
    for (u32 p : small_primes) {
      if (p == 2) continue;
      for (u64 n = u64(p) * p; n <= bound; n += 2 * p) {
        composite[(n / 2) / 64] |= u64(1) << ((n / 2) % 64);
        auto& lp = odd_lpf[n / 2];
        if (!lp) lp = static_cast<std::uint16_t>(p);
      }
    }
  }
  bool prime(u32 n) const {
    require(n <= limit, "prime test exceeded sieve horizon");
    if (n < 2) return false;
    if (!(n & 1)) return n == 2;
    return !(composite[(n / 2) / 64] & (u64(1) << ((n / 2) % 64)));
  }
  u64 small_pi(u32 n) const {
    require(n <= isqrt(limit), "small prime prefix exceeded available catalog");
    return std::upper_bound(small_primes.begin(), small_primes.end(), n) - small_primes.begin();
  }
};

struct Row {
  u32 p = 0;
  u64 owned = 0, clock = 0, joint = 0, actual = 0, old_cap = 0;
  std::array<u64, 2> credit{}, refined{};
};

template<class T, std::size_t N> void array_json(const std::array<T, N>& xs) {
  std::cout << '[';
  for (std::size_t i = 0; i < N; ++i) {
    if (i) std::cout << ',';
    std::cout << xs[i];
  }
  std::cout << ']';
}

void measure(u32 M, u32 anchor, std::array<u32, 2> cuts, const Sieve& sieve) {
  const auto started = std::chrono::steady_clock::now();
  const u32 E = 2 * M, H = M - 1, root = isqrt(H);
  require(M >= 6 && !sieve.prime(M) && !sieve.prime(E - 3), "not a native residual midpoint");
  require(E > anchor, "sample is within its named anchor");
  require(cuts[0] < cuts[1] && sieve.prime(cuts[0]) && sieve.prime(cuts[1]), "invalid cutoffs");
  const auto next = std::upper_bound(sieve.small_primes.begin(), sieve.small_primes.end(), root);
  require(next != sieve.small_primes.begin() && next != sieve.small_primes.end(), "no adjacent final primes");
  const u32 q = *(next - 1), r = *next;
  require(u64(q) * q <= H && H < u64(r) * r && q >= 5, "final-source square stop failed");
  const bool resonant = E % q == 0;
  const u64 pi_upper = sieve.small_pi(H / q), pi_lower = sieve.small_pi(q - 1);
  const u64 raw_capacity = pi_upper - pi_lower, guarded_capacity = resonant ? 0 : raw_capacity;
  const bool square_only = H < u64(q) * r;

  std::vector<Row> rows(root + 1);
  for (u32 p : sieve.small_primes) {
    if (u64(p) * p > H) break;
    if (E % p == 0) continue;
    rows[p].p = p;
    if (p >= 5) for (u32 residue : {1U, 5U, 7U, 11U}) {
      if (!unit12((E % 12 + 12 - (p % 12) * residue % 12) % 12)) continue;
      const u32 first = p + (residue + 12 - p % 12) % 12;
      if (first <= H / p) rows[p].clock += (H / p - first) / 12 + 1;
    }
  }

  u64 supply = 0, winners = 0, candidates = 0, final_failures = 0;
  u64 prime_seed_candidates_below_q = 0;
  for (u32 n = 3; n <= H; n += 2) {
    const u32 g = E - n, p = sieve.odd_lpf[n / 2];
    const bool donor_prime = sieve.prime(g);
    // Direct candidate membership is checked independently of the row sums.
    if (donor_prime) {
      ++supply;
      if (!p) ++winners;
      if (!p || p >= q) {
        ++candidates;
        if (p) { ++final_failures; require(p == q, "unexpected later composite owner"); }
        else if (n < q) ++prime_seed_candidates_below_q;
      }
    }
    if (!p) continue;
    if (E % p == 0) {
      require(!donor_prime, "resonant owner reached prime donor");
      continue;
    }
    auto& row = rows[p];
    require(row.p == p && u64(p) * p <= n && n % p == 0, "physical owner mismatch");
    ++row.owned;
    if (donor_prime) ++row.actual;
    const u32 k = n / p;
    const bool joint = p < 5 || (unit12(k) && unit12(g));
    require(!donor_prime || joint, "prime-aligned address escaped joint carrier");
    if (!joint) continue;
    ++row.joint;
    // For Q={prime ell<=z}, one rejected physical address contributes once.
    // The first proper reflected strike determines membership in the union;
    // no sum of overlapping source strikes is substituted for that union.
    const u32 first_strike = sieve.odd_lpf[g / 2];
    require(bool(first_strike) == !donor_prime, "reflected primality/LPF disagreement");
    if (first_strike) {
      require(u64(first_strike) * first_strike <= g && g % first_strike == 0,
              "improper reflected credit strike");
      for (std::size_t i = 0; i < cuts.size(); ++i)
        if (first_strike <= cuts[i]) ++row.credit[i];
    }
  }

  u64 actual_losses = 0, earlier_losses = 0, earlier_rows = 0;
  std::array<u64, 2> full_cap{}, earlier_cap{}, full_credit{}, earlier_credit{};
  for (auto& row : rows) {
    if (!row.p) continue;
    row.old_cap = row.p < 5 ? row.actual : std::min(row.owned, row.clock);
    require(row.actual <= row.joint && row.joint <= row.owned, "joint/owner inclusion failed");
    require(row.p < 5 || row.joint <= row.clock, "joint/clock inclusion failed");
    actual_losses += row.actual;
    if (row.p < q) { earlier_losses += row.actual; ++earlier_rows; }
    for (std::size_t i = 0; i < cuts.size(); ++i) {
      require(row.credit[i] <= row.joint - row.actual, "union credits exceed actual rejects");
      row.refined[i] = std::min(row.old_cap, row.joint - row.credit[i]);
      require(row.actual <= row.refined[i] && row.refined[i] <= row.old_cap, "row minimum bound failed");
      require(row.p != 3 || row.refined[i] == row.actual, "exact source-three row weakened");
      full_cap[i] += row.refined[i]; full_credit[i] += row.credit[i];
      if (row.p < q) { earlier_cap[i] += row.refined[i]; earlier_credit[i] += row.credit[i]; }
    }
    require(row.credit[0] <= row.credit[1] && row.refined[1] <= row.refined[0], "cutoff monotonicity failed");
  }
  require(winners + actual_losses == supply, "full raster ledger failed");
  require(candidates + earlier_losses == supply, "candidate/earlier-owner ledger failed");
  require(candidates == winners + final_failures, "actual final-source partition failed");
  require(final_failures <= guarded_capacity, "actual failures exceeded guarded catalog");
  require(!square_only || raw_capacity == 1, "square-only prime catalog mismatch");

  std::cout << "{\"M\":" << M << ",\"E\":" << E << ",\"H\":" << H
    << ",\"anchor_E\":" << anchor << ",\"native_residual\":true,\"q\":" << q << ",\"r\":" << r
    << ",\"q_squared\":" << u64(q) * q << ",\"r_squared\":" << u64(r) * r
    << ",\"q_times_r\":" << u64(q) * r << ",\"floor_H_over_q\":" << H / q
    << ",\"pi_floor_H_over_q\":" << pi_upper << ",\"pi_q_minus_one\":" << pi_lower
    << ",\"raw_last_source_capacity\":" << raw_capacity
    << ",\"q_divides_E\":" << (resonant ? "true" : "false")
    << ",\"guarded_last_source_capacity\":" << guarded_capacity
    << ",\"square_only_H_lt_qr\":" << (square_only ? "true" : "false")
    << ",\"supply\":" << supply << ",\"winners\":" << winners
    << ",\"actual_losses\":" << actual_losses << ",\"actual_earlier_losses\":" << earlier_losses
    << ",\"actual_earlier_clear_candidates\":" << candidates
    << ",\"actual_final_source_failures\":" << final_failures
    << ",\"prime_seed_candidates_below_q\":" << prime_seed_candidates_below_q
    << ",\"earlier_owner_rows\":" << earlier_rows << ",\"final_source_catalog\":[";
  bool comma = false;
  u64 catalog_failures = 0;
  for (u32 k : sieve.small_primes) {
    if (k < q) continue;
    if (k > H / q) break;
    if (comma) std::cout << ',';
    comma = true;
    const u32 n = q * k, g = E - n;
    const bool gp = sieve.prime(g);
    catalog_failures += gp;
    std::cout << "{\"k\":" << k << ",\"n\":" << n << ",\"g\":" << g
      << ",\"g_prime\":" << (gp ? "true" : "false") << '}';
  }
  require(catalog_failures == final_failures, "catalog and direct failure counts differ");
  std::cout << "],\"cutoffs\":[";
  for (std::size_t i = 0; i < cuts.size(); ++i) {
    if (i) std::cout << ',';
    const auto combined = earlier_cap[i] + guarded_capacity;
    const auto floor = supply > earlier_cap[i] ? supply - earlier_cap[i] : 0;
    require(floor <= candidates, "computed candidate floor exceeded actual bank");
    std::cout << "{\"z\":" << cuts[i] << ",\"role\":\"" << (i ? "prior_first_success" : "predecessor")
      << "\",\"reproduced_full_credit_cap\":" << full_cap[i]
      << ",\"promotion_earlier_credit_cap\":" << earlier_cap[i]
      << ",\"refined_final_row\":" << full_cap[i] - earlier_cap[i]
      << ",\"guarded_combined_cap\":" << combined
      << ",\"supply_minus_guarded_cap\":" << std::int64_t(supply) - std::int64_t(combined)
      << ",\"candidate_lower_bound\":" << floor
      << ",\"strict_margin\":" << (combined < supply ? "true" : "false")
      << ",\"full_credit_union_sum\":" << full_credit[i]
      << ",\"earlier_credit_union_sum\":" << earlier_credit[i] << '}';
  }
  std::cout << "],\"rows\":[";
  comma = false;
  for (const auto& row : rows) {
    if (!row.p) continue;
    if (comma) std::cout << ',';
    comma = true;
    std::cout << "{\"p\":" << row.p << ",\"earlier\":" << (row.p < q ? "true" : "false")
      << ",\"O\":" << row.owned << ",\"C\":";
    if (row.p < 5) std::cout << "null"; else std::cout << row.clock;
    std::cout << ",\"J\":" << row.joint << ",\"A\":" << row.actual << ",\"old_b\":" << row.old_cap
      << ",\"credit_union\":"; array_json(row.credit);
    std::cout << ",\"refined\":"; array_json(row.refined);
    std::cout << '}';
  }
  std::cout << "],\"checks\":{\"direct_candidate_ledger\":true,\"final_failure_catalog\":true,"
    << "\"all_row_minima_preserved\":true,\"overlapping_credits_counted_once\":true,"
    << "\"prime_seeds_retained\":true,\"proper_square_guards\":true},\"seconds\":"
    << std::chrono::duration<double>(std::chrono::steady_clock::now() - started).count() << '}';
}

int main(int argc, char** argv) {
  try {
    require(argc == 17, "expected four M,anchor,previous-cut,first-cut argument groups");
    std::array<std::array<u32, 4>, 4> points{};
    u32 largest_M = 0;
    for (std::size_t i = 0; i < points.size(); ++i) {
      for (std::size_t j = 0; j < 4; ++j) points[i][j] = std::stoul(argv[1 + 4 * i + j]);
      largest_M = std::max(largest_M, points[i][0]);
    }
    const auto started = std::chrono::steady_clock::now();
    Sieve sieve(2 * largest_M);
    std::cout << "{\"points\":[";
    for (std::size_t i = 0; i < points.size(); ++i) {
      if (i) std::cout << ',';
      measure(points[i][0], points[i][1], {points[i][2], points[i][3]}, sieve);
    }
    rusage resources{};
    getrusage(RUSAGE_SELF, &resources);
    std::cout << "],\"resources\":{\"sieve_horizon\":" << sieve.limit
      << ",\"peak_rss_kib\":" << resources.ru_maxrss << ",\"cpp_elapsed_seconds\":"
      << std::chrono::duration<double>(std::chrono::steady_clock::now() - started).count()
      << "}}\n";
  } catch (const std::exception& error) {
    std::cerr << error.what() << '\n';
    return 1;
  }
}
