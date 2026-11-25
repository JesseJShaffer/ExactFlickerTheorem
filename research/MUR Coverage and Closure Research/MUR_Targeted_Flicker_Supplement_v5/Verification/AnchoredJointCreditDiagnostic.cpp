// Finite diagnostic only. Build and run through AnchoredJointCreditDiagnostic.py.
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
constexpr std::array<u32, 4> CUTS{7, 19, 31, 97};
constexpr u32 MAX_M = 111546645 + 4096;
constexpr u32 LIMIT = 2 * MAX_M;

void require(bool p, const char* message) {
  if (!p) throw std::runtime_error(message);
}
bool unit12(u32 n) { const auto r = n % 12; return r == 1 || r == 5 || r == 7 || r == 11; }

struct Sieve {
  std::vector<u64> composite;
  std::vector<std::uint16_t> odd_lpf;
  std::vector<u32> small_primes;
  std::vector<int> prime_index;
  Sieve() : composite((LIMIT / 2 + 64) / 64), odd_lpf(LIMIT / 2 + 1) {
    const u32 root = static_cast<u32>(std::sqrt(LIMIT));
    prime_index.assign(root + 1, -1);
    std::vector<bool> small(root + 1, true);
    small[0] = small[1] = false;
    for (u32 p = 2; p <= root; ++p) {
      if (!small[p]) continue;
      prime_index[p] = static_cast<int>(small_primes.size());
      small_primes.push_back(p);
      for (u64 n = u64(p) * p; n <= root; n += p) small[n] = false;
    }
    require(root < 65536, "uint16 least-factor representation too narrow");
    for (u32 p : small_primes) {
      if (p == 2) continue;
      u64 n = u64(p) * p;
      for (; n <= LIMIT; n += 2 * p) {
        composite[(n / 2) / 64] |= u64(1) << ((n / 2) % 64);
        auto& lp = odd_lpf[n / 2];
        if (!lp) lp = static_cast<std::uint16_t>(p);
      }
    }
  }
  bool prime(u32 n) const {
    if (n < 2) return false;
    if (!(n & 1)) return n == 2;
    return !(composite[(n / 2) / 64] & (u64(1) << ((n / 2) % 64)));
  }
  u32 min_factor(u32 n) const {
    if (!(n & 1)) return 2;
    const auto lp = odd_lpf[n / 2];
    return lp ? lp : n;
  }
};

struct Row {
  u32 p = 0;
  u64 actual = 0, owned = 0, clock = 0, joint = 0, old_cap = 0, slots = 0;
  std::array<u64, 4> credit{}, refined{};
  std::vector<u32> reflected_lpf_histogram;
};
struct Point {
  u32 M = 0, anchor = 0, source_rows = 0;
  u64 supply = 0, winners = 0, actual = 0, old_cap = 0, owned = 0, slots = 0;
  u64 raw_joint = 0, joint_cap = 0;
  std::array<u64, 4> credit{}, refined{};
  u32 first_strict_cutoff = 0, previous_prime_cutoff = 0, full_horizon = 0, full_horizon_last_prime = 0;
  u64 cap_at_previous = 0, cap_at_first_strict = 0, full_horizon_cap = 0;
  std::vector<Row> selected_rows;
  double seconds = 0;
};

Point measure(u32 M, u32 anchor, const Sieve& sieve) {
  const auto start = std::chrono::steady_clock::now();
  const u32 E = 2 * M, U = M - 1;
  Point out; out.M = M; out.anchor = anchor;
  require(M >= 4 && !sieve.prime(M) && !sieve.prime(E - 3), "not a native residual midpoint");
  require(E > anchor, "sample is inside its named anchor");
  const u32 root = static_cast<u32>(std::sqrt(U));
  std::vector<Row> rows(root + 1);
  for (u32 p : sieve.small_primes) {
    if (u64(p) * p > U) break;
    if (E % p == 0) continue;
    Row& row = rows[p]; row.p = p;
    row.reflected_lpf_histogram.assign(sieve.small_primes.size(), 0);
    row.slots = U / p + 1 - p;
    if (p >= 5) for (u32 r : {1U, 5U, 7U, 11U}) {
      if (!unit12((E % 12 + 12 - (p % 12) * r % 12) % 12)) continue;
      const u32 first = p + (r + 12 - p % 12) % 12;
      if (first <= U / p) row.clock += (U / p - first) / 12 + 1;
    }
  }
  // Every upper prime g in the chosen bank corresponds to exactly one odd n=E-g.
  for (u32 n = 3; n <= U; n += 2) {
    const u32 g = E - n;
    const bool donor_prime = sieve.prime(g);
    if (donor_prime) ++out.supply;
    const u32 p = sieve.odd_lpf[n / 2];
    if (!p) { if (donor_prime) ++out.winners; continue; }
    if (E % p == 0) {
      require(!donor_prime, "target-dividing composite owner reached a prime donor");
      continue;
    }
    Row& row = rows[p];
    require(row.p == p && u64(p) * p <= n && n % p == 0, "least-owner row mismatch");
    ++row.owned;
    if (donor_prime) ++row.actual;
    const u32 k = n / p;
    const bool joint = p < 5 || (unit12(k) && unit12(g));
    require(!donor_prime || joint, "actual aligned donor escaped the joint filter");
    if (!joint) continue;
    ++row.joint;
    // For Q={primes<=z}, the first proper strike is exactly the reflected LPF.
    // Store each physical address once; source overlaps never add extra credit.
    const u32 first_strike = sieve.odd_lpf[g / 2];
    require(bool(first_strike) == !donor_prime, "reflected LPF/prime-bitset disagreement");
    if (first_strike) {
      require(u64(first_strike) * first_strike <= g && g % first_strike == 0,
              "reflected LPF failed the proper square-onset guard");
      const int qi = sieve.prime_index[first_strike];
      require(qi >= 0, "reflected owner is not a prime source");
      ++row.reflected_lpf_histogram[qi];
      for (std::size_t i = 0; i < CUTS.size(); ++i)
        if (first_strike <= CUTS[i]) ++row.credit[i];
    }
  }
  const std::array<u32, 12> retain{3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 97, 101};
  u32 largest_owner = 0;
  for (auto& row : rows) {
    if (!row.p) continue;
    ++out.source_rows; largest_owner = row.p;
    row.old_cap = row.p < 5 ? row.actual : std::min(row.owned, row.clock);
    const auto joint_cap = std::min(row.old_cap, row.joint);
    require(row.actual <= joint_cap && joint_cap <= row.old_cap &&
            row.old_cap <= row.owned && row.owned <= row.slots, "row cap chain failed");
    require(row.p < 5 || row.joint <= row.clock, "joint count exceeded exact clock");
    for (std::size_t i = 0; i < CUTS.size(); ++i) {
      require(row.credit[i] <= row.joint - row.actual, "credit exceeds rejected joint addresses");
      row.refined[i] = std::min(row.old_cap, row.joint - row.credit[i]);
      require(row.actual <= row.refined[i] && row.refined[i] <= joint_cap, "refined bound failed");
      require(i == 0 || (row.credit[i-1] <= row.credit[i] &&
                        row.refined[i] <= row.refined[i-1]), "source monotonicity failed");
      require(row.p != 3 || row.refined[i] == row.actual, "source-three exact cap was weakened");
      out.credit[i] += row.credit[i]; out.refined[i] += row.refined[i];
    }
    out.actual += row.actual; out.owned += row.owned; out.slots += row.slots;
    out.old_cap += row.old_cap; out.raw_joint += row.joint; out.joint_cap += joint_cap;
    if (std::find(retain.begin(), retain.end(), row.p) != retain.end()) out.selected_rows.push_back(row);
  }
  if (largest_owner && (out.selected_rows.empty() || out.selected_rows.back().p != largest_owner))
    out.selected_rows.push_back(rows[largest_owner]);
  require(out.winners + out.actual == out.supply, "exact upper-raster ledger failed");
  // Sweep prime cutoffs once using per-owner histograms, including each low-row minimum.
  out.full_horizon = static_cast<u32>(std::sqrt(E - 3));
  while (u64(out.full_horizon + 1) * (out.full_horizon + 1) <= E - 3) ++out.full_horizon;
  while (u64(out.full_horizon) * out.full_horizon > E - 3) --out.full_horizon;
  std::vector<u64> accumulated(rows.size());
  u64 cap = out.joint_cap;
  u32 previous_q = 0;
  if (cap < out.supply) { out.cap_at_first_strict = cap; out.cap_at_previous = cap; }
  for (std::size_t qi = 0; qi < sieve.small_primes.size(); ++qi) {
    const u32 q = sieve.small_primes[qi];
    if (q > out.full_horizon) break;
    const u64 previous_cap = cap;
    for (const auto& row : rows) if (row.p) {
      const u64 before = std::min(row.old_cap, row.joint - accumulated[row.p]);
      accumulated[row.p] += row.reflected_lpf_histogram[qi];
      require(accumulated[row.p] <= row.joint - row.actual, "adaptive credit overcount");
      const u64 after = std::min(row.old_cap, row.joint - accumulated[row.p]);
      require(after <= before && row.actual <= after, "adaptive row monotonicity or bound failed");
      cap -= before - after;
    }
    require(cap <= previous_cap, "adaptive total cap increased");
    if (!out.first_strict_cutoff && out.joint_cap >= out.supply && cap < out.supply) {
      out.first_strict_cutoff = q; out.previous_prime_cutoff = previous_q;
      out.cap_at_previous = previous_cap; out.cap_at_first_strict = cap;
    }
    previous_q = q;
  }
  out.full_horizon_last_prime = previous_q;
  out.full_horizon_cap = cap;
  require(cap == out.actual, "full reflected horizon did not recover exact actual losses");
  require(!out.winners || out.joint_cap < out.supply || out.first_strict_cutoff,
          "positive observed winners failed to give a finite adaptive cutoff");
  out.seconds = std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
  return out;
}

template<class T, std::size_t N> void array_json(const std::array<T, N>& xs) {
  std::cout << '[';
  for (std::size_t i = 0; i < N; ++i) { if (i) std::cout << ','; std::cout << xs[i]; }
  std::cout << ']';
}
void point_json(const Point& x, const Sieve& sieve) {
  std::cout << "{\"M\":" << x.M << ",\"E\":" << 2*x.M << ",\"anchor_E\":" << x.anchor
    << ",\"target_distance_past_anchor\":" << 2*x.M-x.anchor
    << ",\"native_residual\":true,\"M_min_factor\":" << sieve.min_factor(x.M)
    << ",\"two_M_minus_three_min_factor\":" << sieve.min_factor(2*x.M-3)
    << ",\"even_family_mod12\":" << (2*x.M)%12 << ",\"supply\":" << x.supply
    << ",\"winners\":" << x.winners << ",\"actual_losses\":" << x.actual
    << ",\"source_rows\":" << x.source_rows << ",\"old_B\":" << x.old_cap
    << ",\"ambient_owner_sum\":" << x.owned << ",\"unrestricted_sum\":" << x.slots
    << ",\"raw_joint_mass\":" << x.raw_joint << ",\"joint_cap_retaining_exact_low_row\":" << x.joint_cap
    << ",\"credit_union_sums_by_qcut\":"; array_json(x.credit);
  std::cout << ",\"refined_caps_by_qcut\":"; array_json(x.refined);
  std::array<std::int64_t, 4> margins{};
  for (std::size_t i=0; i<4; ++i) margins[i]=std::int64_t(x.supply)-std::int64_t(x.refined[i]);
  std::cout << ",\"supply_minus_refined_cap_by_qcut\":"; array_json(margins);
  std::cout << ",\"adaptive\":{\"first_strict_prime_cutoff\":" << x.first_strict_cutoff
    << ",\"previous_prime_cutoff\":" << x.previous_prime_cutoff
    << ",\"cap_at_previous_prime\":" << x.cap_at_previous
    << ",\"cap_at_first_strict_prime\":" << x.cap_at_first_strict
    << ",\"strict_margin_at_first_cutoff\":" << std::int64_t(x.supply)-std::int64_t(x.cap_at_first_strict)
    << ",\"z_over_sqrt_M\":" << x.first_strict_cutoff/std::sqrt(double(x.M))
    << ",\"sqrt_M_over_z\":" << (x.first_strict_cutoff ? std::sqrt(double(x.M))/x.first_strict_cutoff : 0)
    << ",\"full_reflected_horizon_floor_sqrt_Eminus3\":" << x.full_horizon
    << ",\"full_horizon_last_prime\":" << x.full_horizon_last_prime
    << ",\"full_horizon_cap\":" << x.full_horizon_cap
    << ",\"full_horizon_cap_equals_actual_loss\":true}"
    << ",\"seconds\":" << x.seconds << ",\"selected_rows\":[";
  bool comma = false;
  for (const auto& row : x.selected_rows) {
    if (comma) std::cout << ',';
    comma = true;
    std::cout << "{\"p\":" << row.p << ",\"A\":" << row.actual << ",\"O\":" << row.owned
      << ",\"C\":"; if (row.p < 5) std::cout << "null"; else std::cout << row.clock;
    std::cout << ",\"J\":" << row.joint << ",\"old_b\":" << row.old_cap
      << ",\"unrestricted\":" << row.slots << ",\"credit_union_by_qcut\":"; array_json(row.credit);
    std::cout << ",\"refined_by_qcut\":"; array_json(row.refined); std::cout << '}';
  }
  std::cout << "]}";
}

void wave_json(u32 W, const Sieve& sieve) {
  constexpr u32 stop = 1000000;
  u32 P = 3, firstP = 0, firstQ = 0;
  for (u32 Q=5; Q<stop; Q+=2) if (sieve.prime(Q)) {
    if (Q-P >= W) { firstP=P; firstQ=Q; break; }
    P=Q;
  }
  u32 found = 0;
  for (u32 q=1; u64(q+1)*W<=stop; ++q) {
    bool any = false;
    for (u32 n=q*W; n<(q+1)*W; ++n) if (sieve.prime(n)) { any=true; break; }
    if (!any) { found=q; break; }
  }
  require(found && firstP, "no requested small-wave event found below cutoff");
  const u32 lo=found*W, hi=(found+1)*W;
  P=lo-1; while (!sieve.prime(P)) --P;
  u32 Q=hi; while (!sieve.prime(Q)) ++Q;
  for (u32 n=lo; n<hi; ++n) require(!sieve.prime(n), "whole-wave test failed");
  const u32 need=2*W-P%W, firstNeed=2*W-firstP%W;
  require(lo>=2 && found>=1 && P<lo && hi<=Q && need<=Q-P, "aligned open-gap criterion failed");
  std::cout << "{\"W\":" << W << ",\"first_ordinary_threshold_gap\":{\"P\":" << firstP
    << ",\"Q\":" << firstQ << ",\"endpoint_width\":" << firstQ-firstP
    << ",\"alignment_threshold_2W_minus_PmodW\":" << firstNeed
    << ",\"contains_complete_wave\":" << (firstNeed<=firstQ-firstP ? "true":"false")
    << "},\"first_complete_blocked_wave\":{\"q\":" << found << ",\"lo_inclusive\":" << lo
    << ",\"hi_exclusive\":" << hi << ",\"prime_count\":0,\"previous_prime_P\":" << P
    << ",\"next_prime_Q\":" << Q << ",\"endpoint_gap_width\":" << Q-P
    << ",\"alignment_threshold_2W_minus_PmodW\":" << need
    << ",\"all_earlier_q_from_one_have_prime\":true}}";
}

int main() {
  try {
    const auto start=std::chrono::steady_clock::now();
    std::cerr << "Building odd composite bitset and full odd least-factor table; one core.\n";
    const Sieve sieve;
    const double sieve_seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
    std::cerr << "Sieve complete after " << sieve_seconds << " seconds.\n";
    std::vector<Point> results;
    for (u32 anchor : {4194304U, 223093290U}) {
      u32 found=0;
      for (u32 M=anchor/2+1; M<=MAX_M && found<2; ++M)
        if (!sieve.prime(M) && !sieve.prime(2*M-3)) {
          results.push_back(measure(M,anchor,sieve)); ++found;
          std::cerr << "Measured residual M=" << M << " in " << results.back().seconds << " seconds.\n";
        }
      require(found==2, "insufficient residual midpoints inside bounded selection range");
    }
    rusage use{}; getrusage(RUSAGE_SELF,&use);
    std::cout << "{\"qCuts\":"; array_json(CUTS);
    std::cout << ",\"resources\":{\"algorithm_threads\":1,\"upper_sieve_limit\":" << LIMIT
      << ",\"odd_lpf_limit\":" << LIMIT << ",\"table_bytes\":"
      << sieve.composite.size()*sizeof(u64)+sieve.odd_lpf.size()*sizeof(std::uint16_t)
      << ",\"peak_rss_KiB\":" << use.ru_maxrss << ",\"sieve_seconds\":" << sieve_seconds
      << "},\"points\":[";
    for (std::size_t i=0;i<results.size();++i) { if (i) std::cout << ','; point_json(results[i],sieve); }
    std::cout << "],\"full_wave_scan\":{\"upper_limit\":1000000,\"q_start\":1,\"results\":[";
    bool comma=false; for (u32 W:{6U,10U,30U}) { if(comma)std::cout<<',';comma=true;wave_json(W,sieve); }
    std::cout << "]},\"checks\":{\"all_residual_predicates\":true,\"exact_ledgers\":true,"
      "\"row_and_cap_bounds\":true,\"proper_credit_union_bounds\":true,"
      "\"source_monotonicity\":true,\"source_three_cap_preserved\":true,"
      "\"adaptive_monotonicity\":true,\"full_horizon_equals_actual_loss\":true}}\n";
    return 0;
  } catch (const std::exception& e) { std::cerr << e.what() << '\n'; return 1; }
}
