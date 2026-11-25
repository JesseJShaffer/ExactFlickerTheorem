// Finite grouped-veto interval arithmetic. No primality table beyond owner labels.
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <unordered_map>
#include <utility>
#include <vector>

using I = std::int64_t;
struct Raw { I lo, hi, period; std::vector<I> residues; };
struct Point { I M, E, H; std::vector<I> owners; };
static std::unordered_map<std::uint64_t, I> inverses;

I inverse(I a, I m) {
  assert(m > 1 && std::gcd(a, m) == 1);
  auto key = (static_cast<std::uint64_t>(a) << 32) | static_cast<std::uint64_t>(m);
  auto hit = inverses.find(key);
  if (hit != inverses.end()) return hit->second;
  I r0 = a, r1 = m, s0 = 1, s1 = 0;
  while (r1) {
    I q = r0 / r1;
    I r2 = r0 - q * r1; r0 = r1; r1 = r2;
    I s2 = s0 - q * s1; s0 = s1; s1 = s2;
  }
  I result = (s0 % m + m) % m;
  inverses.emplace(key, result);
  return result;
}

I mod(I a, I m) { return (a % m + m) % m; }
I floor_div(I a, I m) { return a >= 0 ? a / m : -((-a + m - 1) / m); }
I count_interval(I lo, I hi, I residue, I period) {
  return hi < lo ? 0 : floor_div(hi - residue, period) - floor_div(lo - 1 - residue, period);
}
bool unit12(I x) { I r = mod(x, 12); return r == 1 || r == 5 || r == 7 || r == 11; }

Raw raw_data(I E, I H, I p, I ell) {
  Raw result{p, ell * ell <= E ? std::min(H / p, (E - ell * ell) / p) : p - 1,
             12 * ell, {}};
  assert(E % p != 0);
  if (p == ell) return result;
  I phase = mod(E * inverse(p % ell, ell), ell);
  for (I r : {1, 5, 7, 11}) if (unit12(E - p * r)) {
    result.residues.push_back(r + 12 * mod((phase - r) * inverse(12, ell), ell));
  }
  return result;
}

Raw pair_data(I E, I H, I p, I ell, I t) {
  assert(t < ell);
  Raw raw = raw_data(E, H, p, ell);
  Raw result{raw.lo, raw.hi, raw.period * t, {}};
  if (t == p) return result;
  I phase = mod(E * inverse(p % t, t), t);
  I inv = inverse(raw.period, t);
  for (I r : raw.residues)
    result.residues.push_back(r + raw.period * mod((phase - r) * inv, t));
  return result;
}

I raw_multiple(const Raw& raw, I d) {
  if (raw.residues.empty() || raw.hi < raw.lo || d % 2 == 0 || d % 3 == 0) return 0;
  I g = std::gcd(raw.period, d), reduced = d / g;
  I inv = reduced > 1 ? inverse(raw.period / g, reduced) : 0;
  I total = 0;
  for (I r : raw.residues) if (r % g == 0) {
    I lifted = reduced > 1 ? r + raw.period * mod(-(r / g) * inv, reduced) : r;
    total += count_interval(raw.lo, raw.hi, lifted, raw.period * reduced);
  }
  return total;
}

std::vector<std::pair<I, I>> terms(const std::vector<I>& block) {
  std::vector<std::pair<I, I>> result{{1, 1}};
  for (I b : block) {
    auto n = result.size();
    for (std::size_t i = 0; i < n; ++i) result.emplace_back(result[i].first * b, -result[i].second);
  }
  return result;
}

I grouped_count(const Raw& raw, const std::vector<std::pair<I, I>>& block, I extra = 1) {
  I result = 0;
  for (const auto& [product, sign] : block) result += sign * raw_multiple(raw, product * extra);
  assert(result >= 0);
  return result;
}

void array(const std::vector<I>& values) {
  std::cout << '[';
  for (std::size_t i = 0; i < values.size(); ++i) { if (i) std::cout << ','; std::cout << values[i]; }
  std::cout << ']';
}

int main() {
  auto start = std::chrono::steady_clock::now();
  I count, bank_count, threshold;
  if (!(std::cin >> count >> bank_count >> threshold)) return 1;
  std::vector<I> bank(static_cast<std::size_t>(bank_count));
  for (I& v : bank) std::cin >> v;
  std::vector<Point> points;
  I horizon = 0;
  for (I i = 0; i < count; ++i) {
    Point p; I rows; std::cin >> p.M >> p.E >> p.H >> rows;
    for (I j = 0; j < rows; ++j) { I owner; std::cin >> owner; p.owners.push_back(owner); horizon = std::max(horizon, owner); }
    points.push_back(std::move(p));
  }
  std::vector<bool> is_prime(static_cast<std::size_t>(horizon + 1), true);
  is_prime[0] = is_prime[1] = false;
  for (I p = 2; p * p <= horizon; ++p) if (is_prime[static_cast<std::size_t>(p)])
    for (I n = p * p; n <= horizon; n += p) is_prime[static_cast<std::size_t>(n)] = false;
  std::vector<I> primes;
  for (I p = 2; p <= horizon; ++p) if (is_prime[static_cast<std::size_t>(p)]) primes.push_back(p);
  std::cout << "{\"points\":[";
  for (std::size_t pi = 0; pi < points.size(); ++pi) {
    const auto& point = points[pi];
    if (pi) std::cout << ',';
    std::cout << "{\"M\":" << point.M << ",\"rows\":[";
    for (std::size_t ri = 0; ri < point.owners.size(); ++ri) {
      I p = point.owners[ri];
      assert(is_prime[static_cast<std::size_t>(p)] && point.E % p != 0);
      std::vector<I> groups, remaining, lowers, pair_sums, firsts;
      std::vector<I> whole_block;
      for (I t : primes) if (5 <= t && t < p && t <= threshold) whole_block.push_back(t);
      auto pair_terms = terms(whole_block);
      for (std::size_t i = 0; i < bank.size(); ++i) {
        I ell = bank[i], g = 0, remaining_sum = 0, overlaps = 0;
        if (p >= 5) {
          std::vector<I> block;
          for (I t : whole_block) if (t != ell || point.E % ell == 0) block.push_back(t);
          auto block_terms = terms(block);
          Raw raw = raw_data(point.E, point.H, p, ell);
          g = grouped_count(raw, block_terms);
          if (g) for (I t : primes) {
            if (t >= p) break;
            if (t < 5 || t <= threshold || (t == ell && point.E % ell != 0)) continue;
            remaining_sum += grouped_count(raw, block_terms, t);
          }
          for (std::size_t j = 0; j < i; ++j)
            overlaps += grouped_count(pair_data(point.E, point.H, p, ell, bank[j]), pair_terms);
        }
        I lower = std::max<I>(0, g - remaining_sum);
        groups.push_back(g); remaining.push_back(remaining_sum); lowers.push_back(lower);
        pair_sums.push_back(overlaps); firsts.push_back(std::max<I>(0, lower - overlaps));
      }
      if (ri) std::cout << ',';
      std::cout << "{\"p\":" << p << ",\"grouped_raw\":"; array(groups);
      std::cout << ",\"remaining_veto_sum\":"; array(remaining);
      std::cout << ",\"lower\":"; array(lowers);
      std::cout << ",\"grouped_pair_sum\":"; array(pair_sums);
      std::cout << ",\"first_source_floor\":"; array(firsts);
      std::cout << '}';
    }
    std::cout << "]}";
    std::cerr << "Grouped CRT counts completed for M=" << point.M << '\n';
  }
  double seconds = std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
  std::cout << "],\"cpp_elapsed_seconds\":" << seconds << ",\"small_prime_horizon\":" << horizon
            << ",\"inverse_cache_entries\":" << inverses.size() << "}\n";
}
