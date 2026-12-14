// Physical quotient-ray first-activation relaxation for first prime-gap starts.
// Build with c++ -O3 -std=c++17 ray_floor.cpp -o ray_floor.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using u64 = std::uint64_t;
static constexpr u64 inf = std::numeric_limits<u64>::max();

std::vector<u64> source_primes(u64 maximum) {
    std::vector<bool> prime(maximum + 1, true);
    prime[0] = prime[1] = false;
    for (u64 p = 2; p <= maximum/p; ++p)
        if (prime[p])
            for (u64 n = p*p; n <= maximum; n += p) prime[n] = false;
    std::vector<u64> result;
    for (u64 p = 2; p <= maximum; ++p) if (prime[p]) result.push_back(p);
    return result;
}

struct RayBank {
    u64 period, head, next_prime, bound;
    std::vector<u64> head_bank, units;
    std::vector<unsigned char> is_unit;
    std::vector<u64> first_wave;

    RayBank(const std::vector<u64>& bank, std::size_t size) {
        period = 1;
        for (std::size_t i = 0; i < size; ++i) period *= bank[i];
        head_bank.assign(bank.begin(), bank.begin() + size);
        head = head_bank.back();
        next_prime = bank.at(size);
        bound = next_prime*(period + next_prime - 1);
        is_unit.assign(period, 1);
        for (u64 p : head_bank)
            for (u64 r = 0; r < period; r += p) is_unit[r] = 0;
        for (u64 r = 1; r < period; r += 2)
            if (is_unit[r]) units.push_back(r);
        first_wave.assign(period, inf);
        // A unit-class composite has a factor q in (head,sqrt(bound)] and an
        // odd cofactor >=q. Duplicated products cannot change a minimum.
        for (u64 q : bank) {
            if (q <= head) continue;
            if (q > bound/q) break;
            for (u64 n = q*q; n <= bound; n += 2*q) {
                const u64 r = n%period;
                if (is_unit[r]) first_wave[r] = std::min(first_wave[r], n/period);
            }
        }
        for (u64 r : units) if (first_wave[r]==inf) throw std::logic_error("incomplete ray");
    }
};

struct Candidate {
    u64 x = inf, r = 0, t = 0, critical_offset = 0;
    bool head_exception = false;
    void include(u64 address, u64 residue, u64 wave, u64 offset, bool small) {
        if (address < x) {
            x = address; r = residue; t = wave;
            critical_offset = offset; head_exception = small;
        }
    }
};

void evaluate(const RayBank& b, u64 max_g) {
    const u64 w = b.period;
    std::vector<Candidate> ordinary(max_g+1), guarded(max_g+1);
    for (std::size_t j=0; j<b.head_bank.size(); ++j) {
        const u64 p=b.head_bank[j];
        const u64 following=j+1 < b.head_bank.size()? b.head_bank[j+1]:b.next_prime;
        const u64 g=following-p;
        if (g<=max_g) {
            ordinary[g].include(p,p%w,p/w,0,true);
            guarded[g].include(p,p%w,p/w,0,true);
        }
    }
    for (u64 r : b.units) {
        u64 minimum = r <= b.head ? 1 : 0;
        u64 critical = 0;
        u64 residue = r, carry = 0;
        // Even offsets enumerate all possible odd unit slots in the open interval.
        for (u64 g=2; g<=max_g; g+=2) {
            residue += 2;
            if (residue>=w) { residue-=w; ++carry; }
            if (!b.is_unit[residue]) continue;
            const u64 earliest = b.first_wave[residue];
            const u64 x = minimum*w+r;
            ordinary[g].include(x,r,minimum,critical,false);
            u64 t = minimum;
            // Each endpoint can equal at most one known composite onset.
            while (t==b.first_wave[r] || t+carry==earliest) ++t;
            guarded[g].include(t*w+r,r,t,critical,false);
            // Now the right endpoint becomes an interior slot for subsequent gaps.
            if (earliest > minimum + carry) {
                minimum = earliest - carry;
                critical = g;
            }
        }
    }
    for (u64 g=1;g<=max_g;++g) {
        if (g>1 && g%2) continue;
        const auto &a = ordinary.at(g), &c = guarded.at(g);
        if (a.x==inf || c.x==inf) throw std::logic_error("no admissible phase");
        std::cout<<g<<','<<w<<','<<a.x<<','<<c.x<<','<<c.r<<','<<c.t<<','<<c.critical_offset<<','<<c.head_exception<<'\n';
    }
}

int main(int argc,char** argv) {
    if(argc!=3) {std::cerr<<"Usage: ray_floor MAX_EVEN_G MAX_HEAD [2..19]\n";return 2;}
    const u64 max_g = std::stoull(argv[1]), head = std::stoull(argv[2]);
    if(max_g<2 || max_g%2 || max_g>10000 || head<3 || head>19) return 2;
    const auto primes = source_primes(20000); // sqrt(23*(19#+22)) < 15,000
    std::cout<<"g,W,interior_floor,endpoint_guarded_floor,r,t,critical_offset,head_exception\n";
    for (std::size_t i=2; primes[i-1]<=head; ++i)
        evaluate(RayBank(primes,i),max_g);
}
