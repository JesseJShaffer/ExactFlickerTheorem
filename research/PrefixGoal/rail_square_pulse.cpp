// Physical prime projection for the conductor-12 prefix on its 420-address wave.
#include <array>
#include <cstdint>
#include <vector>

namespace {
using Word = std::uint32_t;
constexpr Word wave = 420;
constexpr Word max_address = 1u << 30;
constexpr std::uint64_t scale = std::uint64_t{1} << 32;
constexpr std::array<Word, 4> head{2, 3, 5, 7};

struct Sources {
    std::array<Word, wave> head_owner{};
    std::vector<Word> squares, divisors, reciprocals;

    Sources() {
        // Freeze the head on wave zero. All four sources divide the anchor.
        for (Word slot = 0; slot < wave; ++slot) {
            for (Word p : head) {
                if (slot % p == 0) {
                    head_owner[slot] = p;
                    break;
                }
            }
        }
        std::vector<Word> alphabet;
        for (Word n = 2; n * n <= max_address; ++n) {
            bool clear = true;
            for (Word p : alphabet) {
                if (p * p > n) break;
                if (n / p != (n - 1) / p) {
                    clear = false;
                    break;
                }
            }
            if (!clear) continue;
            alphabet.push_back(n);
            if (n <= head.back()) continue;
            squares.push_back(n * n);
            divisors.push_back(n);
            reciprocals.push_back(static_cast<Word>((scale + n - 1) / n));
        }
    }

    bool pulse(Word n, std::size_t i) const {
        // floor(n * ceil(2^32/p) / 2^32) lies in {floor(n/p), floor(n/p)+1}.
        // At a hit it is exactly n/p. Otherwise p*u cannot equal n.
        // Even the larger possible product is <= n+p and fits a word here.
        const Word u = (std::uint64_t{n} * reciprocals[i]) >> 32;
        return divisors[i] * u == n;
    }

    bool tail_clear(Word n, std::size_t active) const {
        std::size_t i = 0;
        for (; i < active && i < 12; ++i)
            if (pulse(n, i)) return false;
        for (; i + 32 <= active; i += 32) {
            Word any_hit = 0;
            for (std::size_t j = i; j < i + 32; ++j)
                any_hit |= pulse(n, j);
            if (any_hit) return false;
        }
        for (; i < active; ++i)
            if (pulse(n, i)) return false;
        return true;
    }
};
}

// The Python caller clips [begin,end) to [2,2^30+1) and supplies end-begin words.
extern "C" std::size_t rail_prime_addresses(Word begin, Word end, Word* out) {
    static const Sources src;
    std::size_t active = 0, count = 0;
    for (Word t = begin / wave; t * wave < end; ++t) {
        const Word base = t * wave;
        const Word first = begin > base ? begin - base : 0;
        const Word stop = end - base < wave ? end - base : wave;
        for (Word slot = first; slot < stop; ++slot) {
            const Word n = base + slot;
            const Word p = src.head_owner[slot];
            if (p != 0 && p * p <= n) continue;
            while (active < src.squares.size() && src.squares[active] <= n) ++active;
            if (src.tail_clear(n, active)) out[count++] = n;
        }
    }
    return count;
}
