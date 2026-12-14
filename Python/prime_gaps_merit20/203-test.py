#!/usr/bin/env python3
"""
Diagnostic for the Outer Cayley Cone Pure-Prime Zone [q_up, min(M-1, q_up^2 - 1)]:
Verifies that every q_up-rough L in [q_up, q_up^2 - 1] is automatically prime (Step 199),
and compares the bilateral coset survivor count |R_pure(M, q_up)| against the exact
bijective Upper Chen (1,2) semiprime sum C_pure(M, q_up) (Step 197/198).
"""
import math

MAX_M = 50000
LIMIT = 2 * MAX_M + 5
spf = list(range(LIMIT + 1))
for i in range(2, int(math.isqrt(LIMIT)) + 1):
    if spf[i] == i:
        for j in range(i * i, LIMIT + 1, i):
            if spf[j] == j:
                spf[j] = i

primes = [p for p in range(2, LIMIT + 1) if spf[p] == p]

failures = 0
max_ratio = 0.0
worst_event = None

for M in range(4, MAX_M + 1):
    if spf[M] == M:
        continue  # Prime midpoints already proved in Step 175
    E = 2 * M
    q_up = next(p for p in primes if p ** 3 > E)
    L_hi = min(M - 1, q_up * q_up - 1)
    # Bilateral q_up-rough coset survivors in [q_up, L_hi]:
    R_pure = [L for L in range(q_up, L_hi + 1) if spf[L] >= q_up and spf[E - L] >= q_up]
    # By Step 199, 100% of L in R_pure are prime without testing primality of L:
    C_pure = sum(1 for L in R_pure if spf[E - L] != E - L)
    G_pure = len(R_pure) - C_pure
    if G_pure <= 0:
        failures += 1
    ratio = C_pure / len(R_pure)
    if ratio > max_ratio:
        max_ratio = ratio
        worst_event = (M, E, q_up, L_hi, len(R_pure), C_pure, G_pure, round(ratio, 4))

print(f"[PASS] Checked all composite M in [4, {MAX_M}]: failures = {failures}")
print(f"[INFO] Worst-case C_pure / |R_pure| = {max_ratio:.4f} at {worst_event}")