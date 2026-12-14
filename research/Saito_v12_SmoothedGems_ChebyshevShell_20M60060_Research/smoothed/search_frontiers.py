"""Optional exact-rational witness finder. The release checker has no solver dependency.

Usage: python -B search_frontiers.py N Q WINDOW PRIME lower|upper 1|2
The last argument selects whole-unit rounding (1) or exact scaled error (2).
Requires libz3.so.4. A positive solver result writes a candidate rational vector
on standard output. frontier.py checks such vectors without using this library.
"""
import ctypes
import sys
import json
from fractions import Fraction as F
from math import prod, isqrt
from support import budgets, supported
lib = ctypes.CDLL('libz3.so.4')
P = ctypes.c_void_p
S = ctypes.c_char_p
I = ctypes.c_int

def fn(k, args, ret):
    f = getattr(lib, 'Z3_' + k)
    f.argtypes = args
    f.restype = ret
    return f

def z3solve(lines, sec=45):
    cfg = fn('mk_config', [], P)()
    fn('set_param_value', [P, S, S], None)(cfg, b'timeout', str(sec * 1000).encode())
    ctx = fn('mk_context', [P], P)(cfg)
    solver = fn('mk_solver_for_logic', [P, P], P)(ctx, fn('mk_string_symbol', [P, S], P)(ctx, b'QF_LRA'))
    fn('solver_inc_ref', [P, P], None)(ctx, solver)
    fn('solver_from_string', [P, P, S], None)(ctx, solver, '\n'.join(lines).encode())
    status = fn('solver_check', [P, P], I)(ctx, solver)
    out = {}
    if status == 1:
        m = fn('solver_get_model', [P, P], P)(ctx, solver)
        n = fn('model_get_num_consts', [P, P], ctypes.c_uint)(ctx, m)
        for i in range(n):
            decl = fn('model_get_const_decl', [P, P, ctypes.c_uint], P)(ctx, m, i)
            name = fn('get_symbol_string', [P, P], S)(ctx, fn('get_decl_name', [P, P], P)(ctx, decl)).decode()
            val = fn('model_get_const_interp', [P, P, P], P)(ctx, m, decl)
            out[name] = F(fn('get_numeral_string', [P, P], S)(ctx, val).decode())
    fn('del_context', [P], None)(ctx)
    return (status, out)

def add(xs):
    return '(+ ' + ' '.join(xs) + ' 0)'

def num(f):
    f = F(f)
    return f'(/ {f.numerator} {f.denominator})' if f.denominator != 1 else str(f.numerator)

def build(n, Q, name, z, side, bi=2, short=False):
    P, stats, den = budgets(n, Q, name)
    pr = [p for p in P if p <= z]
    small = [p for p in pr if p <= isqrt(Q)]
    big = [p for p in pr if p > isqrt(Q)]
    ns = 1 << len(small)
    mb = {p: 1 << i for i, p in enumerate(small)}
    defs = list(supported(pr, Q))
    sc = [(d, sum((mb[p] for p in fs if p in mb)), next((p for p in fs if p not in mb), 0)) for d, fs in defs]
    lines = []

    def var(k):
        lines.append(f'(declare-const {k} Real)')
        return k

    def check(x):
        lines.append(f'(assert {x})')
    if side == 'upper':
        used = [s for s in range(ns) if not short or s.bit_count() <= 2 or prod((q for i, q in enumerate(small) if s >> i & 1)) <= 3 * Q]
        us = {s: var('s' + str(s)) for s in used}
        vs = {p: {s: var(f'c{p}_{s}') for s in used} for p in big}
        for s in used:
            check(f'(>= {us[s]} 0)')
            for p in big:
                check(f'(and (>= {vs[p][s]} 0) (<= {vs[p][s]} {us[s]}))')
        check(f'(= {add(us.values())} 1)')
        check(f'(>= {add([vs[p][0] for p in big])} {us[0]})')
        for d, mask, p in sc:
            if d == 1:
                continue
            terms = add([us[s] if p == 0 else vs[p][s] for s in used if mask & s == mask])
            e = F(stats[d][bi], den)
            # Independently adjoining later primes must preserve every error box.
            for h in P:
                if h > z and d * h <= Q:
                    e = min(e, F(h * stats[h * d][bi], den))
            mn = F(1, d)
            check(f'(and (>= {terms} {num(mn - e)}) (<= {terms} {num(mn + e)}))')
    else:
        ls = {d: var('l' + str(d)) for d, _, _ in sc if d > 1}
        bs = {d: var('t' + str(d)) for d in ls if stats[d][bi]}
        terms = []
        for d, x in ls.items():
            terms.append(f'(* {stats[d][0]} {x})')
            if d in bs:
                t = bs[d]
                check(f'(and (>= {t} {x}) (>= {t} (- {x})))')
                terms.append(f'(* {-stats[d][bi]} {t})')
        check(f'(> (+ {den} {add(terms)}) 0)')
        for p in pr:
            check(f'(<= {ls[p]} -1)')
        for s in range(1, ns):
            terms = ['1']
            terms.extend((ls[d] for d, m, b in sc if d > 1 and (not b) and (s & m == m)))
            for p in big:
                gated = [ls[d] for d, m, b in sc if b == p and s & m == m]
                if len(gated) == 1:
                    continue
                u = var(f'h{p}_{s}')
                check(f'(and (>= {u} 0) (>= {u} {add(gated)}))')
                terms.append(u)
            check(f'(<= {add(terms)} 0)')
    return lines
if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('N', type=int)
    parser.add_argument('Q', type=int)
    parser.add_argument('window')
    parser.add_argument('prime', type=int)
    parser.add_argument('side', choices=('lower', 'upper'))
    parser.add_argument('budget', nargs='?', type=int, choices=(1, 2), default=2)
    args = parser.parse_args()
    lines = build(args.N, args.Q, args.window, args.prime, args.side, args.budget)
    status, values = z3solve(lines)
    print(json.dumps({'status': status, 'vector': {k: str(v) for k, v in values.items() if v}}, sort_keys=True))
