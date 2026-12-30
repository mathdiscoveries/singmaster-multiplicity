"""Hermetic zero-float exact computation script for singmaster-multiplicity.

Independently re-verifies all computational certificates and exact tables cited
in the manuscript using arbitrary-precision integer and rational arithmetic:
1. All-g diagonal Runge exact polynomial reductions modulo q_w and shifted
   positivity in (g - 2, k - 5 g^3), plus norm + Taylor-shift emptiness
   certificates for 2 <= g <= 10.
2. All 370 carry-first Lucas + F_p[x]-GCD column exclusions (2 <= i <= 75,
   2 <= r <= 6; 92 kernel-verified pairs with p <= 500 and 278 remaining
   pairs with p > 500), checking primality, both Lucas residues, and F_p root
   absence.
3. Complete Z[sqrt(3)] Pell descent for C(x, 2) = C(z, 4) up to 10^100.
4. Exhaustive zero-float k >= 3 census to 10^16 (421,168 pairs) and k >= 5 box
   census to 10^30 (3,014,786 pairs across 5 <= k <= 51), discharging the atomic
   census hypothesis HighColCensus10Pow30 and checking all-t rigidity (I)-(III).
5. Lean 4 receipt, comparator, and axioms digest from inputs/lean/.
"""

# Standard Library
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
from typing import Dict, List, Set, Tuple

# First Party
from ouropen_emit import Emitter


def fib(idx: int) -> int:
    """Return Fibonacci number F_idx with F_0 = 0, F_1 = 1."""
    a, b = 0, 1
    for _ in range(idx):
        a, b = b, a + b
    return a


# ---------------------------------------------------------------------------
# Exact Z[x] polynomial arithmetic (low-to-high coefficients)
# ---------------------------------------------------------------------------


def poly_trim(poly: List[int]) -> List[int]:
    out = list(poly)
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_add(a: List[int], b: List[int]) -> List[int]:
    out = [0] * max(len(a), len(b))
    for i, v in enumerate(a):
        out[i] += v
    for i, v in enumerate(b):
        out[i] += v
    return poly_trim(out)


def poly_sub(a: List[int], b: List[int]) -> List[int]:
    return poly_add(a, [-v for v in b])


def poly_mul(a: List[int], b: List[int]) -> List[int]:
    if a == [0] or b == [0]:
        return [0]
    out = [0] * (len(a) + len(b) - 1)
    for i, va in enumerate(a):
        if va:
            for j, vb in enumerate(b):
                out[i + j] += va * vb
    return poly_trim(out)


def poly_eval(poly: List[int], x_val: int) -> int:
    acc = 0
    for coef in reversed(poly):
        acc = acc * x_val + coef
    return acc


def poly_taylor_shift(poly: List[int], shift: int) -> List[int]:
    res = [0]
    power = [1]
    step = [shift, 1]
    for coef in poly:
        if coef:
            res = poly_add(res, [coef * v for v in power])
        power = poly_mul(power, step)
    return poly_trim(res)


# ---------------------------------------------------------------------------
# Exact multivariate Z[x_0, ..., x_{d-1}] polynomial arithmetic (sparse dict)
# ---------------------------------------------------------------------------


def mpoly_add(
    a: Dict[Tuple[int, ...], int],
    b: Dict[Tuple[int, ...], int],
) -> Dict[Tuple[int, ...], int]:
    out = dict(a)
    for exp, coef in b.items():
        val = out.get(exp, 0) + coef
        if val:
            out[exp] = val
        else:
            out.pop(exp, None)
    return out


def mpoly_sub(
    a: Dict[Tuple[int, ...], int],
    b: Dict[Tuple[int, ...], int],
) -> Dict[Tuple[int, ...], int]:
    return mpoly_add(a, {exp: -coef for exp, coef in b.items()})


def mpoly_scale(
    a: Dict[Tuple[int, ...], int],
    factor: int,
) -> Dict[Tuple[int, ...], int]:
    if factor == 0:
        return {}
    return {exp: coef * factor for exp, coef in a.items()}


def mpoly_mul(
    a: Dict[Tuple[int, ...], int],
    b: Dict[Tuple[int, ...], int],
) -> Dict[Tuple[int, ...], int]:
    out: Dict[Tuple[int, ...], int] = {}
    for e1, c1 in a.items():
        for e2, c2 in b.items():
            exp = tuple(x + y for x, y in zip(e1, e2))
            val = out.get(exp, 0) + c1 * c2
            if val:
                out[exp] = val
            else:
                out.pop(exp, None)
    return out


def mpoly_pow(
    a: Dict[Tuple[int, ...], int],
    power: int,
    nvars: int,
) -> Dict[Tuple[int, ...], int]:
    res: Dict[Tuple[int, ...], int] = {(0,) * nvars: 1}
    base = dict(a)
    exp = power
    while exp > 0:
        if exp & 1:
            res = mpoly_mul(res, base)
        base = mpoly_mul(base, base)
        exp >>= 1
    return res


def reduce_mod_quad_m(
    num: Dict[Tuple[int, int, int], int],
    q_poly: Dict[Tuple[int, int, int], int],
) -> Tuple[Dict[Tuple[int, int], int], Dict[Tuple[int, int], int]]:
    """Exact division in m over Z[g, k] by q_poly = 24 m^2 + q1 m + q0."""
    rem = dict(num)
    quo: Dict[Tuple[int, int, int], int] = {}
    lead_q = q_poly[(0, 0, 2)]
    assert lead_q == 24
    while True:
        max_m = max((exp[2] for exp in rem), default=-1)
        if max_m < 2:
            break
        shift_m = max_m - 2
        step_q: Dict[Tuple[int, int, int], int] = {}
        for (dg, dk, dm), coef in list(rem.items()):
            if dm == max_m:
                assert coef % lead_q == 0
                step_q[(dg, dk, shift_m)] = coef // lead_q
        quo = mpoly_add(quo, step_q)
        rem = mpoly_sub(rem, mpoly_mul(step_q, q_poly))

    c1: Dict[Tuple[int, int], int] = {}
    c0: Dict[Tuple[int, int], int] = {}
    for (dg, dk, dm), coef in rem.items():
        if dm == 1:
            c1[(dg, dk)] = coef
        elif dm == 0:
            c0[(dg, dk)] = coef
        else:
            raise AssertionError(f'Unexpected m degree {dm}')

    rebuilt = mpoly_add(
        mpoly_mul(quo, q_poly),
        mpoly_add(
            {(dg, dk, 1): c for (dg, dk), c in c1.items()},
            {(dg, dk, 0): c for (dg, dk), c in c0.items()},
        ),
    )
    assert rebuilt == num
    return c1, c0


def shift_gk_to_runge_cone(
    poly_gk: Dict[Tuple[int, int], int],
) -> Dict[Tuple[int, int], int]:
    """Substitute g = gp + 2 and k = kp + 5 * (gp + 2)^3 into Z[g, k]."""
    g_sub: Dict[Tuple[int, int], int] = {(0, 0): 2, (1, 0): 1}
    g_cubed = mpoly_pow(g_sub, 3, 2)
    k_sub = mpoly_add({(0, 1): 1}, mpoly_scale(g_cubed, 5))
    max_g = max((dg for dg, _ in poly_gk), default=0)
    max_k = max((dk for _, dk in poly_gk), default=0)
    g_pows = [mpoly_pow(g_sub, i, 2) for i in range(max_g + 1)]
    k_pows = [mpoly_pow(k_sub, j, 2) for j in range(max_k + 1)]
    out: Dict[Tuple[int, int], int] = {}
    for (dg, dk), coef in poly_gk.items():
        term = mpoly_scale(mpoly_mul(g_pows[dg], k_pows[dk]), coef)
        out = mpoly_add(out, term)
    return out


def verify_runge_poly_reductions() -> Dict[str, int]:
    """Verify cleared all-g Runge polynomial identities and shifted positivity."""
    g_v: Dict[Tuple[int, int, int], int] = {(1, 0, 0): 1}

    n1 = {(0, 0, 1): 2, (0, 1, 0): 2, (1, 0, 0): -1, (0, 0, 0): 1}
    n2 = {(0, 1, 0): 2, (1, 0, 0): 1, (0, 0, 0): 1}
    nr = {(0, 0, 1): 2, (1, 0, 0): -2, (0, 0, 0): 1}
    n1_sq = mpoly_mul(n1, n1)
    n2_sq = mpoly_mul(n2, n2)
    nr_sq = mpoly_mul(nr, nr)
    n12_sq = mpoly_mul(n1_sq, n2_sq)
    nr2_sq = mpoly_mul(nr_sq, n2_sq)
    nr1_sq = mpoly_mul(nr_sq, n1_sq)

    an = {(2, 0, 0): 5, (0, 0, 0): 1}
    ahn = {(2, 0, 0): 5, (0, 0, 0): 4}
    bn = {(2, 0, 0): 1, (0, 0, 0): -1}
    en = {(2, 0, 0): 8, (0, 0, 0): -2}

    # q0 = 12 * (W_g(m, k) - L_g) = 24*(m^2 - mk - k^2) - 12*(5g-1)*m - 24k
    #      + (g - 1)*(25g + 1), with leading m^2 coefficient 24.
    q0 = {
        (0, 0, 2): 24,
        (0, 1, 1): -24,
        (0, 2, 0): -24,
        (1, 0, 1): -60,
        (0, 0, 1): 12,
        (0, 1, 0): -24,
        (2, 0, 0): 25,
        (1, 0, 0): -24,
        (0, 0, 0): -1,
    }
    qh = mpoly_sub(q0, {(0, 0, 0): 3})

    # Lower bound numerator (72 * cleared numerator)
    lb_t1 = mpoly_mul(
        mpoly_scale(nr_sq, 3),
        mpoly_sub(
            mpoly_sub(
                mpoly_mul(mpoly_sub(en, an), n12_sq), mpoly_mul(bn, nr2_sq)
            ),
            mpoly_mul(bn, nr1_sq),
        ),
    )
    lb_t2 = mpoly_mul(
        mpoly_mul(
            g_v,
            mpoly_add(
                mpoly_add(mpoly_mul(an, n12_sq), mpoly_mul(bn, nr2_sq)),
                mpoly_mul(bn, nr1_sq),
            ),
        ),
        en,
    )
    num_lb = mpoly_scale(mpoly_sub(lb_t1, lb_t2), 72)

    # Upper bound numerator (72 * cleared numerator)
    ub_t1 = mpoly_mul(
        mpoly_scale(nr_sq, 3),
        mpoly_add(
            mpoly_add(
                mpoly_mul(mpoly_sub(ahn, en), n12_sq), mpoly_mul(bn, nr2_sq)
            ),
            mpoly_mul(bn, nr1_sq),
        ),
    )
    ub_t2 = mpoly_mul(
        mpoly_mul(
            g_v,
            mpoly_add(
                mpoly_add(mpoly_mul(ahn, n12_sq), mpoly_mul(bn, nr2_sq)),
                mpoly_mul(bn, nr1_sq),
            ),
        ),
        en,
    )
    num_ub = mpoly_scale(mpoly_sub(ub_t1, ub_t2), 72)

    lb_c1, lb_c0 = reduce_mod_quad_m(num_lb, q0)
    ub_c1, ub_c0 = reduce_mod_quad_m(num_ub, qh)
    assert max(dg + dk for dg, dk in lb_c1) == 8
    assert max(dg + dk for dg, dk in lb_c0) == 9
    assert max(dg + dk for dg, dk in ub_c1) == 8
    assert max(dg + dk for dg, dk in ub_c0) == 9

    sh_lb_c1 = shift_gk_to_runge_cone(lb_c1)
    sh_lb_c0 = shift_gk_to_runge_cone(lb_c0)
    sh_ub_c1 = shift_gk_to_runge_cone(ub_c1)
    sh_ub_c0 = shift_gk_to_runge_cone(ub_c0)
    for sh in (sh_lb_c1, sh_lb_c0, sh_ub_c1, sh_ub_c0):
        assert sh and all(coef > 0 for coef in sh.values())

    return {
        'lb_c1_terms': len(sh_lb_c1),
        'lb_c0_terms': len(sh_lb_c0),
        'ub_c1_terms': len(sh_ub_c1),
        'ub_c0_terms': len(sh_ub_c0),
        'lb_c1_min': min(sh_lb_c1.values()),
        'lb_c0_min': min(sh_lb_c0.values()),
        'ub_c1_min': min(sh_ub_c1.values()),
        'ub_c0_min': min(sh_ub_c0.values()),
    }


# ---------------------------------------------------------------------------
# 1. Diagonal Runge norm + Taylor-shift emptiness for 2 <= g <= 10
# ---------------------------------------------------------------------------


def eval_diagonal_poly(g: int, m_val: int, k_val: int) -> int:
    lhs = 1
    for i in range(g):
        lhs *= m_val + k_val - i
    for j in range(1, g + 1):
        lhs *= k_val + j
    rhs = 1
    for r in range(2 * g):
        rhs *= m_val - r
    return lhs - rhs


def build_runge_quadratic_reduction(
    g: int,
    w_val: int,
) -> Tuple[List[int], List[int], List[int], List[int]]:
    lhs_m: List[List[int]] = [[1]]
    for i in range(g):
        nxt = [[0] for _ in range(len(lhs_m) + 1)]
        c_term = [-i, 1]
        for deg_m, kp in enumerate(lhs_m):
            nxt[deg_m] = poly_add(nxt[deg_m], poly_mul(kp, c_term))
            nxt[deg_m + 1] = poly_add(nxt[deg_m + 1], kp)
        lhs_m = nxt

    k_fac = [1]
    for j in range(1, g + 1):
        k_fac = poly_mul(k_fac, [j, 1])
    lhs_m = [poly_mul(kp, k_fac) for kp in lhs_m]

    rhs_m: List[List[int]] = [[1]]
    for r in range(2 * g):
        nxt = [[0] for _ in range(len(rhs_m) + 1)]
        c_term = [-r]
        for deg_m, kp in enumerate(rhs_m):
            nxt[deg_m] = poly_add(nxt[deg_m], poly_mul(kp, c_term))
            nxt[deg_m + 1] = poly_add(nxt[deg_m + 1], kp)
        rhs_m = nxt

    diff_m = [
        poly_sub(
            lhs_m[dm] if dm < len(lhs_m) else [0],
            rhs_m[dm] if dm < len(rhs_m) else [0],
        )
        for dm in range(max(len(lhs_m), len(rhs_m)))
    ]

    p1 = [5 * g - 1, 2]
    p0 = [w_val, 2, 2]
    rem = list(diff_m)
    while len(rem) > 2:
        top = rem.pop()
        rem = [[2 * c for c in kp] for kp in rem]
        rem[-1] = poly_add(rem[-1], poly_mul(top, p1))
        rem[-2] = poly_add(rem[-2], poly_mul(top, p0))

    b_poly = rem[0]
    a_poly = rem[1] if len(rem) > 1 else [0]
    c_poly = poly_add(poly_mul(p1, a_poly), [4 * c for c in b_poly])
    delta_poly = poly_add(poly_mul(p1, p1), [8 * c for c in p0])
    norm_poly = poly_sub(
        poly_mul(c_poly, c_poly),
        poly_mul(poly_mul(a_poly, a_poly), delta_poly),
    )
    return c_poly, a_poly, delta_poly, norm_poly


def exact_sign_quad_surd(c_val: int, a_val: int, d_val: int) -> int:
    lhs_sq = c_val * c_val
    rhs_sq = a_val * a_val * d_val
    if lhs_sq == rhs_sq and (
        (c_val >= 0 and a_val <= 0) or (c_val <= 0 and a_val >= 0)
    ):
        return 0
    if c_val >= 0 and a_val >= 0:
        return 1 if (c_val > 0 or a_val > 0) else 0
    if c_val <= 0 and a_val <= 0:
        return -1
    if c_val > 0 and a_val < 0:
        return 1 if lhs_sq > rhs_sq else -1
    return 1 if rhs_sq > lhs_sq else -1


def certify_diagonal_range(g_max: int) -> List[Dict[str, object]]:
    rows: List[Dict[str, object]] = []
    for g in range(2, g_max + 1):
        num_lim = -(g - 1) * (25 * g + 1)
        w_lo = num_lim // 12
        w_hi = w_lo + 1
        c_lo, a_lo, d_lo, n_lo = build_runge_quadratic_reduction(g, w_lo)
        c_hi, a_hi, d_hi, n_hi = build_runge_quadratic_reduction(g, w_hi)
        q_boundary = [
            2 * (2 * g - 1) ** 2 - (5 * g - 1) * (2 * g - 1) - w_lo,
            -2 * (2 * g - 1) - 2,
            -2,
        ]

        k0 = 1
        while True:
            sh_lo = poly_taylor_shift(n_lo, k0)
            sh_hi = poly_taylor_shift(n_hi, k0)
            sh_dlo = poly_taylor_shift(d_lo, k0)
            sh_dhi = poly_taylor_shift(d_hi, k0)
            sh_qb = poly_taylor_shift(q_boundary, k0)
            ok_nlo = sh_lo[0] != 0 and all(
                (v >= 0 if sh_lo[-1] > 0 else v <= 0) for v in sh_lo
            )
            ok_nhi = sh_hi[0] != 0 and all(
                (v >= 0 if sh_hi[-1] > 0 else v <= 0) for v in sh_hi
            )
            ok_d = (
                sh_dlo[0] > 0
                and all(v >= 0 for v in sh_dlo)
                and sh_dhi[0] > 0
                and all(v >= 0 for v in sh_dhi)
            )
            ok_qb = sh_qb[0] < 0 and all(v <= 0 for v in sh_qb)
            if ok_nlo and ok_nhi and ok_d and ok_qb:
                sgn_lo = exact_sign_quad_surd(
                    poly_eval(c_lo, k0),
                    poly_eval(a_lo, k0),
                    poly_eval(d_lo, k0),
                )
                sgn_hi = exact_sign_quad_surd(
                    poly_eval(c_hi, k0),
                    poly_eval(a_hi, k0),
                    poly_eval(d_hi, k0),
                )
                if sgn_lo == 1 and sgn_hi == -1:
                    break
            k0 += 1

        checked = 0
        survivors = 0
        for k_val in range(1, k0):
            m_val = 2 * g
            while True:
                checked += 1
                val = eval_diagonal_poly(g, m_val, k_val)
                if val == 0:
                    survivors += 1
                if val < 0 and m_val >= 2 * g:
                    break
                m_val += 1

        fr = Fraction(num_lim, 12)
        lim_tex = (
            str(fr.numerator)
            if fr.denominator == 1
            else f'{fr.numerator}/{fr.denominator}'
        )
        rows.append({
            'g': g,
            'limit_str': lim_tex,
            'w_lo': w_lo,
            'w_hi': w_hi,
            'deg_lo': len(n_lo) - 1,
            'deg_hi': len(n_hi) - 1,
            'k0': k0,
            'pairs': checked,
            'survivors': survivors,
        })
    return rows


# ---------------------------------------------------------------------------
# 2. Carry-first Lucas + F_p[x] GCD verification for 2 <= i <= 75, 2 <= r <= 6
# ---------------------------------------------------------------------------


def is_prime_det(n_val: int) -> bool:
    if n_val < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n_val == sp:
            return True
        if n_val % sp == 0:
            return False
    d_val = n_val - 1
    s_cnt = 0
    while d_val % 2 == 0:
        d_val //= 2
        s_cnt += 1
    for base in (2, 3, 5, 7, 11, 13, 17):
        x_val = pow(base, d_val, n_val)
        if x_val == 1 or x_val == n_val - 1:
            continue
        comp = True
        for _ in range(s_cnt - 1):
            x_val = (x_val * x_val) % n_val
            if x_val == n_val - 1:
                comp = False
                break
        if comp:
            return False
    return True


def lucas_binom_mod_prime(n_val: int, k_val: int, p_val: int) -> int:
    nn, kk = n_val, k_val
    digits: List[Tuple[int, int]] = []
    while nn > 0 or kk > 0:
        ni, ki = nn % p_val, kk % p_val
        if ki > ni:
            return 0
        digits.append((ni, ki))
        nn //= p_val
        kk //= p_val
    res = 1
    for ni, ki in digits:
        ki = min(ki, ni - ki)
        num = 1
        den = 1
        for j in range(1, ki + 1):
            num = (num * (ni - j + 1)) % p_val
            den = (den * j) % p_val
        res = (res * num * pow(den, p_val - 2, p_val)) % p_val
    return res


def fp_poly_mul_mod(
    a_poly: List[int],
    b_poly: List[int],
    mod_poly: List[int],
    p_val: int,
) -> List[int]:
    deg_m = len(mod_poly) - 1
    out = [0] * (len(a_poly) + len(b_poly) - 1)
    for ia, va in enumerate(a_poly):
        if va:
            for ib, vb in enumerate(b_poly):
                out[ia + ib] = (out[ia + ib] + va * vb) % p_val
    for idx in range(len(out) - 1, deg_m - 1, -1):
        coef = out[idx]
        if coef:
            shift = idx - deg_m
            for j in range(deg_m):
                out[shift + j] = (out[shift + j] - coef * mod_poly[j]) % p_val
            out[idx] = 0
    return out[:deg_m]


def fp_pow_x_mod(exp: int, mod_poly: List[int], p_val: int) -> List[int]:
    deg_m = len(mod_poly) - 1
    res = [1] + [0] * (deg_m - 1)
    base = [0, 1] + [0] * (deg_m - 2)
    cur = exp
    while cur > 0:
        if cur & 1:
            res = fp_poly_mul_mod(res, base, mod_poly, p_val)
        base = fp_poly_mul_mod(base, base, mod_poly, p_val)
        cur >>= 1
    return res


def fp_poly_gcd(a_poly: List[int], b_poly: List[int], p_val: int) -> List[int]:
    def trim_fp(poly: List[int]) -> List[int]:
        out = list(poly)
        while out and out[-1] == 0:
            out.pop()
        return out

    aa = trim_fp(a_poly)
    bb = trim_fp(b_poly)
    while bb:
        inv = pow(bb[-1], p_val - 2, p_val)
        while len(aa) >= len(bb):
            shift = len(aa) - len(bb)
            coef = (aa[-1] * inv) % p_val
            for j, val in enumerate(bb):
                aa[shift + j] = (aa[shift + j] - coef * val) % p_val
            aa = trim_fp(aa)
        aa, bb = bb, aa
    return aa


def has_fp_column_root(r_col: int, m_mod_p: int, p_val: int) -> bool:
    c_rhs = (math.factorial(r_col) * m_mod_p) % p_val
    poly = [1]
    for j in range(r_col):
        nxt = [0] * (len(poly) + 1)
        for idx, val in enumerate(poly):
            nxt[idx] = (nxt[idx] - j * val) % p_val
            nxt[idx + 1] = (nxt[idx + 1] + val) % p_val
        poly = nxt
    poly[0] = (poly[0] - c_rhs) % p_val
    xp = fp_pow_x_mod(p_val, poly, p_val)
    xp[1] = (xp[1] - 1) % p_val
    return len(fp_poly_gcd(poly, xp, p_val)) > 1


def verify_lucas_table(m1_data: dict) -> Dict[str, int]:
    members = m1_data['prong1_pell_column_kills']['members']
    seen_indices: Set[int] = set()
    total = 0
    lean_contig = 0
    lean_ext = 0
    ext_rem = 0
    max_prime = 0
    max_prime_contig = 0
    max_prime_lean = 0
    min_prime_rem = 10 ** 18
    sum_p_contig = 0
    sum_p_ext = 0
    sum_p_rem = 0
    sum_kd_lean = 0
    sum_kd_rem = 0
    max_i_lean_ext = 0
    rem_primes: List[int] = []
    n75_digits = 0
    n14_digits = 0
    n27_digits = 0
    for row in members:
        idx = int(row['index'])
        seen_indices.add(idx)
        n_val = fib(2 * idx + 2) * fib(2 * idx + 3)
        k_val = fib(2 * idx) * fib(2 * idx + 3)
        if idx == 14:
            n14_digits = len(str(n_val))
        if idx == 27:
            n27_digits = len(str(n_val))
        if idx == 75:
            n75_digits = len(str(n_val))
        kills = row['kills_by_r']
        for r_col in (2, 3, 4, 5, 6):
            p_val, claimed_rem = kills[str(r_col)]
            assert p_val > r_col and is_prime_det(p_val)
            rem_n = lucas_binom_mod_prime(n_val, k_val, p_val)
            rem_adj = lucas_binom_mod_prime(n_val - 1, k_val + 1, p_val)
            assert rem_n == rem_adj == claimed_rem and rem_n != 0
            assert not has_fp_column_root(r_col, rem_n, p_val)
            # Base-p digit sum of K_i for kernel compute-scale accounting
            kk_tmp = k_val
            kd_sum = 0
            while kk_tmp > 0:
                kd_sum += kk_tmp % p_val
                kk_tmp //= p_val
            total += 1
            if idx <= 14:
                lean_contig += 1
                sum_p_contig += p_val
                sum_kd_lean += kd_sum
                if p_val > max_prime_contig:
                    max_prime_contig = p_val
                if p_val > max_prime_lean:
                    max_prime_lean = p_val
            elif p_val <= 500:
                lean_ext += 1
                sum_p_ext += p_val
                sum_kd_lean += kd_sum
                if p_val > max_prime_lean:
                    max_prime_lean = p_val
                if idx > max_i_lean_ext:
                    max_i_lean_ext = idx
            else:
                ext_rem += 1
                sum_p_rem += p_val
                sum_kd_rem += kd_sum
                rem_primes.append(p_val)
                if p_val < min_prime_rem:
                    min_prime_rem = p_val
            if p_val > max_prime:
                max_prime = p_val
    assert seen_indices == set(range(2, 76))
    rem_primes.sort()
    mid = len(rem_primes) // 2
    median_p_rem = (rem_primes[mid - 1] + rem_primes[mid]) // 2
    return {
        'total': total,
        'lean_contig': lean_contig,
        'lean_ext': lean_ext,
        'lean_total': lean_contig + lean_ext,
        'ext_rem': ext_rem,
        'max_prime': max_prime,
        'max_prime_contig': max_prime_contig,
        'max_prime_lean': max_prime_lean,
        'min_prime_rem': min_prime_rem,
        'median_prime_rem': median_p_rem,
        'sum_p_lean': sum_p_contig + sum_p_ext,
        'sum_p_rem': sum_p_rem,
        'sum_kd_lean': sum_kd_lean,
        'sum_kd_rem': sum_kd_rem,
        'max_i_lean_ext': max_i_lean_ext,
        'n14_digits': n14_digits,
        'n27_digits': n27_digits,
        'n75_digits': n75_digits,
    }


# ---------------------------------------------------------------------------
# 3. Z[sqrt(3)] Pell descent & exhaustive zero-float multiplicity census
# ---------------------------------------------------------------------------


def solve_c2_eq_c4_pell(max_exp: int = 100) -> Tuple[List[Dict[str, int]], int]:
    limit = 10 ** max_exp
    u_val, s_val = 1, 1
    step = 0
    hits: List[Dict[str, int]] = []
    while True:
        t_val = (s_val * s_val - 1) // 8
        if t_val > limit:
            break
        assert u_val * u_val - 3 * s_val * s_val == -2
        disc_z = 4 * u_val + 5
        w_val = math.isqrt(disc_z)
        if w_val * w_val == disc_z and (w_val + 3) % 2 == 0:
            z_val = (w_val + 3) // 2
            x_val = (s_val + 1) // 2
            if x_val >= 4 and z_val >= 8:
                assert math.comb(x_val, 2) == t_val
                assert math.comb(z_val, 4) == t_val
                hits.append({
                    'step': step,
                    'u': u_val,
                    's': s_val,
                    'x': x_val,
                    'z': z_val,
                    't': t_val,
                })
        u_val, s_val = 2 * u_val + 3 * s_val, u_val + 2 * s_val
        step += 1
    return hits, step - 1


def exact_col2_row(t_val: int) -> int:
    disc = 8 * t_val + 1
    sr = math.isqrt(disc)
    if sr * sr != disc:
        return 0
    x_val = (sr + 1) // 2
    return x_val if x_val >= 4 else 0


def exact_col3_row(t_val: int) -> int:
    target = 6 * t_val
    lo = 1 << ((target.bit_length() - 1) // 3)
    hi = lo << 1
    while lo < hi:
        mid = (lo + hi + 1) >> 1
        if mid * mid * mid <= target:
            lo = mid
        else:
            hi = mid - 1
    for x_val in (lo, lo + 1, lo + 2):
        if x_val >= 6 and x_val * (x_val - 1) * (x_val - 2) == target:
            return x_val
    return 0


def exact_col4_row(t_val: int) -> int:
    disc1 = 24 * t_val + 1
    u_val = math.isqrt(disc1)
    if u_val * u_val != disc1:
        return 0
    disc2 = 4 * u_val + 5
    w_val = math.isqrt(disc2)
    if w_val * w_val != disc2 or (w_val + 3) % 2 != 0:
        return 0
    x_val = (w_val + 3) // 2
    return x_val if x_val >= 8 else 0


def check_rigidity_pair(n1: int, k1: int, n2: int, k2: int) -> None:
    assert 2 <= k1 < k2 <= n2 // 2 and n2 < n1
    d_val = n1 - n2
    e_val = k2 - k1
    assert (n2 - k2 + 1) ** (d_val + e_val) <= (n1 ** d_val) * (k2 ** e_val)
    assert ((n2 + 1) ** d_val) * ((k1 + 1) ** e_val) <= (n1 - k1) ** (
        d_val + e_val
    )
    lhs = ((1 << (2 * k1)) * (math.factorial(k1) ** 2)) * (n2 ** (2 * k2))
    rhs = (
        (1 << k2)
        * (math.factorial(k2) ** 2)
        * ((2 * n1 - (k1 - 1)) ** (2 * k1))
    )
    assert lhs < rhs


def run_zero_float_census() -> Dict[str, object]:
    mod2 = 3465
    c2_64, c3_64, c4_64 = [False] * 64, [False] * 64, [False] * 64
    for x_val in range(512):
        c2_64[(x_val * (x_val - 1) // 2) & 63] = True
        c3_64[(x_val * (x_val - 1) * (x_val - 2) // 6) & 63] = True
        c4_64[
            (x_val * (x_val - 1) * (x_val - 2) * (x_val - 3) // 24) & 63
        ] = True
    c2_m2, c3_m2, c4_m2 = [False] * mod2, [False] * mod2, [False] * mod2
    for x_val in range(3 * mod2):
        c2_m2[(x_val * (x_val - 1) // 2) % mod2] = True
        c3_m2[(x_val * (x_val - 1) * (x_val - 2) // 6) % mod2] = True
        c4_m2[
            (x_val * (x_val - 1) * (x_val - 2) * (x_val - 3) // 24) % mod2
        ] = True

    # Full k >= 3 left-half census to 10^16
    b_small = 10 ** 16
    small_cols: Dict[int, List[Tuple[int, int]]] = {}
    small_pairs = 0
    k_col = 3
    while True:
        c_val = math.comb(2 * k_col, k_col)
        if c_val > b_small:
            break
        n_row = 2 * k_col
        while c_val <= b_small:
            small_pairs += 1
            if c_val in small_cols:
                small_cols[c_val].append((n_row, k_col))
            elif c2_64[c_val & 63] and c2_m2[c_val % mod2]:
                x2 = exact_col2_row(c_val)
                small_cols[c_val] = (
                    [(x2, 2), (n_row, k_col)] if x2 else [(n_row, k_col)]
                )
            else:
                small_cols[c_val] = [(n_row, k_col)]
            c_val = c_val * (n_row + 1) // (n_row + 1 - k_col)
            n_row += 1
        k_col += 1

    small_ge5 = []
    for t_val, left_list in sorted(small_cols.items()):
        if len(left_list) >= 2:
            mult = 2 + sum(
                1 if n_r == 2 * k_c else 2 for n_r, k_c in left_list
            )
            if mult >= 5:
                ordered = sorted(left_list, key=lambda p: p[1])
                for idx in range(len(ordered) - 1):
                    check_rigidity_pair(
                        ordered[idx][0],
                        ordered[idx][1],
                        ordered[idx + 1][0],
                        ordered[idx + 1][1],
                    )
                small_ge5.append((t_val, mult, ordered))

    # Exhaustive k >= 5 left-half census to 10^30 (also count 10^6 prefix)
    b_million = 10 ** 6
    b_large = 10 ** 30
    seen_ge5: Dict[int, Tuple[int, int]] = {}
    candidate_t: Dict[int, Set[Tuple[int, int]]] = {}
    ge5_pairs = 0
    ge5_pairs_million = 0
    max_col_30 = 0
    row_cap_k5 = 0

    k_col = 5
    while True:
        c_val = math.comb(2 * k_col, k_col)
        if c_val > b_large:
            break
        max_col_30 = k_col
        n_row = 2 * k_col
        while c_val <= b_large:
            ge5_pairs += 1
            if c_val <= b_million:
                ge5_pairs_million += 1
            if c_val in seen_ge5:
                bucket = candidate_t.setdefault(c_val, set())
                bucket.add(seen_ge5[c_val])
                bucket.add((n_row, k_col))
            else:
                seen_ge5[c_val] = (n_row, k_col)

            if c2_64[c_val & 63] and c2_m2[c_val % mod2]:
                x2 = exact_col2_row(c_val)
                if x2:
                    bucket = candidate_t.setdefault(c_val, set())
                    bucket.add((x2, 2))
                    bucket.add((n_row, k_col))
            if c3_64[c_val & 63] and c3_m2[c_val % mod2]:
                x3 = exact_col3_row(c_val)
                if x3:
                    bucket = candidate_t.setdefault(c_val, set())
                    bucket.add((x3, 3))
                    bucket.add((n_row, k_col))
            if c4_64[c_val & 63] and c4_m2[c_val % mod2]:
                x4 = exact_col4_row(c_val)
                if x4:
                    bucket = candidate_t.setdefault(c_val, set())
                    bucket.add((x4, 4))
                    bucket.add((n_row, k_col))

            c_val = c_val * (n_row + 1) // (n_row + 1 - k_col)
            n_row += 1
        if k_col == 5:
            row_cap_k5 = n_row - 1
        k_col += 1

    ge7_values: List[int] = []
    collision_count_ge5 = 0
    for t_val, pair_set in sorted(candidate_t.items()):
        ordered = sorted(pair_set, key=lambda p: p[1])
        for n_r, k_c in ordered:
            assert math.comb(n_r, k_c) == t_val
        for idx in range(len(ordered) - 1):
            check_rigidity_pair(
                ordered[idx][0],
                ordered[idx][1],
                ordered[idx + 1][0],
                ordered[idx + 1][1],
            )
        mult = 2 + sum(1 if n_r == 2 * k_c else 2 for n_r, k_c in ordered)
        collision_count_ge5 += 1
        if mult >= 7:
            ge7_values.append(t_val)

    return {
        'small_pairs': small_pairs,
        'small_ge5': small_ge5,
        'ge5_pairs': ge5_pairs,
        'ge5_pairs_million': ge5_pairs_million,
        'max_col_30': max_col_30,
        'row_cap_k5': row_cap_k5,
        'ge7_values': ge7_values,
        'collision_count_ge5': collision_count_ge5,
    }


def main() -> None:
    e = Emitter()
    in_dir = Path('inputs')

    # Lean package ground truth
    lean_rec = json.loads((in_dir / 'lean' / 'receipt.json').read_text())
    lean_comp = json.loads((in_dir / 'lean' / 'comparator.json').read_text())
    axioms_sha = hashlib.sha256(
        (in_dir / 'lean' / 'axioms.out').read_bytes()
    ).hexdigest()
    m1_data = json.loads((in_dir / 'm1_receipt.json').read_text())

    lean_decls = int(lean_rec['declarations_verified'])
    lean_compared = len(lean_comp['theorem_names'])
    lean_exact = int(lean_rec['fidelity']['exact_lean_claims'])
    lean_total_ledger = int(lean_rec['fidelity']['total_claims'])
    lean_barriers = int(lean_rec['fidelity']['counts_by_fidelity']['unformalized'])
    kf_stmts = lean_rec['kernel_fidelity']['statements']
    lean_cond = sum(
        1 for name in lean_comp['theorem_names']
        if 'HighColCensus10Pow30' in kf_stmts[name]
    )
    lean_uncond = lean_compared - lean_cond
    e.check('lean_receipt_pass', lean_rec['status'] == 'PASS')
    e.check(
        'lean_axioms_sha_match',
        axioms_sha == lean_rec['axioms_stdout_sha256'],
    )
    e.check('lean_decls_count', lean_decls == 343)
    e.check('lean_exact_eq_compared', lean_exact == lean_compared == 60)
    e.check('lean_uncond_plus_cond', lean_uncond == 58 and lean_cond == 2)
    e.check('lean_barriers_four', lean_barriers == 4)

    e.emit('lean_decls', lean_decls, note='Audited declarations in Verify.lean')
    e.emit('lean_compared', lean_compared, note='Palomar compared theorems')
    e.emit('lean_uncond', lean_uncond, note='Unconditional pure-kernel compared theorems')
    e.emit('lean_cond', lean_cond, note='Compared theorems parameterized on HighColCensus10Pow30')
    e.emit('lean_barriers', lean_barriers, note='Documented outside-Lean barriers B1-B4')
    e.emit('lean_total_ledger', lean_total_ledger, note='Total ledger claims (60 + 4)')

    # 1a. All-g diagonal Runge exact polynomial reductions & shifted positivity
    runge_poly = verify_runge_poly_reductions()
    e.check(
        'runge_poly_terms',
        (
            runge_poly['lb_c1_terms'],
            runge_poly['lb_c0_terms'],
            runge_poly['ub_c1_terms'],
            runge_poly['ub_c0_terms'],
        )
        == (45, 63, 51, 70),
    )
    e.check(
        'runge_poly_mins',
        (
            runge_poly['lb_c1_min'],
            runge_poly['lb_c0_min'],
            runge_poly['ub_c1_min'],
            runge_poly['ub_c0_min'],
        )
        == (69120, 41472, 331776, 207360),
    )
    e.emit('runge_lb_c1_terms', runge_poly['lb_c1_terms'], note='Nonzero shifted monomials in lower-bound m-coefficient')
    e.emit('runge_lb_c0_terms', runge_poly['lb_c0_terms'], note='Nonzero shifted monomials in lower-bound constant term')
    e.emit('runge_ub_c1_terms', runge_poly['ub_c1_terms'], note='Nonzero shifted monomials in upper-bound m-coefficient')
    e.emit('runge_ub_c0_terms', runge_poly['ub_c0_terms'], note='Nonzero shifted monomials in upper-bound constant term')
    e.emit('runge_lb_c1_min', runge_poly['lb_c1_min'], note='Minimum shifted coefficient in lower-bound m-coefficient')
    e.emit('runge_lb_c0_min', runge_poly['lb_c0_min'], note='Minimum shifted coefficient in lower-bound constant term')
    e.emit('runge_ub_c1_min', runge_poly['ub_c1_min'], note='Minimum shifted coefficient in upper-bound m-coefficient')
    e.emit('runge_ub_c0_min', runge_poly['ub_c0_min'], note='Minimum shifted coefficient in upper-bound constant term')

    # 1b. Diagonal Runge emptiness certificates for 2 <= g <= 10
    diag_rows = certify_diagonal_range(10)
    diag_pairs_total = sum(int(r['pairs']) for r in diag_rows)
    diag_survivors_total = sum(int(r['survivors']) for r in diag_rows)
    diag_max_g = max(int(r['g']) for r in diag_rows)
    e.check('diag_zero_survivors', diag_survivors_total == 0)
    e.check('diag_pairs_total_check', diag_pairs_total == 3831)
    e.emit('diag_max_g', diag_max_g, note='Maximum diagonal shift certified empty')
    brackets = sum(int(row['k0']) - 1 for row in diag_rows)
    e.emit('diag_brackets', brackets, note='One bracket per small column and step')
    e.emit('diag_pairs_total', diag_pairs_total, note='Total small-k diagonal pairs checked')
    e.emit('diag_survivors', diag_survivors_total, note='Total diagonal solutions in 2 <= g <= 10')
    for r in diag_rows:
        g = int(r['g'])
        e.emit(f'diag_lim_g{g}', str(r['limit_str']), note=f'Exact limit L_{g}')
        e.emit(f'diag_wlo_g{g}', int(r['w_lo']), note=f'Floor w_lo for g={g}')
        e.emit(f'diag_whi_g{g}', int(r['w_hi']), note=f'Ceiling w_hi for g={g}')
        e.emit(f'diag_deglo_g{g}', int(r['deg_lo']), note=f'deg N_{{w_lo}} for g={g}')
        e.emit(f'diag_deghi_g{g}', int(r['deg_hi']), note=f'deg N_{{w_hi}} for g={g}')
        e.emit(f'diag_k0_g{g}', int(r['k0']), note=f'Exact Taylor cutoff K_0({g})')
        e.emit(f'diag_pairs_g{g}', int(r['pairs']), note=f'Small-k pairs checked for g={g}')
        e.emit(f'diag_surv_g{g}', int(r['survivors']), note=f'Diagonal solutions found for g={g}')

    # Verify degree-jump thresholds for k=1,2,3
    dj_thresholds = {k_i: (k_i + 1) * (1 << k_i) - k_i for k_i in (1, 2, 3)}
    e.check(
        'degree_jump_small',
        dj_thresholds[1] == 3 and dj_thresholds[2] == 10 and dj_thresholds[3] == 29,
    )
    for k_i, thresh in dj_thresholds.items():
        e.emit(f'dj_k{k_i}', thresh, note=f'Degree-jump g cutoff at k={k_i}')

    # 2. Lucas + F_p[x] GCD table (2 <= i <= 75, 2 <= r <= 6)
    luc = verify_lucas_table(m1_data)
    lucas_i_max = max(
        int(row['index']) for row in m1_data['prong1_pell_column_kills']['members']
    )
    lucas_i_lean = luc['lean_contig'] // 5 + 1
    e.check(
        'lucas_counts',
        luc['total'] == 370
        and luc['lean_contig'] == 65
        and luc['lean_ext'] == 27
        and luc['lean_total'] == 92
        and luc['ext_rem'] == 278,
    )
    e.check(
        'lucas_prime_bounds',
        luc['max_prime_contig'] == 359
        and luc['max_prime_lean'] == 491
        and luc['min_prime_rem'] == 503
        and luc['median_prime_rem'] == 14479
        and luc['max_prime'] == 344251,
    )
    e.check(
        'lucas_scale_sums',
        luc['sum_p_lean'] == 15256
        and luc['sum_p_rem'] == 8565134
        and luc['sum_kd_lean'] == 23875
        and luc['sum_kd_rem'] == 30029464,
    )
    e.check(
        'lucas_digits_match',
        luc['n14_digits'] == 13
        and luc['n27_digits'] == 23
        and luc['n75_digits'] == 64,
    )
    e.emit('lucas_total', luc['total'], note='Total Lucas witness certificates (2 <= i <= 75, 2 <= r <= 6)')
    e.emit('lucas_lean_contig', luc['lean_contig'], note='Contiguous pure-kernel Lean 4 Lucas certificates (2 <= i <= 14)')
    e.emit('lucas_lean_ext', luc['lean_ext'], note='Extension pure-kernel Lean 4 Lucas certificates (15 <= i <= 75, p <= 500)')
    e.emit('lucas_lean', luc['lean_total'], note='Total pure-kernel Lean 4 Lucas certificates (all p <= 500)')
    e.emit('lucas_ext', luc['ext_rem'], note='Remaining external zero-float Lucas certificates (15 <= i <= 75, p > 500)')
    e.emit('lucas_max_p_contig', luc['max_prime_contig'], note='Largest witness prime in contiguous 2 <= i <= 14 Lean prefix')
    e.emit('lucas_max_p_lean', luc['max_prime_lean'], note='Largest witness prime across all 92 pure-kernel Lean Lucas certificates')
    e.emit('lucas_min_p_rem', luc['min_prime_rem'], note='Smallest witness prime among 278 remaining external Lucas certificates')
    e.emit('lucas_median_p_rem', luc['median_prime_rem'], note='Median witness prime among 278 remaining external Lucas certificates')
    e.emit('lucas_max_p', luc['max_prime'], note='Largest witness prime across all 370 Lucas certificates')
    e.emit('lucas_sum_p_lean', luc['sum_p_lean'], note='Cumulative prime sum across 92 in-kernel Lucas certificates')
    e.emit('lucas_sum_p_rem', luc['sum_p_rem'], note='Cumulative prime sum across 278 external Lucas certificates')
    e.emit('lucas_n14_digits', luc['n14_digits'], note='Decimal digits of row index N_14')
    e.emit('lucas_n27_digits', luc['n27_digits'], note='Decimal digits of row index N_27')
    e.emit('lucas_n75_digits', luc['n75_digits'], note='Decimal digits of row index N_75')
    e.emit('lucas_i_max', lucas_i_max, note='Maximum Fibonacci-Pell index certified')
    e.emit('lucas_i_lean', lucas_i_lean, note='Maximum contiguous Fibonacci-Pell index certified in Lean kernel')
    e.emit('lucas_i_ext_max', luc['max_i_lean_ext'], note='Maximum extension Fibonacci-Pell index certified in Lean kernel (p <= 500)')

    # Verify exact Tovey identities for m_14 and m_75
    n14 = fib(30) * fib(31)
    k14 = fib(28) * fib(31)
    n75 = fib(152) * fib(153)
    k75 = fib(150) * fib(153)
    e.check('n14_tovey', n14 == fib(29) * fib(32) - 1 and k14 == fib(29) * fib(30) - 1)
    e.check('n75_tovey', n75 == fib(151) * fib(154) - 1 and k75 == fib(151) * fib(152) - 1)
    e.check('m75_k75_digits', len(str(k75)) == 63)
    e.emit('n14_val', n14, note='Row index N_14 = F_30 * F_31')
    e.emit('k14_val', k14, note='Column index K_14 = F_28 * F_31')

    # 3. Z[sqrt(3)] Pell descent to 10^100
    pell24_hits, pell24_max_step = solve_c2_eq_c4_pell(100)
    e.check('pell24_unique_210', len(pell24_hits) == 1 and pell24_hits[0]['t'] == 210)
    e.check('pell24_step_max', pell24_max_step == 88)
    e.check('pell24_step3_vals', pell24_hits[0]['step'] == 3 and pell24_hits[0]['u'] == 71 and pell24_hits[0]['s'] == 41)
    e.emit('pell24_max_m', pell24_max_step, note='Maximum Pell step m with t_m <= 10^100')
    e.emit('pell24_u3', pell24_hits[0]['u'], note='Pell coordinate u_3')
    e.emit('pell24_s3', pell24_hits[0]['s'], note='Pell coordinate s_3')
    e.emit('pell24_x', pell24_hits[0]['x'], note='Column-2 row x=21 for t=210')
    e.emit('pell24_z', pell24_hits[0]['z'], note='Column-4 row z=10 for t=210')

    # 4. Zero-float multiplicity censuses (10^6, 10^16, 10^30)
    cens = run_zero_float_census()
    small_ge5 = cens['small_ge5']
    e.check('census_ge5_pairs', cens['ge5_pairs'] == 3014786)
    e.check('census_ge5_million', cens['ge5_pairs_million'] == 88)
    e.check('census_small_pairs', cens['small_pairs'] == 421168)
    e.check('census_max_col_30', cens['max_col_30'] == 51)
    e.check('census_unique_3003', cens['ge7_values'] == [3003])
    e.check(
        'census_small_a003015',
        [row[0] for row in small_ge5]
        == [120, 210, 1540, 3003, 7140, 11628, 24310],
    )
    e.check('central_binom_52_gt_10_30', math.comb(104, 52) > 10 ** 30)
    e.check('central_binom_51_le_10_30', math.comb(102, 51) <= 10 ** 30)
    m2_val = math.comb(104, 39)
    e.check('pell2_m2_exact', m2_val == math.comb(103, 40) == 61218182743304701891431482520)

    e.emit('census_ge5_pairs', int(cens['ge5_pairs']), note='Exhaustive k>=5 left-half pairs <= 10^30')
    e.emit('census_million_pairs', int(cens['ge5_pairs_million']), note='In-kernel k>=5 left-half pairs <= 10^6')
    e.emit('census_small_pairs', int(cens['small_pairs']), note='Exhaustive k>=3 left-half pairs <= 10^16')
    e.emit('census_max_col', int(cens['max_col_30']), note='Maximum left-half column k <= 51 for t <= 10^30')
    e.emit('census_rowcap_k5', int(cens['row_cap_k5']), note='Maximum row n in column k=5 for C(n,5) <= 10^30')
    e.emit('census_ge5_collisions', int(cens['collision_count_ge5']), note='Distinct left-half collision values <= 10^30 involving k>=5')
    e.emit('small_a003015_count', len(small_ge5), note='Count of values <= 10^16 with N(t) >= 5')
    e.emit('val_3003', int(cens['ge7_values'][0]), note='Unique integer <= 10^30 with N(t) >= 7')
    mult_3003 = [row[1] for row in small_ge5 if row[0] == 3003][0]
    e.emit('mult_3003', int(mult_3003), note='Exact multiplicity N(3003)')
    e.emit('val_120', int(small_ge5[0][0]), note='Smallest integer with N(t) = 6')
    e.emit('val_210', int(pell24_hits[0]['t']), note='Unique (2,4) left-half collision <= 10^100')
    e.emit('m2_digits', len(str(m2_val)), note='Decimal digits of m_2 = C(104, 39)')

    # 5. Exact small-case benchmarks for X_{k,2} and X_{k,3} Rolle thresholds
    r_lhs = Fraction(3, 8) ** 2
    r_rhs = Fraction(4, 27)
    r_den = r_lhs.denominator * r_rhs.denominator
    e.check('rolle_k3_square_gap', r_lhs < r_rhs)
    e.emit('rolle_num_lhs', int(r_lhs * r_den), note='9/64 = 243/1728')
    e.emit('rolle_num_rhs', int(r_rhs * r_den), note='4/27 = 256/1728')
    e.emit('rolle_den', int(r_den), note='Common denominator 64 * 27 = 1728')

    e.save()
    print('ALL ZERO-FLOAT CERTIFICATE CHECKS PASSED')


if __name__ == '__main__':
    main()
