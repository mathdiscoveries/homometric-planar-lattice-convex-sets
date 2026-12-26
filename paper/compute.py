#!/usr/bin/env python3
"""Self-contained exact integer computations for homometric-planar-lattice-convex-sets (Draft 3).

All arithmetic is exact integer arithmetic (zero floating-point reliance in any
verification check). Runs standalone with `python3 compute.py`.
"""

from __future__ import annotations

from collections import Counter
from math import gcd
from typing import Dict, Iterable, List, Set, Tuple

try:
    from ouropen_emit import Emitter  # type: ignore[import-not-found]
except ImportError:
    class Emitter:  # pragma: no cover - standalone reader fallback
        """Minimal standalone emitter when run outside the paper build harness."""

        def __init__(self) -> None:
            self.vals: Dict[str, object] = {}
            self.checks: Dict[str, bool] = {}

        def emit(self, key: str, value: object, auxiliary: bool = False) -> None:
            self.vals[key] = value

        def check(self, name: str, passed: bool) -> None:
            self.checks[name] = bool(passed)

        def save(self) -> None:
            passed = sum(1 for ok in self.checks.values() if ok)
            total = len(self.checks)
            print(f"Exact integer verification: {passed}/{total} checks passed.")
            for name, ok in self.checks.items():
                print(f"  [{'PASS' if ok else 'FAIL'}] {name}")
            if passed != total:
                raise SystemExit(1)

Pt = Tuple[int, int]
LPoly1D = Dict[int, int]


# ---------------------------------------------------------------------------
# Exact 2D lattice geometry helpers
# ---------------------------------------------------------------------------

def cross(o: Pt, a: Pt, b: Pt) -> int:
    return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])


def convex_hull_ccw(pts: Iterable[Pt]) -> List[Pt]:
    uniq = sorted(set(pts))
    if len(uniq) <= 1:
        return uniq
    lower: List[Pt] = []
    for p in uniq:
        while len(lower) >= 2 and cross(lower[-2], lower[-1], p) <= 0:
            lower.pop()
        lower.append(p)
    upper: List[Pt] = []
    for p in reversed(uniq):
        while len(upper) >= 2 and cross(upper[-2], upper[-1], p) <= 0:
            upper.pop()
        upper.append(p)
    return lower[:-1] + upper[:-1]


def in_convex_hull(p: Pt, hull: List[Pt]) -> bool:
    m = len(hull)
    for i in range(m):
        if cross(hull[i], hull[(i + 1) % m], p) < 0:
            return False
    return True


def hull_lattice_points(pts: Set[Pt]) -> Set[Pt]:
    hull = convex_hull_ccw(pts)
    xs = [p[0] for p in hull]
    ys = [p[1] for p in hull]
    out: Set[Pt] = set()
    for x in range(min(xs), max(xs) + 1):
        for y in range(min(ys), max(ys) + 1):
            if in_convex_hull((x, y), hull):
                out.add((x, y))
    return out


def is_lattice_convex(pts: Set[Pt]) -> bool:
    return hull_lattice_points(pts) == pts


def is_two_dim(pts: Set[Pt]) -> bool:
    return len(convex_hull_ccw(pts)) >= 3


def direct_sum(s_set: Set[Pt], t_set: Set[Pt]) -> Tuple[bool, Set[Pt]]:
    out: Set[Pt] = set()
    for sx, sy in s_set:
        for tx, ty in t_set:
            p = (sx + tx, sy + ty)
            if p in out:
                return False, out
            out.add(p)
    return True, out


def neg_set(pts: Set[Pt]) -> Set[Pt]:
    return {(-x, -y) for x, y in pts}


def covariogram(pts: Set[Pt]) -> Counter[Pt]:
    c: Counter[Pt] = Counter()
    plist = list(pts)
    for x1, y1 in plist:
        for x2, y2 in plist:
            c[(x1 - x2, y1 - y2)] += 1
    return c


def normalize_translate(pts: Set[Pt]) -> Tuple[Pt, ...]:
    mx = min(p[0] for p in pts)
    my = min(p[1] for p in pts)
    return tuple(sorted((x - mx, y - my) for x, y in pts))


def in_equiv_class(l_set: Set[Pt], k_set: Set[Pt]) -> bool:
    nk = normalize_translate(k_set)
    nl = normalize_translate(l_set)
    nnegk = normalize_translate(neg_set(k_set))
    return nl == nk or nl == nnegk


def trapezoid(k: int, l: int) -> Set[Pt]:
    return {(i, 0) for i in range(k + 1)} | {(i, 1) for i in range(l + 1)}


def unimodular_triangle(pts: Set[Pt]) -> Tuple[Pt, Pt] | None:
    """Edge vectors (e1, e2) of some triangle in pts with |det| = 1."""
    srt = sorted(pts)
    for p0 in srt:
        for p1 in srt:
            for p2 in srt:
                e1 = (p1[0] - p0[0], p1[1] - p0[1])
                e2 = (p2[0] - p0[0], p2[1] - p0[1])
                if abs(e1[0] * e2[1] - e1[1] * e2[0]) == 1:
                    return e1, e2
    return None


def lattice_width(pts: Set[Pt]) -> int:
    """Exact lattice width of a 2D finite set K in Z^2.

    Certificate: pick a unimodular triangle p0, p0 + e1, p0 + e2 in K
    (|det(e1, e2)| = 1). Every u with w_u(K) <= w has |<u, e_k>| <= w, and
    u = E^{-1} (<u, e1>, <u, e2>) with E^{-1} integral, so
    |u_i| <= 2 w max|E^{-1}| (= 2 w for the standard triangle). Searching
    that whole box after an upper bound w from candidate directions
    therefore returns the exact minimum.
    """
    hull = convex_hull_ccw(pts)
    # Initialize with the exact width in coordinate direction (1, 0) (no sentinel).
    best = max(x for x, _ in hull) - min(x for x, _ in hull)
    candidates: Set[Pt] = set()
    m = len(hull)
    for i in range(m):
        x1, y1 = hull[i]
        x2, y2 = hull[(i + 1) % m]
        dx, dy = x2 - x1, y2 - y1
        g = gcd(abs(dx), abs(dy))
        u = (-dy // g, dx // g)
        candidates.add(u)
    for u in [(1, 0), (0, 1), (1, 1), (1, -1)]:
        candidates.add(u)
    for ux, uy in candidates:
        vals = [ux * x + uy * y for x, y in hull]
        w = max(vals) - min(vals)
        if w < best:
            best = w
    tri = unimodular_triangle(pts)
    if tri is None:
        raise SystemExit('lattice_width: no unimodular triangle in K')
    (ax, ay), (bx, by) = tri
    # E^{-1} = +-[[by, -ay], [-bx, ax]] since det(E) = +-1.
    bound = 2 * best * max(abs(by), abs(bx), abs(ay), abs(ax))
    for ux in range(-bound, bound + 1):
        for uy in range(0, bound + 1):
            if ux == 0 and uy == 0:
                continue
            if gcd(abs(ux), abs(uy)) != 1:
                continue
            vals = [ux * x + uy * y for x, y in hull]
            w = max(vals) - min(vals)
            if w < best:
                best = w
    return best


# ---------------------------------------------------------------------------
# Exact 1D Laurent polynomial helpers for Lemma 12 verification
# ---------------------------------------------------------------------------

def lpoly_clean(p: LPoly1D) -> LPoly1D:
    return {k: v for k, v in p.items() if v != 0}


def lpoly_add(a: LPoly1D, b: LPoly1D) -> LPoly1D:
    out = dict(a)
    for k, v in b.items():
        out[k] = out.get(k, 0) + v
    return lpoly_clean(out)


def lpoly_sub(a: LPoly1D, b: LPoly1D) -> LPoly1D:
    out = dict(a)
    for k, v in b.items():
        out[k] = out.get(k, 0) - v
    return lpoly_clean(out)


def lpoly_mul(a: LPoly1D, b: LPoly1D) -> LPoly1D:
    out: LPoly1D = {}
    for k1, v1 in a.items():
        for k2, v2 in b.items():
            out[k1 + k2] = out.get(k1 + k2, 0) + v1 * v2
    return lpoly_clean(out)


def lpoly_shift(a: LPoly1D, s: int) -> LPoly1D:
    return {k + s: v for k, v in a.items()}


def lpoly_div_exact(num: LPoly1D, den: LPoly1D) -> LPoly1D | None:
    """Exact Laurent polynomial division num / den in Z[x^{+-1}]."""
    rem = lpoly_clean(num)
    den = lpoly_clean(den)
    if not den:
        return None
    if not rem:
        return {}
    den_hi = max(den)
    den_lo = min(den)
    den_lc = den[den_hi]
    quot: LPoly1D = {}
    while rem:
        rem_hi = max(rem)
        rem_lo = min(rem)
        if rem_hi - rem_lo < den_hi - den_lo:
            return None
        c = rem[rem_hi]
        if c % den_lc != 0:
            return None
        q_coeff = c // den_lc
        shift = rem_hi - den_hi
        quot[shift] = quot.get(shift, 0) + q_coeff
        for dk, dv in den.items():
            k = dk + shift
            rem[k] = rem.get(k, 0) - q_coeff * dv
            if rem[k] == 0:
                del rem[k]
    return lpoly_clean(quot)


def lpoly_ivl(a: int, b: int) -> LPoly1D:
    return {i: 1 for i in range(a, b)}


def lpoly_is_nonempty_ivl(p: LPoly1D) -> Tuple[bool, int, int]:
    if not p:
        return False, 0, 0
    lo = min(p)
    hi = max(p)
    if len(p) != hi - lo + 1:
        return False, 0, 0
    for k in range(lo, hi + 1):
        if p.get(k, 0) != 1:
            return False, 0, 0
    return True, lo, hi + 1


def lpoly_good(s: int, m: int, g: int, big_m: int) -> LPoly1D:
    out: LPoly1D = {}
    for i in range(m):
        base = s + i * big_m
        for r in range(g):
            out[base + r] = 1
    return out


def block_step(count: int, step: int) -> LPoly1D:
    return {i * step: 1 for i in range(count)}


Poly2 = Dict[Pt, int]


def poly2_of(pts: Iterable[Pt]) -> Poly2:
    return {p: 1 for p in pts}


def poly2_mul(a: Poly2, b: Poly2) -> Poly2:
    out: Poly2 = {}
    for (i, j), c in a.items():
        for (k, l), d in b.items():
            out[(i + k, j + l)] = out.get((i + k, j + l), 0) + c * d
    return {k: v for k, v in out.items() if v}


def poly2_star(a: Poly2) -> Poly2:
    return {(-i, -j): c for (i, j), c in a.items()}


def poly2_eq_up_to_monomial(a: Poly2, b: Poly2) -> bool:
    """a = x^c b for some c in Z^2 (sign epsilon = +1)."""
    if not a or len(a) != len(b):
        return False
    ma, mb = min(a), min(b)
    dx, dy = ma[0] - mb[0], ma[1] - mb[1]
    return all(a.get((i + dx, j + dy)) == c for (i, j), c in b.items())


def main() -> None:
    checks: Dict[str, bool] = {}
    vals: Dict[str, object] = {}

    # ------------------------------------------------------------------
    # Check 1: Minimal nontrivial width-3 Averkov-Langfeld Cor. 2.6 pair (K0, L0)
    # ------------------------------------------------------------------
    t10 = trapezoid(1, 0)
    s0 = {(0, 0), (-2, 1), (-1, 2)}
    ok_k0, k0 = direct_sum(s0, t10)
    ok_l0, l0 = direct_sum(s0, neg_set(t10))
    checks["minimal_pair_direct_sums"] = ok_k0 and ok_l0
    checks["minimal_pair_in_kz2"] = (
        is_lattice_convex(k0) and is_two_dim(k0)
        and is_lattice_convex(l0) and is_two_dim(l0)
    )
    checks["minimal_pair_homometric"] = covariogram(k0) == covariogram(l0)
    checks["minimal_pair_nontrivial"] = not in_equiv_class(l0, k0)
    w_k0 = lattice_width(k0)
    w_l0 = lattice_width(l0)
    checks["minimal_pair_width_three"] = (w_k0 == 3 and w_l0 == 3)

    vals["minPairCard"] = len(k0)
    vals["minPairSCard"] = len(s0)
    vals["minPairTCard"] = len(t10)
    vals["minPairWidth"] = w_k0

    # ------------------------------------------------------------------
    # Check 2: Proposition 4 (N - n >= 2) parallelogram witness and
    #          non-parallelogram convexity obstruction for T_{2,0}
    # ------------------------------------------------------------------
    t20 = trapezoid(2, 0)  # N=3, n=1, delta=2
    s_par = {(-3 * i + j, i + j) for i in range(2) for j in range(2)}
    ok_kp, k_par = direct_sum(s_par, t20)
    ok_lp, l_par = direct_sum(s_par, neg_set(t20))
    checks["w15_parallelogram_direct_and_kz2"] = (
        ok_kp and ok_lp
        and is_lattice_convex(k_par) and is_two_dim(k_par)
        and is_lattice_convex(l_par) and is_two_dim(l_par)
    )
    checks["w15_parallelogram_trivial"] = (
        covariogram(k_par) == covariogram(l_par) and in_equiv_class(l_par, k_par)
    )
    # Removing one corner from S_par leaves a triangle S_tri = {(0,0), (-3,1), (-2,2)}.
    # Midpoint of right endpoints (2,0) and (0,2) is (1,1), a hole in conv(K_tri) cap Z^2.
    s_tri = {(0, 0), (-3, 1), (-2, 2)}
    ok_kt, k_tri = direct_sum(s_tri, t20)
    missing_tri = sorted(hull_lattice_points(k_tri) - k_tri)
    checks["w15_triangle_not_lattice_convex"] = (
        ok_kt and missing_tri == [(1, 1)]
    )
    w_par = lattice_width(k_par)
    checks["w15_parallelogram_width_verified"] = (w_par == 3)
    vals["w15ParCard"] = len(k_par)
    vals["w15ParWidth"] = w_par
    vals["w15TriMissingCount"] = len(missing_tri)

    # ------------------------------------------------------------------
    # Check 3: Explicit signed one-sided continuation killed by L_1
    #          h2 = 1 + x + y (N=2, n=1, delta=1), K_0=[0,2), K_1=[-8,-7)
    # ------------------------------------------------------------------
    a10 = {0: 1, 1: 1}  # 1 + x
    b10 = {0: 1}        # 1
    k1_ivl = lpoly_ivl(-8, -7)  # x^{-8}
    h0_row = {0: 1}             # 1
    h1_signed = lpoly_div_exact(lpoly_sub(k1_ivl, lpoly_mul(b10, h0_row)), a10)
    assert h1_signed is not None
    # Exact quotient: (x^{-8} - 1)/(1 + x) = sum_{k=-8}^{-1} (-1)^k x^k (8 terms)
    expected_signed = {k: (1 if k % 2 == 0 else -1) for k in range(-8, 0)}
    l1_bad = lpoly_add(lpoly_shift(lpoly_mul(b10, h1_signed), 1), lpoly_mul(a10, h0_row))
    l1_ok, _, _ = lpoly_is_nonempty_ivl(l1_bad)
    checks["signed_one_sided_exists_and_killed_by_L1"] = (
        h1_signed == expected_signed and not l1_ok and any(v < 0 for v in l1_bad.values())
    )
    vals["signedMutantTerms"] = len(h1_signed)

    # ------------------------------------------------------------------
    # Check 4: Exhaustive exact-division verification of Lemma 12
    #          All 1 <= n < N <= 7 and m = 0, 1, 2 (63 parameter cases)
    # ------------------------------------------------------------------
    max_n_big = 7
    max_m = 2
    rp_cases = 0
    rp_tested = 0
    rp_one_sided = 0
    rp_two_sided = 0
    rp_mismatches = 0

    for big_n in range(2, max_n_big + 1):
        for small_n in range(1, big_n):
            delta = big_n - small_n
            big_m = big_n + small_n
            g = gcd(big_n, small_n)
            a_poly = block_step(big_n // g, g)
            b_poly = block_step(small_n // g, g)
            for m in range(0, max_m + 1):
                rp_cases += 1
                x_poly = lpoly_good(0, m, g, big_m)
                bx_poly = lpoly_mul(b_poly, x_poly)
                ax_poly = lpoly_mul(a_poly, x_poly)
                w_len = m * big_m
                lo_win = -big_n - big_m
                hi_win = w_len + big_m
                found: Set[Tuple[int, int, int, int]] = set()
                for aa in range(lo_win, hi_win):
                    for bb in range(aa + 1, hi_win + 1):
                        rp_tested += 1
                        k_ivl = lpoly_ivl(aa, bb)
                        y_poly = lpoly_div_exact(lpoly_sub(k_ivl, bx_poly), a_poly)
                        if y_poly is None:
                            continue
                        rp_one_sided += 1
                        l_poly = lpoly_add(lpoly_shift(lpoly_mul(b_poly, y_poly), delta), ax_poly)
                        is_ivl, cc, dd = lpoly_is_nonempty_ivl(l_poly)
                        if not is_ivl:
                            continue
                        rp_two_sided += 1
                        found.add((aa, bb, cc, dd))
                        # Verify Y matches Lemma 12's exact good polynomial
                        if m == 0:
                            exp_y = lpoly_good(aa, 1, g, big_m)
                            if (bb, cc, dd) != (aa + big_n, aa + delta, aa + big_n) or y_poly != exp_y:
                                rp_mismatches += 1
                        else:
                            expected_map = {
                                (-big_n, w_len, -small_n, w_len): lpoly_good(-big_n, m + 1, g, big_m),
                                (0, w_len, 0, w_len): lpoly_good(small_n, m, g, big_m),
                                (-big_n, w_len - big_n, -small_n, w_len - small_n): lpoly_good(-big_n, m, g, big_m),
                                (0, w_len - big_n, 0, w_len - small_n): lpoly_good(small_n, m - 1, g, big_m),
                            }
                            if (aa, bb, cc, dd) not in expected_map or y_poly != expected_map[(aa, bb, cc, dd)]:
                                rp_mismatches += 1
                # Also verify completeness (every predicted solution was found)
                if m == 0:
                    exp_count = hi_win - big_n + 1 - lo_win
                    if len(found) != exp_count:
                        rp_mismatches += 1
                else:
                    if len(found) != 4:
                        rp_mismatches += 1

    checks["lemma12_exhaustive_division_zero_mismatches"] = (rp_mismatches == 0)
    vals["rpMaxN"] = max_n_big
    vals["rpMaxM"] = max_m
    vals["rpCases"] = rp_cases
    vals["rpTested"] = rp_tested
    vals["rpOneSided"] = rp_one_sided
    vals["rpTwoSided"] = rp_two_sided
    vals["rpMismatches"] = rp_mismatches

    # ------------------------------------------------------------------
    # Check 5: Family of Averkov-Langfeld Corollary 2.6 pairs across n = 1, 2, 3
    #          and higher-width (w >= 4) Corollary 2.6 examples
    # ------------------------------------------------------------------
    family_ok = True
    cor26_widths: Dict[str, int] = {}
    for n in (1, 2, 3):
        t_n = trapezoid(n, n - 1)
        w1 = (-(n + 1), 1)
        w2 = (n, 1)
        # Minimal asymmetric triangle in Z w1 + Z w2: {0, w1, w1 + w2}
        s_min = {(0, 0), w1, (w1[0] + w2[0], w1[1] + w2[1])}
        ok1, kn = direct_sum(s_min, t_n)
        ok2, ln = direct_sum(s_min, neg_set(t_n))
        if not (ok1 and ok2 and is_lattice_convex(kn) and is_lattice_convex(ln)):
            family_ok = False
        if covariogram(kn) != covariogram(ln) or in_equiv_class(ln, kn):
            family_ok = False
        cor26_widths[f"n{n}_tri"] = lattice_width(kn)
        vals[f"cor26N{n}Card"] = len(kn)
        vals[f"cor26N{n}Width"] = lattice_width(kn)

    # Dilated asymmetric triangle 2*S_0 in L gives a Cor 2.6 pair of lattice width >= 4
    w1_1, w2_1 = (-2, 1), (1, 1)
    s_dil = {
        (i * w1_1[0] + j * w2_1[0], i * w1_1[1] + j * w2_1[1])
        for i in range(3)
        for j in range(i + 1)
    }  # 6 points: {0, w1, w1+w2, 2w1, 2w1+w2, 2w1+2w2}
    ok_d1, k_dil = direct_sum(s_dil, t10)
    ok_d2, l_dil = direct_sum(s_dil, neg_set(t10))
    w_dil = lattice_width(k_dil)
    checks["cor26_family_n1_n2_n3_valid"] = family_ok
    checks["cor26_high_width_example"] = (
        ok_d1 and ok_d2
        and is_lattice_convex(k_dil) and is_lattice_convex(l_dil)
        and covariogram(k_dil) == covariogram(l_dil)
        and not in_equiv_class(l_dil, k_dil)
        and w_dil >= 4
    )
    vals["cor26DilCard"] = len(k_dil)
    vals["cor26DilSCard"] = len(s_dil)
    vals["cor26DilWidth"] = w_dil

    # ------------------------------------------------------------------
    # Check 6: Verify shifted-origin example illustrating o in S and L in [L]
    #          necessity: S_shift = {(1,0), (-1,1), (0,2)} not in Z w1 + Z w2
    # ------------------------------------------------------------------
    s_shift = {(1, 0), (-1, 1), (0, 2)}
    ok_sh1, k_sh = direct_sum(s_shift, t10)
    ok_sh2, l_sh = direct_sum(s_shift, neg_set(t10))
    # Lattice Z(-2,1) + Z(1,1) has det = -3: (x, y) in L iff x + 2y === 0 (mod 3).
    # Note (1, 0) has 1 + 0 = 1 != 0 (mod 3), so S_shift is NOT in L!
    checks["origin_shift_remark_verified"] = (
        ok_sh1 and ok_sh2
        and is_lattice_convex(k_sh) and is_lattice_convex(l_sh)
        and covariogram(k_sh) == covariogram(l_sh)
        and not in_equiv_class(l_sh, k_sh)
        and all((x + 2 * y) % 3 != 0 for x, y in s_shift)
    )

    # ------------------------------------------------------------------
    # Check 7: Verify g > 1 non-trivial divisor c | [g]_x example
    #          N=4, n=2, g=2, [g]_x = 1+x, f_T = (1+x)(1+x^2+y), c in {1, 1+x}
    # ------------------------------------------------------------------
    t31 = trapezoid(3, 1)  # N=4, n=2, delta=2, g=2
    s_g2 = {(0, 0), (-4, 1)}
    ok_g2k, k_g2 = direct_sum(s_g2, t31)
    ok_g2l, l_g2 = direct_sum(s_g2, neg_set(t31))
    checks["g_gt_1_divisor_example"] = (
        ok_g2k and ok_g2l
        and is_lattice_convex(k_g2) and is_lattice_convex(l_g2)
        and covariogram(k_g2) == covariogram(l_g2)
        and in_equiv_class(l_g2, k_g2)
    )
    # f_T = (1+x)(1+x^2+y) with [g]_x = 1+x; both divisors c of [g]_x give
    # an RS factorization h1 = c f_S, h2 = f_T / c of (K, L).
    one_px = {(0, 0): 1, (1, 0): 1}
    q_t = {(0, 0): 1, (2, 0): 1, (0, 1): 1}
    f_s, f_k, f_l = poly2_of(s_g2), poly2_of(k_g2), poly2_of(l_g2)
    rs_ok = poly2_mul(one_px, q_t) == poly2_of(t31)
    for c, h2 in [({(0, 0): 1}, poly2_mul(one_px, q_t)), (one_px, q_t)]:
        h1 = poly2_mul(c, f_s)
        rs_ok = (rs_ok and poly2_mul(h1, h2) == f_k
                 and poly2_eq_up_to_monomial(
                     f_l, poly2_mul(h1, poly2_star(h2))))
    checks["g_gt_1_both_rs_factorizations"] = rs_ok
    w_g2 = lattice_width(k_g2)
    checks["g2_example_width_verified"] = (w_g2 == 2)
    vals["g2ExampleCard"] = len(k_g2)
    vals["g2ExampleWidth"] = w_g2

    all_ok = all(checks.values())
    vals["checksTotal"] = len(checks)
    vals["checksPassed"] = sum(1 for v in checks.values() if v)
    if not all_ok:
        failed = [k for k, v in checks.items() if not v]
        raise SystemExit(f"FAILED checks: {failed}")

    em = Emitter()
    aux_keys = {"cor26N1Card", "cor26N1Width"}
    for k, v in vals.items():
        em.emit(k, v, auxiliary=(k in aux_keys))
    for cname, cok in checks.items():
        em.check(cname, cok)
    em.save()


if __name__ == "__main__":
    main()
