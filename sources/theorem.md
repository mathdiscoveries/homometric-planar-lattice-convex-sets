# Frozen statement: homometric-planar-lattice-convex-sets (W1)

Frozen 2026-12-01 by the pod manager from section 0 of
`theoretician/W1-width-one-factor.md` (commit 3159e7a). Changes go through
the pod manager and are logged at the foot of this file. Statement only.

## Definitions

- `K(Z^2)`: the finite subsets `K` of `Z^2` with `K = conv(K) ∩ Z^2`
  (lattice-convex) and `aff K = R^2` (full-dimensional).
- `f_K(x, y) = sum_{(i,j) in K} x^i y^j` in `Z[x^±1, y^±1]`;
  `f*(x, y) = f(1/x, 1/y)`.
- Covariogram `g_K(u) = |K ∩ (K + u)|`. `K, L` are homometric if
  `g_K = g_L`, and nontrivially homometric if moreover `L` is not in
  `[K] = {K + t, -K + t : t in Z^2}`.
- Rosenblatt-Seymour factorization: `g_K = g_L` holds iff
  `f_K = h1 h2` and `f_L = ± h1 h2*` up to monomial factors, for some
  `h1, h2 in Z[x^±1, y^±1]`; any such pair `(h1, h2)` is called an RS
  factorization of the pair. `Newt h` is the Newton polygon.
- Lattice width of a finite `X` in `Z^2`: the minimum over primitive
  `u in Z^2` of `max <u, X> - min <u, X>`.
- `[n]_x = 1 + x + ... + x^(n-1)`. For `k > l >= 0`,
  `T_{k,l} = ({0..k} × {0}) ∪ ({0..l} × {1})`, `f_{T_{k,l}} = [k+1] + y [l+1]`.
- A sum `S + T` is direct (`S ⊕ T`) if every point of it has exactly one
  representation `s + t`. A pair `(K, L)` is geometrically constructible
  if `K = S ⊕ T` and `L = S ⊕ (-T)` up to translation and point
  reflection, for some `S, T` in `Z^2`.

AL12 = G. Averkov, B. Langfeld, *On the reconstruction of planar
lattice-convex sets from the covariogram*, Discrete Comput. Geom. 48
(2012), arXiv:1011.5530v3. AL12 Corollary 2.6 (p. 6; with the standing
hypothesis `o ∈ S ⊆ Z^2` of AL12 Theorem 2.5) characterizes the
nontrivially homometric pairs `(S ⊕ T, S ⊕ (-T))` in `K(Z^2)` with
`T = T_{k,l}`, `S` finite with `o ∈ S`, the sum direct: exactly those
with `k = l + 1`, `S` lattice-convex with respect to the lattice
`Z w1 + Z w2` (`w1 = (-k-1, 1)`, `w2 = (l+1, 1)`), `conv S` a polygon
with every edge parallel to `w1`, `w2` or `w1 + w2`, and `S` not centrally
symmetric. "A pair of AL12 Corollary 2.6" below means such a pair
`(S ⊕ T_{k,l}, S ⊕ (-T_{k,l}))` with `o ∈ S`.

## Theorem W1

Let `K, L in K(Z^2)` be homometric and let `(h1, h2)` be any RS
factorization. Suppose `Q = Newt h2` is two-dimensional, of lattice width
one, and not centrally symmetric. Then:

(i) After one affine automorphism of `Z^2` applied to both `K` and `L`,
and translations, there are integers `N > n >= 1` and a finite `S` in
`Z^2` such that, with `T = T_{N-1, n-1}`,
`K = S ⊕ T` and `L = S ⊕ (-T)` (both sums direct), and, with
`g = gcd(N, n)`, up to monomials and a common sign,
`h2 = c(x) ([N/g]_{x^g} + y [n/g]_{x^g})` and `h1 = ([g]_x / c(x)) f_S`
for some `c in Z[x]` dividing `[g]_x`. These formulas are in the
coordinates after the automorphism (applied to `K`, `L`, `h1`, `h2`).

(ii) If `L` is not in `[K]`, then `N = n + 1`, `g = 1`, `c = 1`,
`h2 = f_T` and `h1 = f_S` are 0/1 (up to monomials and a common sign),
and, choosing the translations of (i) so that `o ∈ S`, `(K, L)` is a pair
of AL12 Corollary 2.6 with `T = T_{n, n-1}`. In particular `(K, L)` is
geometrically constructible.

(iii) The same holds with the roles of `h1` and `h2` exchanged
(`P = Newt h1` of lattice width one), with `L` replaced by `-L`.

No 0/1, positivity, direct-sum or convexity hypothesis is placed on `h1`,
`h2`.

## Corollaries

**W1.2.** If `(K, L)` is nontrivially homometric in `K(Z^2)` and `K` has
lattice width at most 3, then up to an affine automorphism of `Z^2` and
replacing `L` by an element of `[L]`, `(K, L)` is a pair of AL12
Corollary 2.6.

**W1.3.** A nontrivially homometric pair `(K, L)` in `K(Z^2)` that is not
geometrically constructible, or is geometrically constructible but is
not, up to an affine automorphism of `Z^2` and replacing `L` by an element
of `[L]`, a pair of AL12 Corollary 2.6, has both factor
polygons `Newt h1`, `Newt h2` of lattice width at least 2 in every RS
factorization; in particular `K` and `L` have lattice width at least 4.

**W1.5.** In the situation of W1(i), if `N - n >= 2` then `S` is a
translate of `{i (-N, 1) + j (n, 1) : 0 <= i <= p, 0 <= j <= q}` for some
`p, q >= 0`; in particular `L` is in `[K]`.

## Change log

- 2026-12-01: frozen from W1-width-one-factor.md at 3159e7a.
- 2026-12-01 (after blind ticket B0019, 2 blocking reds, both statement
  fidelity, verdict at falsifier-blind/B0019/verdict.md): (1) the quoted
  AL12 Corollary 2.6 now carries AL12 Theorem 2.5's standing hypothesis
  `o ∈ S` and says `conv S` (AL12's bar notation) where it said `S`;
  W1(ii) says the translations are chosen so that `o ∈ S`. (2) W1.3 now
  carries the qualifier "up to an affine automorphism of Z^2 and replacing
  L by an element of [L]", as W1.2 does. Also from the ticket's notes:
  W1(i) names the coordinates of its formulas, W1(ii) inherits "up to
  monomials and a common sign". No mathematical content changed; the
  pod manager made the original transcription errors.
