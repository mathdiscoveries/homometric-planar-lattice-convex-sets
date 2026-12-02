# Lean-facing claims: homometric planar lattice-convex sets (Theorem W1 and Corollaries W1.2, W1.3, W1.5)

Target `HomometricPlanarLatticeConvexSets`; frozen statements in
`HomometricPlanarLatticeConvexSets/Spec.lean` (6 theorems + 1 registered open
problem `AL12ClassificationConjecture`).

Scope ceiling: classifies every homometric pair `(K, L)` in `K(ℤ²)` admitting a
Rosenblatt–Seymour factorization with a two-dimensional non-centrally-symmetric
width-one factor polygon (`W1(i)-(iii)`), resolves Averkov–Langfeld Questions
2.4 and 2.7 for all pairs with `w(K) ≤ 3` (`W1.2`), forces every non-AL12-Cor-2.6
nontrivially homometric pair to have both RS factor polygons of lattice width
`≥ 2` and `w(K), w(L) ≥ 4` (`W1.3`), and characterizes the `N - n ≥ 2` cofactor
`S` as a lattice parallelogram (`W1.5`). Questions 2.4 and 2.7 in full
generality (both factor polygons of lattice width `≥ 2`, `w(K), w(L) ≥ 4`)
remain open (`AL12ClassificationConjecture`).

## Source

The informal statements are quoted verbatim, line breaks aside, from
`lean/sources/theorem.md` (byte-identical copy of `object/theorem.md`).

## Claims with a Spec theorem (6 of 6 exact in pure-kernel Lean 4)

| claim_id | is_main | informal_statement (verbatim from `lean/sources/theorem.md`) | Spec theorem |
|---|---|---|---|
| W1_i | true | "(i) After one affine automorphism of `Z^2` applied to both `K` and `L`, and translations, there are integers `N > n >= 1` and a finite `S` in `Z^2` such that, with `T = T_{N-1, n-1}`, `K = S ⊕ T` and `L = S ⊕ (-T)` (both sums direct), and, with `g = gcd(N, n)`, up to monomials and a common sign, `h2 = c(x) ([N/g]_{x^g} + y [n/g]_{x^g})` and `h1 = ([g]_x / c(x)) f_S` for some `c in Z[x]` dividing `[g]_x`. These formulas are in the coordinates after the automorphism (applied to `K`, `L`, `h1`, `h2`)." | `theorem_W1_i` |
| W1_ii | true | "(ii) If `L` is not in `[K]`, then `N = n + 1`, `g = 1`, `c = 1`, `h2 = f_T` and `h1 = f_S` are 0/1 (up to monomials and a common sign), and, choosing the translations of (i) so that `o ∈ S`, `(K, L)` is a pair of AL12 Corollary 2.6 with `T = T_{n, n-1}`. In particular `(K, L)` is geometrically constructible." | `theorem_W1_ii` |
| W1_iii | true | "(iii) The same holds with the roles of `h1` and `h2` exchanged (`P = Newt h1` of lattice width one), with `L` replaced by `-L`." | `theorem_W1_iii` |
| W1_2 | true | "If `(K, L)` is nontrivially homometric in `K(Z^2)` and `K` has lattice width at most 3, then up to an affine automorphism of `Z^2` and replacing `L` by an element of `[L]`, `(K, L)` is a pair of AL12 Corollary 2.6." | `corollary_W1_2` |
| W1_3 | true | "A nontrivially homometric pair `(K, L)` in `K(Z^2)` that is not geometrically constructible, or is geometrically constructible but is not, up to an affine automorphism of `Z^2` and replacing `L` by an element of `[L]`, a pair of AL12 Corollary 2.6, has both factor polygons `Newt h1`, `Newt h2` of lattice width at least 2 in every RS factorization; in particular `K` and `L` have lattice width at least 4." | `corollary_W1_3` |
| W1_5 | true | "In the situation of W1(i), if `N - n >= 2` then `S` is a translate of `{i (-N, 1) + j (n, 1) : 0 <= i <= p, 0 <= j <= q}` for some `p, q >= 0`; in particular `L` is in `[K]`." | `corollary_W1_5` |

All six claims are proved in pure-kernel Lean 4 (`{propext, Classical.choice,
Quot.sound}`) with zero external hypotheses (including a full from-scratch Lean
proof of AL12 Corollary 2.6 `(i) ⇒ (ii)` in `Cor26.lean`, plus UFD
Rosenblatt–Seymour factorization in `SmallWidth.lean`). Supporting library
theorems (`corner_quotient_is_set_proof`, `trapezoid_quotient_is_set_proof`,
`width_one_factor_proof`, `small_width_pairs_proof`, `cor26_shape_proof`) are
likewise proved and axiom-checked in `Verify.lean`.

## Registered open problem (`corollary_W1_3` conditional non-vacuity)

- `AL12ClassificationConjecture` (`HomometricPlanarLatticeConvexSets.AL12ClassificationConjecture`):
  every nontrivially homometric pair `(K, L)` in `K(ℤ²)` is geometrically
  constructible and equivalent to an AL12 Corollary 2.6 pair (Averkov & Langfeld,
  *Discrete Comput. Geom.* 48 (2012), arXiv:1011.5530v3, Questions 2.4 and 2.7;
  also *Discrete Comput. Geom.* 56 (2016), arXiv:1412.7676v2, Problem 2.5).
- `Sanity.lean` proves `conditional_corollary_W1_3 : L ↔ ¬ AL12ClassificationConjecture`,
  binding `corollary_W1_3`'s non-vacuity proposition `L` in the kernel to the
  negation of this open problem.

## How the Spec reads each definition and guarded footguns

- `InKZ2 K`: `LatticeConvex K ∧ IsTwoDim (toReal '' K)` (`K = conv(K) ∩ ℤ²` and
  `aff K = ℝ²`).
- `Homometric K L`: literal covariogram equality `∀ u, |K ∩ (K + u)| = |L ∩ (L + u)|`;
  equivalence with `f_K f_K* = f_L f_L*` is proved in `Bridge.lean`.
- `IsDirectSum S T K`: literal unique sum representation `p = s + t`; equivalence
  with `f_K = f_S f_T` is proved in `Bridge.lean`.
- `LatticeWidthLE`/`LatticeWidthGE`/`HasLatticeWidth`: quantified directly over
  primitive `u ∈ ℤ²` (`Int.gcd u.1 u.2 = 1`) with integer differences, avoiding
  `Finset.max'`/`sInf` junk values. Since a linear functional attains its extrema
  on the generators of a convex hull, `w(Newt h) = w(supp h)`.
- `theorem_W1_i` / `theorem_W1_iii`: `a * Nat.gcd N n = N ∧ b * Nat.gcd N n = n`
  avoids `Nat.div`; `c * q = blockPoly (Nat.gcd N n)` avoids polynomial division.
- Guarded `Nat.sub` sites: `trapezoid (N - 1) (n - 1)` is guarded by `1 ≤ n ∧ n < N`
  (or `n + 2 ≤ N`), `trapezoid n (n - 1)` is guarded by `1 ≤ n`, and `w1 k := (-(k : ℤ) - 1, 1)`
  uses integer subtraction.
- Provenance: `Spec.lean` expanded and frozen by Gemini 4 Neon (`family: google`);
  core proofs combine Claude Opus 5.5 (`QuotientPositivity`, `WidthOne`, `SmallWidth`)
  and Gemini 4 Neon (`Cor26*`, `Bridge`, `W1Full`, `Main`, `Sanity*`); blind
  verification seats (`SpecBlind`, `backtranslation`, `lean-auditor-blind`) are
  locked cross-family hosted Anthropic (`claude-opus-5-5-high`, `family: anthropic`).
