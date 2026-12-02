/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.Basic.Real.Basic

set_option autoImplicit false

/-!
# Headline statements for planar lattice-convex homometric sets (Theorem W1)

Exact formalization of the main theorem and corollaries:
- `theorem_W1_i` — Theorem W1(i)
- `theorem_W1_ii` — Theorem W1(ii)
- `theorem_W1_iii` — Theorem W1(iii)
- `corollary_W1_2` — Corollary W1.2
- `corollary_W1_3` — Corollary W1.3
- `corollary_W1_5` — Corollary W1.5

Supporting theorems (`corner_quotient_is_set`, `trapezoid_quotient_is_set`,
`cor26_shape`) are proved in the library and axiom-checked in `Verify.lean`.
-/

@[expose] public noncomputable section

namespace HomometricPlanarLatticeConvexSets

open scoped BigOperators

/-- Points of the integer lattice `ℤ²`. -/
abbrev Pt := ℤ × ℤ

/-- Laurent polynomials `ℤ[x^{±1}, y^{±1}]` as the group ring `ℤ[ℤ²]`. -/
abbrev LPoly := AddMonoidAlgebra ℤ Pt

/-- The embedding `ℤ² → ℝ²`. -/
def toReal (p : Pt) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))

/-- `K` is lattice-convex: `K = conv(K) ∩ ℤ²`. -/
def LatticeConvex (K : Finset Pt) : Prop :=
  ∀ p : Pt, toReal p ∈ convexHull ℝ (toReal '' (K : Set Pt)) → p ∈ K

/-- Full-dimensionality in `ℝ²`: `aff P = ℝ²`. -/
def IsTwoDim (P : Set (ℝ × ℝ)) : Prop :=
  affineSpan ℝ P = ⊤

/-- `K ∈ K(ℤ²)`: finite, lattice-convex, and full-dimensional (`aff K = ℝ²`). -/
def InKZ2 (K : Finset Pt) : Prop :=
  LatticeConvex K ∧ IsTwoDim (toReal '' (K : Set Pt))

/-- The generating function `f_K = ∑_{p ∈ K} x^p`. -/
def genFun (K : Finset Pt) : LPoly :=
  ∑ p ∈ K, AddMonoidAlgebra.single p 1

/-- The monomial `x^a y^b` for `p = (a, b)`. -/
def mono (p : Pt) : LPoly := AddMonoidAlgebra.single p 1

/-- The reflection `f ↦ f*`, `f*(x, y) = f(x⁻¹, y⁻¹)`. -/
def refl (f : LPoly) : LPoly := AddMonoidAlgebra.mapDomain (fun p : Pt => -p) f

/-- Translation `K + t`. -/
def translateSet (K : Finset Pt) (t : Pt) : Finset Pt :=
  K.image (· + t)

/-- Point reflection `-K`. -/
def negSet (K : Finset Pt) : Finset Pt :=
  K.image (fun p => -p)

/-- Discrete covariogram `g_K(u) = |K ∩ (K + u)|`. -/
def covariogram (K : Finset Pt) (u : Pt) : ℕ :=
  (K ∩ translateSet K u).card

/-- `K` and `L` are homometric: `g_K = g_L`. -/
def Homometric (K L : Finset Pt) : Prop :=
  ∀ u : Pt, covariogram K u = covariogram L u

/-- `L ∈ [K] = {K + t, -K + t : t ∈ ℤ²}`. -/
def InEquivClass (L K : Finset Pt) : Prop :=
  ∃ t : Pt, L = translateSet K t ∨ L = translateSet (negSet K) t

/-- `K` and `L` are nontrivially homometric: `g_K = g_L` and `L ∉ [K]`. -/
def NontriviallyHomometric (K L : Finset Pt) : Prop :=
  Homometric K L ∧ ¬ InEquivClass L K

/-- Rosenblatt–Seymour factorization: `f_K = h₁ h₂` and `f_L = ± h₁ h₂*` up to
monomial factors. -/
def IsRSFactorization (K L : Finset Pt) (h₁ h₂ : LPoly) : Prop :=
  ∃ (c₁ c₂ : Pt) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
    genFun K = mono c₁ * (h₁ * h₂) ∧
    genFun L = ε • (mono c₂ * (h₁ * refl h₂))

/-- Newton polygon `Newt h = conv(supp h) ⊆ ℝ²`. -/
def newtonPoly (h : LPoly) : Set (ℝ × ℝ) :=
  convexHull ℝ (toReal '' (h.coeff.support : Set Pt))

/-- Central symmetry of a subset of `ℝ²`: `P = c - P` for some `c ∈ ℝ²`. -/
def IsCentrallySymmetricSet (P : Set (ℝ × ℝ)) : Prop :=
  ∃ c : ℝ × ℝ, ∀ x : ℝ × ℝ, x ∈ P ↔ c - x ∈ P

/-- `u ∈ ℤ²` is primitive (`gcd(u₁, u₂) = 1`). -/
def IsPrimitive (u : Pt) : Prop :=
  Int.gcd u.1 u.2 = 1

/-- Lattice width of finite `X ⊆ ℤ²` is at most `w`: some primitive `u ∈ ℤ²` has
`max ⟨u, X⟩ - min ⟨u, X⟩ ≤ w`. -/
def LatticeWidthLE (X : Finset Pt) (w : ℤ) : Prop :=
  ∃ u : Pt, IsPrimitive u ∧
    ∀ p ∈ X, ∀ q ∈ X, u.1 * (p.1 - q.1) + u.2 * (p.2 - q.2) ≤ w

/-- Lattice width of finite `X ⊆ ℤ²` is at least `w`: every primitive `u ∈ ℤ²` has
`max ⟨u, X⟩ - min ⟨u, X⟩ ≥ w`. -/
def LatticeWidthGE (X : Finset Pt) (w : ℤ) : Prop :=
  ∀ u : Pt, IsPrimitive u →
    ∃ p ∈ X, ∃ q ∈ X, w ≤ u.1 * (p.1 - q.1) + u.2 * (p.2 - q.2)

/-- Lattice width of finite `X ⊆ ℤ²` equals `w`. -/
def HasLatticeWidth (X : Finset Pt) (w : ℤ) : Prop :=
  LatticeWidthLE X w ∧ LatticeWidthGE X w

/-- The width-one trapezoid `T_{k,l} = ({0, …, k} × {0}) ∪ ({0, …, l} × {1})`. -/
def trapezoid (k l : ℕ) : Finset Pt :=
  (Finset.range (k + 1)).image (fun i : ℕ => ((i : ℤ), (0 : ℤ))) ∪
    (Finset.range (l + 1)).image (fun i : ℕ => ((i : ℤ), (1 : ℤ)))

/-- The univariate polynomial `[m]_x = 1 + x + … + x^(m-1)` in `ℤ[x]`. -/
def blockPoly (m : ℕ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range m, Polynomial.X ^ i

/-- Embedding `ℤ[x] → ℤ[x^{±1}, y^{±1}]` along the first variable `x`. -/
def polyToLPoly (p : Polynomial ℤ) : LPoly :=
  ∑ i ∈ p.support, AddMonoidAlgebra.single ((i : ℤ), (0 : ℤ)) (p.coeff i)

/-- The Laurent polynomial `[m]_{x^g} = 1 + x^g + … + x^{(m-1)g}` in `ℤ[x^{±1}, y^{±1}]`. -/
def blockXStep (m g : ℕ) : LPoly :=
  ∑ i ∈ Finset.range m, mono (((i * g : ℕ) : ℤ), (0 : ℤ))

/-- Direct sum `K = S ⊕ T`: every `s + t` lies in `K` and every `p ∈ K` has a
unique representation `p = s + t` with `s ∈ S, t ∈ T`. -/
def IsDirectSum (S T K : Finset Pt) : Prop :=
  (∀ s ∈ S, ∀ t ∈ T, s + t ∈ K) ∧
    (∀ p ∈ K, ∃! st : Pt × Pt, st.1 ∈ S ∧ st.2 ∈ T ∧ st.1 + st.2 = p)

/-- Geometrically constructible pair: `K = S ⊕ T` and `L = S ⊕ (-T)` up to
translation and point reflection. -/
def GeometricallyConstructible (K L : Finset Pt) : Prop :=
  ∃ (S T K' L' : Finset Pt),
    InEquivClass K' K ∧ InEquivClass L' L ∧
    IsDirectSum S T K' ∧ IsDirectSum S (negSet T) L'

/-- `w₁ = (-k-1, 1)`. -/
def w1 (k : ℕ) : Pt := (-(k : ℤ) - 1, 1)

/-- `w₂ = (l+1, 1)`. -/
def w2 (l : ℕ) : Pt := ((l : ℤ) + 1, 1)

/-- The lattice `𝕃 = ℤ w₁ + ℤ w₂` of AL12 Theorem 2.5. -/
def tileLattice (k l : ℕ) : Set Pt := {p | ∃ a b : ℤ, p = a • w1 k + b • w2 l}

/-- `S` is lattice-convex with respect to `Λ`: `S ⊆ Λ` and `conv(S) ∩ Λ ⊆ S`. -/
def LatticeConvexWrt (Λ : Set Pt) (S : Finset Pt) : Prop :=
  (S : Set Pt) ⊆ Λ ∧
    ∀ p ∈ Λ, toReal p ∈ convexHull ℝ (toReal '' (S : Set Pt)) → p ∈ S

/-- Real linear form vanishing on direction `w = (a, b)`: `p ↦ b p₁ - a p₂`. -/
def perpForm (w : Pt) (p : ℝ × ℝ) : ℝ := (w.2 : ℝ) * p.1 - (w.1 : ℝ) * p.2

/-- `φ p` lies between the minimum and maximum of `φ` on `S`. -/
def BetweenOn (φ : ℝ × ℝ → ℝ) (S : Finset Pt) (p : ℝ × ℝ) : Prop :=
  (∃ s ∈ S, φ (toReal s) ≤ φ p) ∧ ∃ s ∈ S, φ p ≤ φ (toReal s)

/-- Every edge of the polygon `conv S` is parallel to a direction in `ws`:
`conv S` is the intersection of its supporting slabs in those directions. -/
def EdgesParallelTo (ws : List Pt) (S : Finset Pt) : Prop :=
  ∀ p : ℝ × ℝ, (∀ w ∈ ws, BetweenOn (perpForm w) S p) →
    p ∈ convexHull ℝ (toReal '' (S : Set Pt))

/-- `S` is centrally symmetric: `S = c - S` for some `c ∈ ℤ²`. -/
def CentrallySymmetric (S : Finset Pt) : Prop :=
  ∃ c : Pt, ∀ p : Pt, p ∈ S ↔ c - p ∈ S

/-- `(K, L)` is a pair of AL12 Corollary 2.6 with witness `(n, S)` and
`T = T_{n, n-1}` (`k = n = l + 1`, `o ∈ S`). -/
def IsAL12Cor26PairWith (n : ℕ) (S K L : Finset Pt) : Prop :=
  1 ≤ n ∧ (0 : Pt) ∈ S ∧
    IsDirectSum S (trapezoid n (n - 1)) K ∧
    IsDirectSum S (negSet (trapezoid n (n - 1))) L ∧
    LatticeConvexWrt (tileLattice n (n - 1)) S ∧
    IsTwoDim (convexHull ℝ (toReal '' (S : Set Pt))) ∧
    EdgesParallelTo [w1 n, w2 (n - 1), w1 n + w2 (n - 1)] S ∧
    ¬ CentrallySymmetric S

/-- `(K, L)` is a pair of AL12 Corollary 2.6. -/
def IsAL12Cor26Pair (K L : Finset Pt) : Prop :=
  ∃ (n : ℕ) (S : Finset Pt), IsAL12Cor26PairWith n S K L

/-- `(K, L)` is equivalent to a pair of AL12 Corollary 2.6 up to an affine
automorphism of `ℤ²` and replacing `L` by an element of `[L]`. -/
def EquivToAL12Cor26Pair (K L : Finset Pt) : Prop :=
  ∃ (e : Pt ≃+ Pt) (t : Pt) (L' : Finset Pt),
    InEquivClass L' L ∧
    IsAL12Cor26Pair (translateSet (K.image e) t) (translateSet (L'.image e) t)

/-- The lattice parallelogram `{i (-N, 1) + j (n, 1) : 0 ≤ i ≤ p, 0 ≤ j ≤ q}`
of Corollary W1.5. -/
def parallelogram (N n p q : ℕ) : Finset Pt :=
  ((Finset.range (p + 1)) ×ˢ (Finset.range (q + 1))).image
    (fun ij => (ij.1 : ℤ) • (-(N : ℤ), (1 : ℤ)) + (ij.2 : ℤ) • ((n : ℤ), (1 : ℤ)))

/-- Averkov–Langfeld Questions 2.4 & 2.7 (DCG 2012, arXiv:1011.5530v3): every
nontrivially homometric pair in `K(ℤ²)` is geometrically constructible and
equivalent (up to an affine automorphism of `ℤ²` and replacing `L` by an
element of `[L]`) to a pair of AL12 Corollary 2.6. Registered open problem for
the contrapositive `corollary_W1_3`. -/
def AL12ClassificationConjecture : Prop :=
  ∀ (K L : Finset Pt), InKZ2 K → InKZ2 L → NontriviallyHomometric K L →
    GeometricallyConstructible K L ∧ EquivToAL12Cor26Pair K L

/-- **Theorem W1(i).** Let `K, L ∈ K(ℤ²)` be homometric and let `(h₁, h₂)` be
any RS factorization with `Q = Newt h₂` two-dimensional, of lattice width one,
and not centrally symmetric. After one affine automorphism of `ℤ²` applied to
both `K` and `L` (and to `h₁, h₂`), and translations, there are `N > n ≥ 1` and
a finite `S ⊆ ℤ²` with `K = S ⊕ T_{N-1, n-1}`, `L = S ⊕ (-T_{N-1, n-1})`, and,
with `g = gcd(N, n)`, up to monomials and a common sign,
`h₂ = c(x) ([N/g]_{x^g} + y [n/g]_{x^g})` and `h₁ = ([g]_x / c(x)) f_S` for
some `c ∈ ℤ[x]` dividing `[g]_x`. -/
theorem theorem_W1_i (K L : Finset Pt) (hK : InKZ2 K) (hL : InKZ2 L)
    (hKL : Homometric K L) (h₁ h₂ : LPoly) (hRS : IsRSFactorization K L h₁ h₂)
    (h2d : IsTwoDim (newtonPoly h₂)) (hw1 : HasLatticeWidth h₂.coeff.support 1)
    (hncs : ¬ IsCentrallySymmetricSet (newtonPoly h₂)) :
    ∃ (e : Pt ≃+ Pt) (tK tL : Pt) (N n a b : ℕ) (S : Finset Pt)
      (c q : Polynomial ℤ) (σ : ℤ) (v₁ v₂ : Pt),
      1 ≤ n ∧ n < N ∧
      a * Nat.gcd N n = N ∧ b * Nat.gcd N n = n ∧
      IsDirectSum S (trapezoid (N - 1) (n - 1)) (translateSet (K.image e) tK) ∧
      IsDirectSum S (negSet (trapezoid (N - 1) (n - 1))) (translateSet (L.image e) tL) ∧
      (σ = 1 ∨ σ = -1) ∧ c * q = blockPoly (Nat.gcd N n) ∧
      AddMonoidAlgebra.mapDomain (⇑e) h₂ =
        σ • (mono v₂ * (polyToLPoly c *
          (blockXStep a (Nat.gcd N n) + mono (0, 1) * blockXStep b (Nat.gcd N n)))) ∧
      AddMonoidAlgebra.mapDomain (⇑e) h₁ =
        σ • (mono v₁ * (polyToLPoly q * genFun S)) := by
  sorry

/-- **Theorem W1(ii).** Under the hypotheses of W1, if `L ∉ [K]`, then in (i)
one must have `N = n + 1`, `g = 1`, `c = ±1` (so `c = 1` after absorbing the
sign), `h₂ = f_T` and `h₁ = f_S` up to monomials and a common sign, and,
choosing the translations of (i) so that `o ∈ S`, `(K, L)` is a pair of AL12
Corollary 2.6 with `T = T_{n, n-1}`; in particular `(K, L)` is geometrically
constructible. -/
theorem theorem_W1_ii (K L : Finset Pt) (hK : InKZ2 K) (hL : InKZ2 L)
    (hKL : NontriviallyHomometric K L) (h₁ h₂ : LPoly)
    (hRS : IsRSFactorization K L h₁ h₂) (h2d : IsTwoDim (newtonPoly h₂))
    (hw1 : HasLatticeWidth h₂.coeff.support 1)
    (hncs : ¬ IsCentrallySymmetricSet (newtonPoly h₂)) :
    (∃ (e : Pt ≃+ Pt) (tK tL : Pt) (n : ℕ) (S : Finset Pt) (σ : ℤ) (v₁ v₂ : Pt),
      IsAL12Cor26PairWith n S (translateSet (K.image e) tK) (translateSet (L.image e) tL) ∧
      (σ = 1 ∨ σ = -1) ∧
      AddMonoidAlgebra.mapDomain (⇑e) h₂ = σ • (mono v₂ * genFun (trapezoid n (n - 1))) ∧
      AddMonoidAlgebra.mapDomain (⇑e) h₁ = σ • (mono v₁ * genFun S)) ∧
    GeometricallyConstructible K L ∧
    (∀ (e : Pt ≃+ Pt) (tK tL : Pt) (N n : ℕ) (S : Finset Pt) (c q : Polynomial ℤ),
      1 ≤ n → n < N →
      IsDirectSum S (trapezoid (N - 1) (n - 1)) (translateSet (K.image e) tK) →
      IsDirectSum S (negSet (trapezoid (N - 1) (n - 1))) (translateSet (L.image e) tL) →
      c * q = blockPoly (Nat.gcd N n) →
      N = n + 1 ∧ Nat.gcd N n = 1 ∧ (c = 1 ∨ c = -1)) := by
  sorry

/-- **Theorem W1(iii).** The same holds with the roles of `h₁` and `h₂`
exchanged (`P = Newt h₁` two-dimensional, of lattice width one, and not
centrally symmetric), with `L` replaced by `-L`. -/
theorem theorem_W1_iii (K L : Finset Pt) (hK : InKZ2 K) (hL : InKZ2 L)
    (hKL : Homometric K L) (h₁ h₂ : LPoly) (hRS : IsRSFactorization K L h₁ h₂)
    (h2d : IsTwoDim (newtonPoly h₁)) (hw1 : HasLatticeWidth h₁.coeff.support 1)
    (hncs : ¬ IsCentrallySymmetricSet (newtonPoly h₁)) :
    (∃ (e : Pt ≃+ Pt) (tK tL : Pt) (N n a b : ℕ) (S : Finset Pt)
      (c q : Polynomial ℤ) (σ : ℤ) (v₁ v₂ : Pt),
      1 ≤ n ∧ n < N ∧
      a * Nat.gcd N n = N ∧ b * Nat.gcd N n = n ∧
      IsDirectSum S (trapezoid (N - 1) (n - 1)) (translateSet (K.image e) tK) ∧
      IsDirectSum S (negSet (trapezoid (N - 1) (n - 1)))
        (translateSet ((negSet L).image e) tL) ∧
      (σ = 1 ∨ σ = -1) ∧ c * q = blockPoly (Nat.gcd N n) ∧
      AddMonoidAlgebra.mapDomain (⇑e) h₁ =
        σ • (mono v₁ * (polyToLPoly c *
          (blockXStep a (Nat.gcd N n) + mono (0, 1) * blockXStep b (Nat.gcd N n)))) ∧
      AddMonoidAlgebra.mapDomain (⇑e) h₂ =
        σ • (mono v₂ * (polyToLPoly q * genFun S))) ∧
    (¬ InEquivClass L K →
      (∃ (e : Pt ≃+ Pt) (tK tL : Pt) (n : ℕ) (S : Finset Pt) (σ : ℤ) (v₁ v₂ : Pt),
        IsAL12Cor26PairWith n S (translateSet (K.image e) tK)
          (translateSet ((negSet L).image e) tL) ∧
        (σ = 1 ∨ σ = -1) ∧
        AddMonoidAlgebra.mapDomain (⇑e) h₁ = σ • (mono v₁ * genFun (trapezoid n (n - 1))) ∧
        AddMonoidAlgebra.mapDomain (⇑e) h₂ = σ • (mono v₂ * genFun S)) ∧
      GeometricallyConstructible K L ∧
      (∀ (e : Pt ≃+ Pt) (tK tL : Pt) (N n : ℕ) (S : Finset Pt) (c q : Polynomial ℤ),
        1 ≤ n → n < N →
        IsDirectSum S (trapezoid (N - 1) (n - 1)) (translateSet (K.image e) tK) →
        IsDirectSum S (negSet (trapezoid (N - 1) (n - 1)))
          (translateSet ((negSet L).image e) tL) →
        c * q = blockPoly (Nat.gcd N n) →
        N = n + 1 ∧ Nat.gcd N n = 1 ∧ (c = 1 ∨ c = -1))) := by
  sorry

/-- **Corollary W1.2.** If `(K, L)` is nontrivially homometric in `K(ℤ²)` and
`K` has lattice width at most `3`, then up to an affine automorphism of `ℤ²`
and replacing `L` by an element of `[L]`, `(K, L)` is a pair of AL12
Corollary 2.6. -/
theorem corollary_W1_2 (K L : Finset Pt) (hK : InKZ2 K) (hL : InKZ2 L)
    (hKL : NontriviallyHomometric K L) (hw : LatticeWidthLE K 3) :
    EquivToAL12Cor26Pair K L := by
  sorry

/-- **Corollary W1.3.** A nontrivially homometric pair `(K, L)` in `K(ℤ²)` that
is not geometrically constructible, or is geometrically constructible but is
not (up to an affine automorphism of `ℤ²` and replacing `L` by an element of
`[L]`) a pair of AL12 Corollary 2.6, has both factor polygons `Newt h₁`,
`Newt h₂` of lattice width at least `2` in every RS factorization; in
particular `K` and `L` have lattice width at least `4`. -/
theorem corollary_W1_3 (K L : Finset Pt) (hK : InKZ2 K) (hL : InKZ2 L)
    (hKL : NontriviallyHomometric K L)
    (hnot : ¬ GeometricallyConstructible K L ∨
      (GeometricallyConstructible K L ∧ ¬ EquivToAL12Cor26Pair K L)) :
    (∀ h₁ h₂ : LPoly, IsRSFactorization K L h₁ h₂ →
      LatticeWidthGE h₁.coeff.support 2 ∧ LatticeWidthGE h₂.coeff.support 2) ∧
    LatticeWidthGE K 4 ∧ LatticeWidthGE L 4 := by
  sorry

/-- **Corollary W1.5.** In the situation of W1(i), if `N - n ≥ 2`, then `S` is
a translate of `{i (-N, 1) + j (n, 1) : 0 ≤ i ≤ p, 0 ≤ j ≤ q}` for some
`p, q ≥ 0`; in particular `L ∈ [K]`. -/
theorem corollary_W1_5 (K L : Finset Pt) (hK : InKZ2 K) (hL : InKZ2 L)
    (N n : ℕ) (hn : 1 ≤ n) (hNn : n + 2 ≤ N) (S : Finset Pt)
    (hKS : IsDirectSum S (trapezoid (N - 1) (n - 1)) K)
    (hLS : IsDirectSum S (negSet (trapezoid (N - 1) (n - 1))) L) :
    (∃ (t : Pt) (p q : ℕ), S = translateSet (parallelogram N n p q) t) ∧
    InEquivClass L K := by
  sorry

end HomometricPlanarLatticeConvexSets
