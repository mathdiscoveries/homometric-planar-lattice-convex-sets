/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HomometricPlanarLatticeConvexSets.Defs
public import HomometricPlanarLatticeConvexSets.Bridge
public import HomometricPlanarLatticeConvexSets.Cor26
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Concrete witnesses for `Sanity.lean`

Provides verified finite witnesses (`T10_wit`, `T20_wit`, `S0_wit`, `K0_wit`,
`L0_wit`) used by the affirmative, negative, and non-vacuity checks in
`Sanity.lean`.
-/

@[expose] public noncomputable section

namespace HomometricPlanarLatticeConvexSets

open scoped BigOperators

/-- Helper: if a real linear functional `a * x + b * y` is bounded above by `c`
on every point of `K`, it is bounded above by `c` on `convexHull ℝ (toReal '' K)`. -/
theorem linear_le_of_mem_convexHull {K : Finset Pt} {a b c : ℝ}
    (hK : ∀ q ∈ K, a * (q.1 : ℝ) + b * (q.2 : ℝ) ≤ c)
    {x : ℝ × ℝ} (hx : x ∈ convexHull ℝ (toReal '' (K : Set Pt))) :
    a * x.1 + b * x.2 ≤ c := by
  have hsub : toReal '' (K : Set Pt) ⊆ {y : ℝ × ℝ | a * y.1 + b * y.2 ≤ c} := by
    rintro y ⟨q, hq, rfl⟩
    exact hK q (Finset.mem_coe.mp hq)
  have hconv : Convex ℝ {y : ℝ × ℝ | a * y.1 + b * y.2 ≤ c} := by
    intro y₁ hy₁ y₂ hy₂ t₁ t₂ ht₁ ht₂ hsum
    change a * (t₁ * y₁.1 + t₂ * y₂.1) + b * (t₁ * y₁.2 + t₂ * y₂.2) ≤ c
    have h1 : t₁ * (a * y₁.1 + b * y₁.2) ≤ t₁ * c := mul_le_mul_of_nonneg_left hy₁ ht₁
    have h2 : t₂ * (a * y₂.1 + b * y₂.2) ≤ t₂ * c := mul_le_mul_of_nonneg_left hy₂ ht₂
    have h3 : t₁ * c + t₂ * c = c := by linear_combination c * hsum
    linarith
  exact convexHull_min hsub hconv hx

/-- Helper: if `p₀, p₁, p₂ ∈ K` have `det(p₁ - p₀, p₂ - p₀) ≠ 0`, then
`IsTwoDim (toReal '' K)`. -/
theorem isTwoDim_of_three_pts {K : Finset Pt} {p₀ p₁ p₂ : Pt}
    (h0 : p₀ ∈ K) (h1 : p₁ ∈ K) (h2 : p₂ ∈ K)
    (hdet : (p₁.1 - p₀.1) * (p₂.2 - p₀.2) - (p₁.2 - p₀.2) * (p₂.1 - p₀.1) ≠ 0) :
    IsTwoDim (toReal '' (K : Set Pt)) := by
  have htr : IsTwoDim (convexHull ℝ (toReal '' ((translateSet K (-p₀) : Finset Pt) : Set Pt))) := by
    refine isTwoDim_of_det_ne_zero
      (Finset.mem_image.mpr ⟨p₀, h0, by abel⟩)
      (Finset.mem_image.mpr ⟨p₁, h1, rfl⟩)
      (Finset.mem_image.mpr ⟨p₂, h2, rfl⟩) ?_
    simpa [sub_eq_add_neg] using hdet
  have hspan : IsTwoDim (toReal '' ((translateSet K (-p₀) : Finset Pt) : Set Pt)) := by
    unfold IsTwoDim at htr ⊢
    rwa [affineSpan_convexHull] at htr
  have hback := isTwoDim_translateSet p₀ hspan
  rwa [translateSet_add, neg_add_cancel, translateSet_zero] at hback

/-- Standard unit corner `T_{1,0} = {(0,0), (1,0), (0,1)}`. -/
def T10_wit : Finset Pt := trapezoid 1 0

theorem T10_wit_eq : T10_wit = {((0 : ℤ), (0 : ℤ)), (1, 0), (0, 1)} := by decide

theorem inKZ2_T10_wit : InKZ2 T10_wit := by
  constructor
  · intro p hp
    have h1 := linear_le_of_mem_convexHull (K := T10_wit) (a := -1) (b := 0) (c := 0)
      (by intro q hq; rw [T10_wit_eq] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl <;> norm_num) hp
    have h2 := linear_le_of_mem_convexHull (K := T10_wit) (a := 0) (b := -1) (c := 0)
      (by intro q hq; rw [T10_wit_eq] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl <;> norm_num) hp
    have h3 := linear_le_of_mem_convexHull (K := T10_wit) (a := 1) (b := 1) (c := 1)
      (by intro q hq; rw [T10_wit_eq] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl <;> norm_num) hp
    simp only [toReal] at h1 h2 h3
    have hx : (0 : ℤ) ≤ p.1 := by exact_mod_cast (by linarith : (0 : ℝ) ≤ (p.1 : ℝ))
    have hy : (0 : ℤ) ≤ p.2 := by exact_mod_cast (by linarith : (0 : ℝ) ≤ (p.2 : ℝ))
    have hxy : p.1 + p.2 ≤ 1 := by exact_mod_cast (by push_cast; linarith : ((p.1 + p.2 : ℤ) : ℝ) ≤ 1)
    rw [T10_wit_eq]
    rcases p with ⟨x, y⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  · refine isTwoDim_of_three_pts (p₀ := (0, 0)) (p₁ := (1, 0)) (p₂ := (0, 1))
      (by decide) (by decide) (by decide) (by norm_num)

theorem hasLatticeWidth_T10_wit : HasLatticeWidth T10_wit 1 := by
  constructor
  · refine ⟨(0, 1), by unfold IsPrimitive; decide, fun p hp q hq => ?_⟩
    rw [T10_wit_eq] at hp hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> omega
  · intro u hu
    have hne : u ≠ 0 := isPrimitive_ne_zero hu
    by_cases h1 : u.1 ≠ 0
    · by_cases hpos : 0 < u.1
      · exact ⟨(1, 0), by decide, (0, 0), by decide, by omega⟩
      · exact ⟨(0, 0), by decide, (1, 0), by decide, by omega⟩
    · push Not at h1
      have h2 : u.2 ≠ 0 := fun h => hne (Prod.ext h1 h)
      by_cases hpos : 0 < u.2
      · exact ⟨(0, 1), by decide, (0, 0), by decide, by omega⟩
      · exact ⟨(0, 0), by decide, (0, 1), by decide, by omega⟩

theorem not_centrallySymmetric_newtonPoly_T10 :
    ¬ IsCentrallySymmetricSet (newtonPoly (genFun T10_wit)) := by
  rintro ⟨c, hc⟩
  have hsupp : (genFun T10_wit).coeff.support = T10_wit := by
    ext p; simp [Finsupp.mem_support_iff, coeff_genFun]
  have hmem : ∀ p ∈ T10_wit, toReal p ∈ newtonPoly (genFun T10_wit) := fun p hp =>
    subset_convexHull ℝ _ ⟨p, Finset.mem_coe.mpr (hsupp.symm ▸ hp), rfl⟩
  have hbd : ∀ x ∈ newtonPoly (genFun T10_wit), 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1 := by
    intro x hx
    unfold newtonPoly at hx
    rw [hsupp] at hx
    have h1 := linear_le_of_mem_convexHull (K := T10_wit) (a := -1) (b := 0) (c := 0)
      (by intro q hq; rw [T10_wit_eq] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl <;> norm_num) hx
    have h2 := linear_le_of_mem_convexHull (K := T10_wit) (a := 0) (b := -1) (c := 0)
      (by intro q hq; rw [T10_wit_eq] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl <;> norm_num) hx
    have h3 := linear_le_of_mem_convexHull (K := T10_wit) (a := 1) (b := 1) (c := 1)
      (by intro q hq; rw [T10_wit_eq] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl <;> norm_num) hx
    exact ⟨by linarith, by linarith, by linarith⟩
  have b0 := hbd (c - toReal (0, 0)) ((hc (toReal (0, 0))).mp (hmem (0, 0) (by decide)))
  have b1 := hbd (c - toReal (1, 0)) ((hc (toReal (1, 0))).mp (hmem (1, 0) (by decide)))
  have b2 := hbd (c - toReal (0, 1)) ((hc (toReal (0, 1))).mp (hmem (0, 1) (by decide)))
  simp only [toReal, Prod.fst_sub, Prod.snd_sub, Int.cast_zero, Int.cast_one] at b0 b1 b2
  linarith

/-- Concrete 4-point triangle `T_{2,0}` for `corollary_W1_5` (`N = 3, n = 1`). -/
def T20_wit : Finset Pt := trapezoid 2 0

theorem T20_wit_eq : T20_wit = {((0 : ℤ), (0 : ℤ)), (1, 0), (2, 0), (0, 1)} := by decide

theorem inKZ2_T20_wit : InKZ2 T20_wit := by
  constructor
  · intro p hp
    have h1 := linear_le_of_mem_convexHull (K := T20_wit) (a := -1) (b := 0) (c := 0)
      (by intro q hq; rw [T20_wit_eq] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl <;> norm_num) hp
    have h2 := linear_le_of_mem_convexHull (K := T20_wit) (a := 0) (b := -1) (c := 0)
      (by intro q hq; rw [T20_wit_eq] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl <;> norm_num) hp
    have h3 := linear_le_of_mem_convexHull (K := T20_wit) (a := 1) (b := 2) (c := 2)
      (by intro q hq; rw [T20_wit_eq] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl <;> norm_num) hp
    simp only [toReal] at h1 h2 h3
    have hx : (0 : ℤ) ≤ p.1 := by exact_mod_cast (by linarith : (0 : ℝ) ≤ (p.1 : ℝ))
    have hy : (0 : ℤ) ≤ p.2 := by exact_mod_cast (by linarith : (0 : ℝ) ≤ (p.2 : ℝ))
    have hxy : p.1 + 2 * p.2 ≤ 2 := by exact_mod_cast (by push_cast; linarith : ((p.1 + 2 * p.2 : ℤ) : ℝ) ≤ 2)
    rw [T20_wit_eq]
    rcases p with ⟨x, y⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  · refine isTwoDim_of_three_pts (p₀ := (0, 0)) (p₁ := (1, 0)) (p₂ := (0, 1))
      (by decide) (by decide) (by decide) (by norm_num)

/-- Smallest AL12 Corollary 2.6 witness `S₀ = {(0,0), (-2,1), (-1,2)}`,
`K₀ = S₀ ⊕ T_{1,0}`, `L₀ = S₀ ⊕ (-T_{1,0})`. -/
def S0_wit : Finset Pt := {((0 : ℤ), (0 : ℤ)), (-2, 1), (-1, 2)}

def K0_wit : Finset Pt :=
  {((0 : ℤ), (0 : ℤ)), (1, 0), (0, 1), (-2, 1), (-1, 1), (-2, 2), (-1, 2), (0, 2), (-1, 3)}

def L0_wit : Finset Pt :=
  {((0 : ℤ), (0 : ℤ)), (-1, 0), (0, -1), (-2, 1), (-3, 1), (-2, 0), (-1, 2), (-2, 2), (-1, 1)}

theorem directSum_K0_wit : IsDirectSum S0_wit T10_wit K0_wit := by
  constructor
  · intro s hs t ht
    rw [T10_wit_eq] at ht
    simp only [S0_wit, Finset.mem_insert, Finset.mem_singleton] at hs ht
    rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;> decide
  · intro p hp
    simp only [K0_wit, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨((0, 0), (0, 0)), by decide, ?_⟩
      rintro ⟨s, t⟩ ⟨hs, ht, hsum⟩; rw [T10_wit_eq] at ht
      simp only [S0_wit, Finset.mem_insert, Finset.mem_singleton] at hs ht
      rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;> simp_all
    · refine ⟨((0, 0), (1, 0)), by decide, ?_⟩
      rintro ⟨s, t⟩ ⟨hs, ht, hsum⟩; rw [T10_wit_eq] at ht
      simp only [S0_wit, Finset.mem_insert, Finset.mem_singleton] at hs ht
      rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;> simp_all
    · refine ⟨((0, 0), (0, 1)), by decide, ?_⟩
      rintro ⟨s, t⟩ ⟨hs, ht, hsum⟩; rw [T10_wit_eq] at ht
      simp only [S0_wit, Finset.mem_insert, Finset.mem_singleton] at hs ht
      rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;> simp_all
    · refine ⟨((-2, 1), (0, 0)), by decide, ?_⟩
      rintro ⟨s, t⟩ ⟨hs, ht, hsum⟩; rw [T10_wit_eq] at ht
      simp only [S0_wit, Finset.mem_insert, Finset.mem_singleton] at hs ht
      rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;> simp_all
    · refine ⟨((-2, 1), (1, 0)), by decide, ?_⟩
      rintro ⟨s, t⟩ ⟨hs, ht, hsum⟩; rw [T10_wit_eq] at ht
      simp only [S0_wit, Finset.mem_insert, Finset.mem_singleton] at hs ht
      rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;> simp_all
    · refine ⟨((-2, 1), (0, 1)), by decide, ?_⟩
      rintro ⟨s, t⟩ ⟨hs, ht, hsum⟩; rw [T10_wit_eq] at ht
      simp only [S0_wit, Finset.mem_insert, Finset.mem_singleton] at hs ht
      rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;> simp_all
    · refine ⟨((-1, 2), (0, 0)), by decide, ?_⟩
      rintro ⟨s, t⟩ ⟨hs, ht, hsum⟩; rw [T10_wit_eq] at ht
      simp only [S0_wit, Finset.mem_insert, Finset.mem_singleton] at hs ht
      rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;> simp_all
    · refine ⟨((-1, 2), (1, 0)), by decide, ?_⟩
      rintro ⟨s, t⟩ ⟨hs, ht, hsum⟩; rw [T10_wit_eq] at ht
      simp only [S0_wit, Finset.mem_insert, Finset.mem_singleton] at hs ht
      rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;> simp_all
    · refine ⟨((-1, 2), (0, 1)), by decide, ?_⟩
      rintro ⟨s, t⟩ ⟨hs, ht, hsum⟩; rw [T10_wit_eq] at ht
      simp only [S0_wit, Finset.mem_insert, Finset.mem_singleton] at hs ht
      rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;> simp_all

theorem negT10_wit_eq : negSet T10_wit = {((0 : ℤ), (0 : ℤ)), (-1, 0), (0, -1)} := by decide

theorem directSum_L0_wit : IsDirectSum S0_wit (negSet T10_wit) L0_wit := by
  constructor
  · intro s hs t ht
    rw [negT10_wit_eq] at ht
    simp only [S0_wit, Finset.mem_insert, Finset.mem_singleton] at hs ht
    rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;> decide
  · intro p hp
    simp only [L0_wit, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨((0, 0), (0, 0)), by decide, ?_⟩
      rintro ⟨s, t⟩ ⟨hs, ht, hsum⟩; rw [negT10_wit_eq] at ht
      simp only [S0_wit, Finset.mem_insert, Finset.mem_singleton] at hs ht
      rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;> simp_all
    · refine ⟨((0, 0), (-1, 0)), by decide, ?_⟩
      rintro ⟨s, t⟩ ⟨hs, ht, hsum⟩; rw [negT10_wit_eq] at ht
      simp only [S0_wit, Finset.mem_insert, Finset.mem_singleton] at hs ht
      rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;> simp_all
    · refine ⟨((0, 0), (0, -1)), by decide, ?_⟩
      rintro ⟨s, t⟩ ⟨hs, ht, hsum⟩; rw [negT10_wit_eq] at ht
      simp only [S0_wit, Finset.mem_insert, Finset.mem_singleton] at hs ht
      rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;> simp_all
    · refine ⟨((-2, 1), (0, 0)), by decide, ?_⟩
      rintro ⟨s, t⟩ ⟨hs, ht, hsum⟩; rw [negT10_wit_eq] at ht
      simp only [S0_wit, Finset.mem_insert, Finset.mem_singleton] at hs ht
      rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;> simp_all
    · refine ⟨((-2, 1), (-1, 0)), by decide, ?_⟩
      rintro ⟨s, t⟩ ⟨hs, ht, hsum⟩; rw [negT10_wit_eq] at ht
      simp only [S0_wit, Finset.mem_insert, Finset.mem_singleton] at hs ht
      rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;> simp_all
    · refine ⟨((-2, 1), (0, -1)), by decide, ?_⟩
      rintro ⟨s, t⟩ ⟨hs, ht, hsum⟩; rw [negT10_wit_eq] at ht
      simp only [S0_wit, Finset.mem_insert, Finset.mem_singleton] at hs ht
      rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;> simp_all
    · refine ⟨((-1, 2), (0, 0)), by decide, ?_⟩
      rintro ⟨s, t⟩ ⟨hs, ht, hsum⟩; rw [negT10_wit_eq] at ht
      simp only [S0_wit, Finset.mem_insert, Finset.mem_singleton] at hs ht
      rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;> simp_all
    · refine ⟨((-1, 2), (-1, 0)), by decide, ?_⟩
      rintro ⟨s, t⟩ ⟨hs, ht, hsum⟩; rw [negT10_wit_eq] at ht
      simp only [S0_wit, Finset.mem_insert, Finset.mem_singleton] at hs ht
      rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;> simp_all
    · refine ⟨((-1, 2), (0, -1)), by decide, ?_⟩
      rintro ⟨s, t⟩ ⟨hs, ht, hsum⟩; rw [negT10_wit_eq] at ht
      simp only [S0_wit, Finset.mem_insert, Finset.mem_singleton] at hs ht
      rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;> simp_all

theorem inKZ2_K0_wit : InKZ2 K0_wit := by
  constructor
  · intro p hp
    have h1 := linear_le_of_mem_convexHull (K := K0_wit) (a := 0) (b := -1) (c := 0)
      (by intro q hq; simp only [K0_wit, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) hp
    have h2 := linear_le_of_mem_convexHull (K := K0_wit) (a := -1) (b := 0) (c := 2)
      (by intro q hq; simp only [K0_wit, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) hp
    have h3 := linear_le_of_mem_convexHull (K := K0_wit) (a := 2) (b := 1) (c := 2)
      (by intro q hq; simp only [K0_wit, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) hp
    have h4 := linear_le_of_mem_convexHull (K := K0_wit) (a := 1) (b := 1) (c := 2)
      (by intro q hq; simp only [K0_wit, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) hp
    have h5 := linear_le_of_mem_convexHull (K := K0_wit) (a := -1) (b := 1) (c := 4)
      (by intro q hq; simp only [K0_wit, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) hp
    have h6 := linear_le_of_mem_convexHull (K := K0_wit) (a := -1) (b := -2) (c := 0)
      (by intro q hq; simp only [K0_wit, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) hp
    simp only [toReal] at h1 h2 h3 h4 h5 h6
    have i1 : (0 : ℤ) ≤ p.2 := by exact_mod_cast (by linarith : (0 : ℝ) ≤ (p.2 : ℝ))
    have i2 : -2 ≤ p.1 := by exact_mod_cast (by linarith : (-2 : ℝ) ≤ (p.1 : ℝ))
    have i3 : 2 * p.1 + p.2 ≤ 2 := by exact_mod_cast (by push_cast; linarith : ((2 * p.1 + p.2 : ℤ) : ℝ) ≤ 2)
    have i4 : p.1 + p.2 ≤ 2 := by exact_mod_cast (by push_cast; linarith : ((p.1 + p.2 : ℤ) : ℝ) ≤ 2)
    have i5 : p.2 - p.1 ≤ 4 := by exact_mod_cast (by push_cast; linarith : ((p.2 - p.1 : ℤ) : ℝ) ≤ 4)
    have i6 : 0 ≤ p.1 + 2 * p.2 := by exact_mod_cast (by push_cast; linarith : (0 : ℝ) ≤ ((p.1 + 2 * p.2 : ℤ) : ℝ))
    rcases p with ⟨x, y⟩
    simp only [K0_wit, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  · refine isTwoDim_of_three_pts (p₀ := (0, 0)) (p₁ := (1, 0)) (p₂ := (0, 1))
      (by decide) (by decide) (by decide) (by norm_num)

theorem inKZ2_L0_wit : InKZ2 L0_wit := by
  constructor
  · intro p hp
    have h1 := linear_le_of_mem_convexHull (K := L0_wit) (a := 0) (b := 1) (c := 2)
      (by intro q hq; simp only [L0_wit, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) hp
    have h2 := linear_le_of_mem_convexHull (K := L0_wit) (a := 1) (b := 0) (c := 0)
      (by intro q hq; simp only [L0_wit, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) hp
    have h3 := linear_le_of_mem_convexHull (K := L0_wit) (a := -1) (b := -2) (c := 2)
      (by intro q hq; simp only [L0_wit, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) hp
    have h4 := linear_le_of_mem_convexHull (K := L0_wit) (a := -1) (b := -1) (c := 2)
      (by intro q hq; simp only [L0_wit, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) hp
    have h5 := linear_le_of_mem_convexHull (K := L0_wit) (a := -1) (b := 1) (c := 4)
      (by intro q hq; simp only [L0_wit, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) hp
    have h6 := linear_le_of_mem_convexHull (K := L0_wit) (a := 2) (b := 1) (c := 0)
      (by intro q hq; simp only [L0_wit, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) hp
    simp only [toReal] at h1 h2 h3 h4 h5 h6
    have i1 : p.2 ≤ 2 := by exact_mod_cast (by linarith : (p.2 : ℝ) ≤ 2)
    have i2 : p.1 ≤ 0 := by exact_mod_cast (by linarith : (p.1 : ℝ) ≤ 0)
    have i3 : -2 ≤ p.1 + 2 * p.2 := by exact_mod_cast (by push_cast; linarith : (-2 : ℝ) ≤ ((p.1 + 2 * p.2 : ℤ) : ℝ))
    have i4 : -2 ≤ p.1 + p.2 := by exact_mod_cast (by push_cast; linarith : (-2 : ℝ) ≤ ((p.1 + p.2 : ℤ) : ℝ))
    have i5 : p.2 - p.1 ≤ 4 := by exact_mod_cast (by push_cast; linarith : ((p.2 - p.1 : ℤ) : ℝ) ≤ 4)
    have i6 : 2 * p.1 + p.2 ≤ 0 := by exact_mod_cast (by push_cast; linarith : ((2 * p.1 + p.2 : ℤ) : ℝ) ≤ 0)
    rcases p with ⟨x, y⟩
    simp only [L0_wit, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  · refine isTwoDim_of_three_pts (p₀ := (0, 0)) (p₁ := (-1, 0)) (p₂ := (0, -1))
      (by decide) (by decide) (by decide) (by norm_num)

theorem homometric_K0_L0_wit : Homometric K0_wit L0_wit := by
  rw [homometric_iff_poly]
  unfold HomometricPoly
  have hK := (isDirectSum_iff_genFun _ _ _).mp directSum_K0_wit
  have hL := (isDirectSum_iff_genFun _ _ _).mp directSum_L0_wit
  rw [genFun_negSet] at hL
  rw [hK, hL, refl_mul, refl_mul, refl_refl]
  ring

theorem not_inEquivClass_L0_K0_wit : ¬ InEquivClass L0_wit K0_wit := by
  rintro ⟨⟨tx, ty⟩, h | h⟩
  · -- `L0_wit = translateSet K0_wit (tx, ty)`: compare min x (`-3` vs `-2`) and min y (`-1` vs `0`)
    have hmem : ∀ p ∈ K0_wit, (p.1 + tx, p.2 + ty) ∈ L0_wit := fun p hp => by
      rw [h]; exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
    have hmem' : ∀ q ∈ L0_wit, ∃ p ∈ K0_wit, p.1 + tx = q.1 ∧ p.2 + ty = q.2 := fun q hq => by
      rw [h] at hq; obtain ⟨p, hp, hpq⟩ := Finset.mem_image.mp hq
      exact ⟨p, hp, congrArg Prod.fst hpq, congrArg Prod.snd hpq⟩
    have htx1 : -2 + tx ≥ -3 := by
      have := hmem (-2, 1) (by decide)
      simp only [L0_wit, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at this; omega
    have htx2 : ∃ p ∈ K0_wit, p.1 + tx = -3 ∧ p.2 + ty = 1 := hmem' (-3, 1) (by decide)
    rcases htx2 with ⟨p, hp, hpx, _⟩
    have hp1 : -2 ≤ p.1 := by
      simp only [K0_wit, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hty1 : 0 + ty ≥ -1 := by
      have := hmem (0, 0) (by decide)
      simp only [L0_wit, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at this; omega
    have hty2 : ∃ p ∈ K0_wit, p.1 + tx = 0 ∧ p.2 + ty = -1 := hmem' (0, -1) (by decide)
    rcases hty2 with ⟨q, hq, _, hqy⟩
    have hq2 : 0 ≤ q.2 := by
      simp only [K0_wit, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have htx : tx = -1 := by omega
    have hty : ty = -1 := by omega
    have hbad := hmem (0, 0) (by decide)
    rw [htx, hty] at hbad
    exact absurd hbad (by decide)
  · -- `L0_wit = translateSet (negSet K0_wit) (tx, ty)`: `max x(K0)=1, min x(L0)=-3 => tx=-2`,
    -- `max y(K0)=3, min y(L0)=-1 => ty=2`, then `(1,0) ∈ K0` gives `(-3,2) ∈ L0`, false!
    have hmem : ∀ p ∈ K0_wit, (-p.1 + tx, -p.2 + ty) ∈ L0_wit := fun p hp => by
      rw [h]; exact Finset.mem_image.mpr ⟨-p, Finset.mem_image.mpr ⟨p, hp, rfl⟩, rfl⟩
    have hmem' : ∀ q ∈ L0_wit, ∃ p ∈ K0_wit, -p.1 + tx = q.1 ∧ -p.2 + ty = q.2 := fun q hq => by
      rw [h] at hq
      obtain ⟨r, hr, hrq⟩ := Finset.mem_image.mp hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
      exact ⟨p, hp, congrArg Prod.fst hrq, congrArg Prod.snd hrq⟩
    have htx1 : -1 + tx ≥ -3 := by
      have := hmem (1, 0) (by decide)
      simp only [L0_wit, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at this; omega
    obtain ⟨p, hp, hpx, _⟩ := hmem' (-3, 1) (by decide)
    have hp1 : p.1 ≤ 1 := by
      simp only [K0_wit, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hty1 : -3 + ty ≥ -1 := by
      have := hmem (-1, 3) (by decide)
      simp only [L0_wit, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at this; omega
    obtain ⟨q, hq, _, hqy⟩ := hmem' (0, -1) (by decide)
    have hq2 : q.2 ≤ 3 := by
      simp only [K0_wit, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have htx : tx = -2 := by omega
    have hty : ty = 2 := by omega
    have hbad := hmem (1, 0) (by decide)
    rw [htx, hty] at hbad
    exact absurd hbad (by decide)

theorem nontriv_K0_L0_wit : NontriviallyHomometric K0_wit L0_wit :=
  ⟨homometric_K0_L0_wit, not_inEquivClass_L0_K0_wit⟩

theorem isRS_K0_L0_wit : IsRSFactorization K0_wit L0_wit (genFun S0_wit) (genFun T10_wit) := by
  refine ⟨0, 0, 1, Or.inl rfl, ?_, ?_⟩
  · rw [mono_zero, one_mul]
    exact (isDirectSum_iff_genFun _ _ _).mp directSum_K0_wit
  · rw [one_smul, mono_zero, one_mul, ← genFun_negSet]
    exact (isDirectSum_iff_genFun _ _ _).mp directSum_L0_wit

theorem isAL12Cor26PairWith_K0_L0_wit : IsAL12Cor26PairWith 1 S0_wit K0_wit L0_wit := by
  have hnt_gf : (¬ ∃ v : Pt, genFun L0_wit = mono v * genFun K0_wit) ∧
      ¬ ∃ v : Pt, genFun L0_wit = mono v * refl (genFun K0_wit) := by
    have h := not_inEquivClass_L0_K0_wit
    rwa [inEquivClass_iff_genFun, not_or] at h
  have hKS := (isDirectSum_iff_genFun _ _ _).mp directSum_K0_wit
  have hLS := (isDirectSum_iff_genFun _ _ _).mp directSum_L0_wit
  rw [genFun_negSet] at hLS
  obtain ⟨_, hlc, hedges, hncs⟩ :=
    cor26_shape_proof 1 0 (by omega) S0_wit K0_wit L0_wit (by decide)
      inKZ2_K0_wit.1 inKZ2_L0_wit.1 hKS hLS hnt_gf
  exact ⟨le_rfl, by decide, directSum_K0_wit, directSum_L0_wit, hlc,
    isTwoDim_conv_of_cor26 (by decide) hlc hncs, hedges, hncs⟩

theorem latticeWidthLE_K0_wit_3 : LatticeWidthLE K0_wit 3 := by
  refine ⟨(0, 1), by unfold IsPrimitive; decide, fun p hp q hq => ?_⟩
  simp only [K0_wit, Finset.mem_insert, Finset.mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

end HomometricPlanarLatticeConvexSets
