/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HomometricPlanarLatticeConvexSets.Main
import HomometricPlanarLatticeConvexSets.Bridge
public import HomometricPlanarLatticeConvexSets.SanityWitnesses
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Sanity and non-vacuity checks for `Spec.lean`

Provides:
- Affirmative and negative definition tests for every parameterized definition
  in `Spec.lean`.
- Canonical nested-`∃` non-vacuity witnesses for `theorem_W1_i`,
  `theorem_W1_ii`, `theorem_W1_iii`, `corollary_W1_2`, and `corollary_W1_5`.
- The conditional open-problem receipt `L ↔ ¬ AL12ClassificationConjecture` for
  the contrapositive `corollary_W1_3`.
-/

@[expose] public noncomputable section

namespace HomometricPlanarLatticeConvexSets

open scoped BigOperators

/-! ### Canonical non-vacuity witnesses (5 theorems) and open-problem receipt (`corollary_W1_3`) -/

theorem nonvacuity_theorem_W1_i :
    ∃ (K L : Finset Pt) (_ : InKZ2 K) (_ : InKZ2 L) (_ : Homometric K L)
      (h₁ h₂ : LPoly) (_ : IsRSFactorization K L h₁ h₂)
      (_ : IsTwoDim (newtonPoly h₂)) (_ : HasLatticeWidth h₂.coeff.support 1)
      (_ : ¬ IsCentrallySymmetricSet (newtonPoly h₂)), True := by
  have hsupp : (genFun T10_wit).coeff.support = T10_wit := by
    ext p; simp [Finsupp.mem_support_iff, coeff_genFun]
  have h2d : IsTwoDim (newtonPoly (genFun T10_wit)) := by
    unfold newtonPoly IsTwoDim
    rw [hsupp, affineSpan_convexHull]
    exact inKZ2_T10_wit.2
  exact ⟨K0_wit, L0_wit, inKZ2_K0_wit, inKZ2_L0_wit, homometric_K0_L0_wit,
    genFun S0_wit, genFun T10_wit, isRS_K0_L0_wit, h2d,
    hsupp.symm ▸ hasLatticeWidth_T10_wit, not_centrallySymmetric_newtonPoly_T10, trivial⟩

theorem nonvacuity_theorem_W1_ii :
    ∃ (K L : Finset Pt) (_ : InKZ2 K) (_ : InKZ2 L) (_ : NontriviallyHomometric K L)
      (h₁ h₂ : LPoly) (_ : IsRSFactorization K L h₁ h₂)
      (_ : IsTwoDim (newtonPoly h₂)) (_ : HasLatticeWidth h₂.coeff.support 1)
      (_ : ¬ IsCentrallySymmetricSet (newtonPoly h₂)), True := by
  have hsupp : (genFun T10_wit).coeff.support = T10_wit := by
    ext p; simp [Finsupp.mem_support_iff, coeff_genFun]
  have h2d : IsTwoDim (newtonPoly (genFun T10_wit)) := by
    unfold newtonPoly IsTwoDim
    rw [hsupp, affineSpan_convexHull]
    exact inKZ2_T10_wit.2
  exact ⟨K0_wit, L0_wit, inKZ2_K0_wit, inKZ2_L0_wit, nontriv_K0_L0_wit,
    genFun S0_wit, genFun T10_wit, isRS_K0_L0_wit, h2d,
    hsupp.symm ▸ hasLatticeWidth_T10_wit, not_centrallySymmetric_newtonPoly_T10, trivial⟩

theorem nonvacuity_theorem_W1_iii :
    ∃ (K L : Finset Pt) (_ : InKZ2 K) (_ : InKZ2 L) (_ : Homometric K L)
      (h₁ h₂ : LPoly) (_ : IsRSFactorization K L h₁ h₂)
      (_ : IsTwoDim (newtonPoly h₁)) (_ : HasLatticeWidth h₁.coeff.support 1)
      (_ : ¬ IsCentrallySymmetricSet (newtonPoly h₁)), True := by
  have hsupp : (genFun T10_wit).coeff.support = T10_wit := by
    ext p; simp [Finsupp.mem_support_iff, coeff_genFun]
  have h2d : IsTwoDim (newtonPoly (genFun T10_wit)) := by
    unfold newtonPoly IsTwoDim
    rw [hsupp, affineSpan_convexHull]
    exact inKZ2_T10_wit.2
  have hLneg : InKZ2 (negSet L0_wit) := inKZ2_negSet inKZ2_L0_wit
  have hHom : Homometric K0_wit (negSet L0_wit) := by
    rw [homometric_iff_poly]
    unfold HomometricPoly
    rw [genFun_negSet, refl_refl, mul_comm (refl (genFun L0_wit))]
    exact (homometric_iff_poly K0_wit L0_wit).mp homometric_K0_L0_wit
  have hRS : IsRSFactorization K0_wit (negSet L0_wit) (genFun T10_wit) (genFun S0_wit) := by
    rcases isRS_K0_L0_wit with ⟨c₁, c₂, ε, hε, hfK, hfL⟩
    refine ⟨c₁, -c₂, ε, hε, by rw [hfK, mul_comm (genFun S0_wit)], ?_⟩
    rw [genFun_negSet, hfL, refl_smul, refl_mul, refl_mul, refl_mono, refl_refl]
    congr 1; ring
  exact ⟨K0_wit, negSet L0_wit, inKZ2_K0_wit, hLneg, hHom,
    genFun T10_wit, genFun S0_wit, hRS, h2d,
    hsupp.symm ▸ hasLatticeWidth_T10_wit, not_centrallySymmetric_newtonPoly_T10, trivial⟩

theorem nonvacuity_corollary_W1_2 :
    ∃ (K L : Finset Pt) (_ : InKZ2 K) (_ : InKZ2 L) (_ : NontriviallyHomometric K L)
      (_ : LatticeWidthLE K 3), True :=
  ⟨K0_wit, L0_wit, inKZ2_K0_wit, inKZ2_L0_wit, nontriv_K0_L0_wit, latticeWidthLE_K0_wit_3, trivial⟩

theorem conditional_corollary_W1_3 :
    (∃ (K L : Finset Pt) (_ : InKZ2 K) (_ : InKZ2 L) (_ : NontriviallyHomometric K L)
      (_ : ¬ GeometricallyConstructible K L ∨
        (GeometricallyConstructible K L ∧ ¬ EquivToAL12Cor26Pair K L)), True) ↔
      ¬ AL12ClassificationConjecture := by
  unfold AL12ClassificationConjecture
  constructor
  · rintro ⟨K, L, hK, hL, hKL, hnot, _⟩ hAll
    have ⟨hgc, hcor⟩ := hAll K L hK hL hKL
    rcases hnot with h1 | ⟨_, h2⟩
    · exact h1 hgc
    · exact h2 hcor
  · intro hNotAll
    push Not at hNotAll
    obtain ⟨K, L, hK, hL, hKL, hfail⟩ := hNotAll
    by_cases hgc : GeometricallyConstructible K L
    · exact ⟨K, L, hK, hL, hKL, Or.inr ⟨hgc, hfail hgc⟩, trivial⟩
    · exact ⟨K, L, hK, hL, hKL, Or.inl hgc, trivial⟩

theorem nonvacuity_corollary_W1_5 :
    ∃ (K L : Finset Pt) (_ : InKZ2 K) (_ : InKZ2 L)
      (N n : ℕ) (_ : 1 ≤ n) (_ : n + 2 ≤ N) (S : Finset Pt)
      (_ : IsDirectSum S (trapezoid (N - 1) (n - 1)) K)
      (_ : IsDirectSum S (negSet (trapezoid (N - 1) (n - 1))) L), True := by
  have h1 : IsDirectSum {((0 : ℤ), (0 : ℤ))} (trapezoid (3 - 1) (1 - 1)) T20_wit := by
    rw [isDirectSum_iff_genFun]
    have h0 : genFun {((0 : ℤ), (0 : ℤ))} = (1 : LPoly) := by
      simp [genFun, AddMonoidAlgebra.one_def]; rfl
    rw [h0, one_mul]; rfl
  have h2 : IsDirectSum {((0 : ℤ), (0 : ℤ))} (negSet (trapezoid (3 - 1) (1 - 1))) (negSet T20_wit) := by
    rw [isDirectSum_iff_genFun]
    have h0 : genFun {((0 : ℤ), (0 : ℤ))} = (1 : LPoly) := by
      simp [genFun, AddMonoidAlgebra.one_def]; rfl
    rw [h0, one_mul]; rfl
  exact ⟨T20_wit, negSet T20_wit, inKZ2_T20_wit, inKZ2_negSet inKZ2_T20_wit,
    3, 1, le_rfl, le_rfl, {((0 : ℤ), (0 : ℤ))}, h1, h2, trivial⟩

/-! ### Affirmative and negative definition tests for every `Spec.lean` `def` -/

-- 1. `toReal`
theorem sanity_toReal_pos : toReal (1, 2) = ((1 : ℝ), (2 : ℝ)) := by simp [toReal]
theorem sanity_toReal_neg : toReal (1, 2) ≠ ((2 : ℝ), (1 : ℝ)) := by
  intro h; have := congrArg Prod.fst h; simp [toReal] at this

-- 2. `LatticeConvex`
theorem sanity_LatticeConvex_pos : LatticeConvex T10_wit := inKZ2_T10_wit.1
theorem sanity_LatticeConvex_neg : ¬ LatticeConvex ({((0 : ℤ), (0 : ℤ)), (2, 0)} : Finset Pt) := by
  intro h
  have hmid : toReal (1, 0) ∈ convexHull ℝ (toReal '' (({((0 : ℤ), (0 : ℤ)), (2, 0)} : Finset Pt) : Set Pt)) := by
    have h0 : toReal (0, 0) ∈ convexHull ℝ (toReal '' (({((0 : ℤ), (0 : ℤ)), (2, 0)} : Finset Pt) : Set Pt)) :=
      subset_convexHull ℝ _ ⟨(0, 0), by simp, rfl⟩
    have h2 : toReal (2, 0) ∈ convexHull ℝ (toReal '' (({((0 : ℤ), (0 : ℤ)), (2, 0)} : Finset Pt) : Set Pt)) :=
      subset_convexHull ℝ _ ⟨(2, 0), by simp, rfl⟩
    have hc := convex_convexHull ℝ _ h0 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    convert hc using 1
    ext <;> simp [toReal] <;> norm_num
  have hmem := h (1, 0) hmid
  exact absurd hmem (by decide)

-- 3. `IsTwoDim`
theorem sanity_IsTwoDim_pos : IsTwoDim (toReal '' (T10_wit : Set Pt)) := inKZ2_T10_wit.2
theorem sanity_IsTwoDim_neg : ¬ IsTwoDim (toReal '' (({((0 : ℤ), (0 : ℤ)), (1, 0)} : Finset Pt) : Set Pt)) := by
  intro h
  let S : AffineSubspace ℝ (ℝ × ℝ) := {
    carrier := {x : ℝ × ℝ | x.2 = 0}
    smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ h1 h2 h3 => by
      change c * (p₁.2 - p₂.2) + p₃.2 = 0
      rw [h1, h2, h3]; ring
  }
  have hsub : toReal '' (({((0 : ℤ), (0 : ℤ)), (1, 0)} : Finset Pt) : Set Pt) ⊆ (S : Set (ℝ × ℝ)) := by
    rintro x ⟨p, hp, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> (change ((0 : ℤ) : ℝ) = 0; exact Int.cast_zero)
  have hle : affineSpan ℝ (toReal '' (({((0 : ℤ), (0 : ℤ)), (1, 0)} : Finset Pt) : Set Pt)) ≤ S :=
    affineSpan_le_of_subset_coe hsub
  rw [h] at hle
  have hmem : ((0 : ℝ), (1 : ℝ)) ∈ S := hle (Set.mem_univ _)
  exact one_ne_zero hmem

-- 4. `InKZ2`
theorem sanity_InKZ2_pos : InKZ2 T10_wit := inKZ2_T10_wit
theorem sanity_InKZ2_neg : ¬ InKZ2 ({((0 : ℤ), (0 : ℤ)), (1, 0)} : Finset Pt) :=
  fun h => sanity_IsTwoDim_neg h.2

-- 5. `genFun`
theorem sanity_genFun_pos : (genFun ({((0 : ℤ), (0 : ℤ))} : Finset Pt)).coeff (0, 0) = 1 := by
  simp [coeff_genFun]
theorem sanity_genFun_neg :
    genFun ({((0 : ℤ), (0 : ℤ))} : Finset Pt) ≠ genFun ({((1 : ℤ), (0 : ℤ))} : Finset Pt) := by
  intro h; have := congrArg (fun F : LPoly => F.coeff (0, 0)) h; simp [coeff_genFun] at this

-- 6. `mono`
theorem sanity_mono_pos : (mono (1, 2)).coeff (1, 2) = 1 := by simp [mono]
theorem sanity_mono_neg : mono (1, 0) ≠ mono (0, 1) := by
  intro h; have := congrArg (fun F : LPoly => F.coeff (1, 0)) h; simp [mono] at this

-- 7. `refl`
theorem sanity_refl_pos : refl (mono (1, 2)) = mono (-1, -2) := refl_mono (1, 2)
theorem sanity_refl_neg : refl (mono (1, 0)) ≠ mono (1, 0) := by
  rw [refl_mono]; intro h; have := congrArg (fun F : LPoly => F.coeff (1, 0)) h; simp [mono] at this

-- 8. `translateSet`
theorem sanity_translateSet_pos :
    translateSet ({((0 : ℤ), (0 : ℤ))} : Finset Pt) (1, 2) = {((1 : ℤ), (2 : ℤ))} := by decide
theorem sanity_translateSet_neg :
    translateSet ({((0 : ℤ), (0 : ℤ))} : Finset Pt) (1, 2) ≠ {((0 : ℤ), (0 : ℤ))} := by decide

-- 9. `negSet`
theorem sanity_negSet_pos :
    negSet ({((1 : ℤ), (2 : ℤ))} : Finset Pt) = {((-1 : ℤ), (-2 : ℤ))} := by decide
theorem sanity_negSet_neg :
    negSet ({((1 : ℤ), (2 : ℤ))} : Finset Pt) ≠ {((1 : ℤ), (2 : ℤ))} := by decide

-- 10. `covariogram`
theorem sanity_covariogram_pos : covariogram T10_wit (0, 0) = 3 := by decide
theorem sanity_covariogram_neg : covariogram T10_wit (1, 0) ≠ 3 := by decide

-- 11. `Homometric`
theorem sanity_Homometric_pos : Homometric K0_wit L0_wit := homometric_K0_L0_wit
theorem sanity_Homometric_neg :
    ¬ Homometric ({((0 : ℤ), (0 : ℤ))} : Finset Pt) ({((0 : ℤ), (0 : ℤ)), (1, 0)} : Finset Pt) := by
  intro h; have h0 := h (0, 0); exact absurd h0 (by decide)

-- 12. `InEquivClass`
theorem sanity_InEquivClass_pos : InEquivClass (negSet T10_wit) T10_wit := inEquivClass_negSet T10_wit
theorem sanity_InEquivClass_neg : ¬ InEquivClass L0_wit K0_wit := not_inEquivClass_L0_K0_wit

-- 13. `NontriviallyHomometric`
theorem sanity_NontriviallyHomometric_pos : NontriviallyHomometric K0_wit L0_wit := nontriv_K0_L0_wit
theorem sanity_NontriviallyHomometric_neg : ¬ NontriviallyHomometric T10_wit T10_wit :=
  fun h => h.2 (inEquivClass_refl T10_wit)

-- 14. `IsRSFactorization`
theorem sanity_IsRSFactorization_pos :
    IsRSFactorization K0_wit L0_wit (genFun S0_wit) (genFun T10_wit) := isRS_K0_L0_wit
theorem sanity_IsRSFactorization_neg :
    ¬ IsRSFactorization ({((0 : ℤ), (0 : ℤ))} : Finset Pt)
      ({((0 : ℤ), (0 : ℤ)), (1, 0)} : Finset Pt) 1 1 := by
  rintro ⟨c₁, c₂, ε, hε, _, hfL⟩
  have h1 := congrArg aug hfL
  rw [aug_genFun, map_zsmul, map_mul, map_mul, aug_mono, aug_refl, map_one, mul_one, mul_one] at h1
  simp only [Finset.card_pair (by decide : ((0 : ℤ), (0 : ℤ)) ≠ (1, 0)), Nat.cast_ofNat,
    smul_eq_mul, zsmul_eq_mul, mul_one] at h1
  rcases hε with rfl | rfl <;> omega

-- 15. `newtonPoly`
theorem sanity_newtonPoly_pos : toReal (0, 0) ∈ newtonPoly (genFun T10_wit) :=
  subset_convexHull ℝ _ ⟨(0, 0), by simp [Finsupp.mem_support_iff, coeff_genFun, T10_wit_eq], rfl⟩
theorem sanity_newtonPoly_neg : toReal (2, 2) ∉ newtonPoly (genFun T10_wit) := by
  intro h
  have hsupp : (genFun T10_wit).coeff.support = T10_wit := by
    ext p; simp [Finsupp.mem_support_iff, coeff_genFun]
  unfold newtonPoly at h; rw [hsupp] at h
  have h3 := linear_le_of_mem_convexHull (K := T10_wit) (a := 1) (b := 1) (c := 1)
    (by intro q hq; rw [T10_wit_eq] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl <;> norm_num) h
  simp [toReal] at h3; linarith

-- 16. `IsCentrallySymmetricSet`
theorem sanity_IsCentrallySymmetricSet_pos :
    IsCentrallySymmetricSet (newtonPoly (mono (0, 0))) := by
  refine ⟨(0, 0), fun x => ?_⟩
  have hsupp : (mono (0, 0)).coeff.support = {((0 : ℤ), (0 : ℤ))} := by
    ext p; simp [Finsupp.mem_support_iff, mono, Finsupp.single_apply]
  have hconv : newtonPoly (mono (0, 0)) = {(0, 0)} := by
    unfold newtonPoly; rw [hsupp]; simp [toReal, convexHull_singleton]
  rw [hconv]
  simp only [Set.mem_singleton_iff, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, zero_sub, neg_eq_zero]
theorem sanity_IsCentrallySymmetricSet_neg :
    ¬ IsCentrallySymmetricSet (newtonPoly (genFun T10_wit)) := not_centrallySymmetric_newtonPoly_T10

-- 17. `IsPrimitive`
theorem sanity_IsPrimitive_pos : IsPrimitive (1, 0) := by unfold IsPrimitive; decide
theorem sanity_IsPrimitive_neg : ¬ IsPrimitive (2, 0) := by unfold IsPrimitive; decide

-- 18. `LatticeWidthLE`
theorem sanity_LatticeWidthLE_pos : LatticeWidthLE T10_wit 1 := hasLatticeWidth_T10_wit.1
theorem sanity_LatticeWidthLE_neg : ¬ LatticeWidthLE T10_wit 0 := by
  rintro ⟨u, hu, hle⟩
  obtain ⟨p, hp, q, hq, hge⟩ := hasLatticeWidth_T10_wit.2 u hu
  have := hle p hp q hq
  omega

-- 19. `LatticeWidthGE`
theorem sanity_LatticeWidthGE_pos : LatticeWidthGE T10_wit 1 := hasLatticeWidth_T10_wit.2
theorem sanity_LatticeWidthGE_neg : ¬ LatticeWidthGE T10_wit 2 := by
  intro h
  obtain ⟨u, hu, hle⟩ := hasLatticeWidth_T10_wit.1
  obtain ⟨p, hp, q, hq, hge⟩ := h u hu
  have := hle p hp q hq
  omega

-- 20. `HasLatticeWidth`
theorem sanity_HasLatticeWidth_pos : HasLatticeWidth T10_wit 1 := hasLatticeWidth_T10_wit
theorem sanity_HasLatticeWidth_neg : ¬ HasLatticeWidth T10_wit 2 :=
  fun h => sanity_LatticeWidthGE_neg h.2

-- 21. `trapezoid`
theorem sanity_trapezoid_pos :
    trapezoid 1 0 = {((0 : ℤ), (0 : ℤ)), (1, 0), (0, 1)} := by decide
theorem sanity_trapezoid_neg : trapezoid 1 0 ≠ trapezoid 2 0 := by decide

-- 22. `blockPoly`
theorem sanity_blockPoly_pos : (blockPoly 2).coeff 1 = 1 := by
  simp [blockPoly, Finset.sum_range_succ, Polynomial.coeff_one]
theorem sanity_blockPoly_neg : blockPoly 2 ≠ blockPoly 1 := by
  intro h; have := congrArg (fun p : Polynomial ℤ => p.coeff 1) h
  simp [blockPoly, Finset.sum_range_succ] at this

-- 23. `polyToLPoly`
theorem sanity_polyToLPoly_pos : polyToLPoly 1 = 1 := polyToLPoly_one
theorem sanity_polyToLPoly_neg : polyToLPoly Polynomial.X ≠ 1 := by
  intro h; have := congrArg (fun F : LPoly => F.coeff (1, 0)) h
  rw [polyToLPoly_coeff] at this
  simp [AddMonoidAlgebra.one_def, Finsupp.single_apply] at this

-- 24. `blockXStep`
theorem sanity_blockXStep_pos : (blockXStep 2 3).coeff (3, 0) = 1 := by
  simp [blockXStep, Finset.sum_range_succ, mono]
theorem sanity_blockXStep_neg : blockXStep 2 3 ≠ blockXStep 1 3 := by
  intro h; have := congrArg (fun F : LPoly => F.coeff (3, 0)) h
  simp [blockXStep, Finset.sum_range_succ, mono] at this

-- 25. `IsDirectSum`
theorem sanity_IsDirectSum_pos : IsDirectSum S0_wit T10_wit K0_wit := directSum_K0_wit
theorem sanity_IsDirectSum_neg :
    ¬ IsDirectSum ({((0 : ℤ), (0 : ℤ)), (1, 0)} : Finset Pt)
      ({((0 : ℤ), (0 : ℤ)), (1, 0)} : Finset Pt)
      ({((0 : ℤ), (0 : ℤ)), (1, 0), (2, 0)} : Finset Pt) := by
  rintro ⟨_, huniq⟩
  obtain ⟨st, _, hU⟩ := huniq (1, 0) (by decide)
  have h1 := hU ((0, 0), (1, 0)) ⟨by decide, by decide, by decide⟩
  have h2 := hU ((1, 0), (0, 0)) ⟨by decide, by decide, by decide⟩
  have : (((0 : ℤ), (0 : ℤ)), ((1 : ℤ), (0 : ℤ))) = (((1 : ℤ), (0 : ℤ)), ((0 : ℤ), (0 : ℤ))) :=
    h1.trans h2.symm
  exact absurd this (by decide)

-- 26. `GeometricallyConstructible`
theorem sanity_GeometricallyConstructible_pos : GeometricallyConstructible K0_wit L0_wit :=
  ⟨S0_wit, T10_wit, K0_wit, L0_wit, inEquivClass_refl K0_wit, inEquivClass_refl L0_wit,
    directSum_K0_wit, directSum_L0_wit⟩
theorem sanity_GeometricallyConstructible_neg :
    ¬ GeometricallyConstructible ({((0 : ℤ), (0 : ℤ))} : Finset Pt)
      ({((0 : ℤ), (0 : ℤ)), (1, 0)} : Finset Pt) := by
  rintro ⟨S, T, K', L', hK', hL', hDS1, hDS2⟩
  have h1 : genFun K' = genFun S * genFun T := (isDirectSum_iff_genFun _ _ _).mp hDS1
  have h2 : genFun L' = genFun S * refl (genFun T) := by
    rw [← genFun_negSet]; exact (isDirectSum_iff_genFun _ _ _).mp hDS2
  have hcard : K'.card = L'.card := by
    have a1 := congrArg aug h1; have a2 := congrArg aug h2
    rw [aug_genFun, map_mul] at a1; rw [aug_genFun, map_mul, aug_refl] at a2
    omega
  have hcK : K'.card = 1 := by
    rcases hK' with ⟨t, rfl | rfl⟩ <;> simp [translateSet, negSet]
  have hcL : L'.card = 2 := by
    rcases hL' with ⟨t, rfl | rfl⟩
    · have hne : ((0 : ℤ), (0 : ℤ)) + t ≠ (1, 0) + t := fun heq => by
        have := congrArg Prod.fst heq; simp at this
      simp [translateSet, Finset.card_pair hne]
    · have hne : (-((0 : ℤ), (0 : ℤ))) + t ≠ (-(1, 0)) + t := fun heq => by
        have := congrArg Prod.fst heq; simp at this
      simp [translateSet, negSet, Finset.card_pair hne]
  omega

-- 27. `w1`
theorem sanity_w1_pos : w1 1 = (-2, 1) := by decide
theorem sanity_w1_neg : w1 1 ≠ (0, 0) := by decide

-- 28. `w2`
theorem sanity_w2_pos : w2 0 = (1, 1) := by decide
theorem sanity_w2_neg : w2 0 ≠ (0, 0) := by decide

-- 29. `tileLattice`
theorem sanity_tileLattice_pos : ((1 : ℤ), (1 : ℤ)) ∈ tileLattice 1 0 := ⟨0, 1, by decide⟩
theorem sanity_tileLattice_neg : ((1 : ℤ), (0 : ℤ)) ∉ tileLattice 1 0 := by
  rintro ⟨a, b, h⟩
  simp only [w1, w2, Prod.ext_iff, Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_eq_mul] at h
  omega

-- 30. `LatticeConvexWrt`
theorem sanity_LatticeConvexWrt_pos : LatticeConvexWrt (tileLattice 1 0) S0_wit :=
  isAL12Cor26PairWith_K0_L0_wit.2.2.2.2.1
theorem sanity_LatticeConvexWrt_neg :
    ¬ LatticeConvexWrt (tileLattice 1 0) ({((1 : ℤ), (0 : ℤ))} : Finset Pt) :=
  fun h => sanity_tileLattice_neg (h.1 (by simp))

-- 31. `perpForm`
theorem sanity_perpForm_pos : perpForm (w1 1) (toReal (w1 1)) = 0 := by
  simp only [perpForm, toReal, w1]; ring
theorem sanity_perpForm_neg : perpForm (w1 1) (toReal (w2 0)) ≠ 0 := by
  simp only [perpForm, toReal, w1, w2]; norm_num

-- 32. `BetweenOn`
theorem sanity_BetweenOn_pos : BetweenOn (perpForm (w1 1)) S0_wit (toReal (0, 0)) :=
  ⟨⟨(0, 0), by decide, le_rfl⟩, ⟨(0, 0), by decide, le_rfl⟩⟩
theorem sanity_BetweenOn_neg :
    ¬ BetweenOn (perpForm (w1 1)) ({((0 : ℤ), (0 : ℤ))} : Finset Pt) (toReal (1, 0)) := by
  rintro ⟨_, ⟨s, hs, hle⟩⟩
  simp only [Finset.mem_singleton] at hs; subst hs
  simp only [perpForm, toReal, w1] at hle; norm_num at hle

-- 33. `EdgesParallelTo`
theorem sanity_EdgesParallelTo_pos :
    EdgesParallelTo [w1 1, w2 0, w1 1 + w2 0] S0_wit :=
  isAL12Cor26PairWith_K0_L0_wit.2.2.2.2.2.2.1
theorem sanity_EdgesParallelTo_neg :
    ¬ EdgesParallelTo [(1, 0)] ({((0 : ℤ), (0 : ℤ))} : Finset Pt) := by
  intro h
  have hmem : toReal (1, 0) ∈ convexHull ℝ (toReal '' (({((0 : ℤ), (0 : ℤ))} : Finset Pt) : Set Pt)) := by
    apply h
    intro w hw
    simp only [List.mem_singleton] at hw; subst hw
    refine ⟨⟨(0, 0), by simp, ?_⟩, ⟨(0, 0), by simp, ?_⟩⟩ <;> simp [perpForm, toReal]
  have hsing : convexHull ℝ (toReal '' (({((0 : ℤ), (0 : ℤ))} : Finset Pt) : Set Pt)) = {(0, 0)} := by
    simp [toReal, convexHull_singleton]
  rw [hsing, Set.mem_singleton_iff] at hmem
  have := congrArg Prod.fst hmem
  simp [toReal] at this

-- 34. `CentrallySymmetric`
theorem sanity_CentrallySymmetric_pos :
    CentrallySymmetric ({((0 : ℤ), (0 : ℤ))} : Finset Pt) :=
  ⟨(0, 0), fun p => by
    simp only [Finset.mem_singleton, show ((0 : ℤ), (0 : ℤ)) = 0 from rfl, zero_sub, neg_eq_zero]⟩
theorem sanity_CentrallySymmetric_neg : ¬ CentrallySymmetric S0_wit :=
  isAL12Cor26PairWith_K0_L0_wit.2.2.2.2.2.2.2

-- 35. `IsAL12Cor26PairWith`
theorem sanity_IsAL12Cor26PairWith_pos : IsAL12Cor26PairWith 1 S0_wit K0_wit L0_wit :=
  isAL12Cor26PairWith_K0_L0_wit
theorem sanity_IsAL12Cor26PairWith_neg :
    ¬ IsAL12Cor26PairWith 1 ({((0 : ℤ), (0 : ℤ))} : Finset Pt) T10_wit (negSet T10_wit) :=
  fun h => h.2.2.2.2.2.2.2 sanity_CentrallySymmetric_pos

-- 36. `IsAL12Cor26Pair`
theorem sanity_IsAL12Cor26Pair_pos : IsAL12Cor26Pair K0_wit L0_wit :=
  ⟨1, S0_wit, isAL12Cor26PairWith_K0_L0_wit⟩
theorem sanity_IsAL12Cor26Pair_neg :
    ¬ IsAL12Cor26Pair ({((0 : ℤ), (0 : ℤ))} : Finset Pt) ({((0 : ℤ), (0 : ℤ))} : Finset Pt) := by
  rintro ⟨n, S, hn, hS0, hDS, _, _, _, _, _⟩
  have h1 : (0, 0) ∈ trapezoid n (n - 1) := by
    rw [mem_trapezoid]; left; omega
  have h2 : (1, 0) ∈ trapezoid n (n - 1) := by
    rw [mem_trapezoid]; left; omega
  have hm := hDS.1 (0, 0) hS0 (1, 0) h2
  simp at hm

-- 37. `EquivToAL12Cor26Pair`
theorem sanity_EquivToAL12Cor26Pair_pos : EquivToAL12Cor26Pair K0_wit L0_wit := by
  refine ⟨AddEquiv.refl Pt, 0, L0_wit, inEquivClass_refl L0_wit, ?_⟩
  have hid : ∀ X : Finset Pt, translateSet (X.image (⇑(AddEquiv.refl Pt))) 0 = X := fun X => by
    rw [translateSet_zero]; ext p; simp
  rw [hid, hid]
  exact sanity_IsAL12Cor26Pair_pos
theorem sanity_EquivToAL12Cor26Pair_neg :
    ¬ EquivToAL12Cor26Pair ({((0 : ℤ), (0 : ℤ))} : Finset Pt) ({((0 : ℤ), (0 : ℤ))} : Finset Pt) := by
  rintro ⟨e, t, L', _, n, S, hn, hS0, hDS, _, _, _, _, _⟩
  have h0m : (0, 0) ∈ trapezoid n (n - 1) := by rw [mem_trapezoid]; left; omega
  have h1m : (1, 0) ∈ trapezoid n (n - 1) := by rw [mem_trapezoid]; left; omega
  have ha := hDS.1 (0, 0) hS0 (0, 0) h0m
  have hb := hDS.1 (0, 0) hS0 (1, 0) h1m
  simp only [translateSet, Finset.image_singleton, Finset.mem_singleton] at ha hb
  have hne : ((0 : ℤ), (0 : ℤ)) + (0, 0) ≠ ((0 : ℤ), (0 : ℤ)) + (1, 0) := by decide
  exact hne (ha.trans hb.symm)

-- 38. `parallelogram`
theorem sanity_parallelogram_pos : parallelogram 3 1 0 0 = {((0 : ℤ), (0 : ℤ))} := by decide
theorem sanity_parallelogram_neg : parallelogram 3 1 1 0 ≠ {((0 : ℤ), (0 : ℤ))} := by decide

end HomometricPlanarLatticeConvexSets
