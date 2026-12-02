/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HomometricPlanarLatticeConvexSets.Defs
public import HomometricPlanarLatticeConvexSets.Bridge
public import HomometricPlanarLatticeConvexSets.Rows
public import HomometricPlanarLatticeConvexSets.RowFacts
public import HomometricPlanarLatticeConvexSets.RowCore
public import HomometricPlanarLatticeConvexSets.WidthOne
public import HomometricPlanarLatticeConvexSets.SmallWidth
public import HomometricPlanarLatticeConvexSets.Cor26
public import HomometricPlanarLatticeConvexSets.Cor26Rows
public import HomometricPlanarLatticeConvexSets.Cor26Geom
public import HomometricPlanarLatticeConvexSets.Cor26Seq
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Proofs of all six headline theorems of `Spec.lean`

Assembles the full headline statements on top of the
existing row-calculus (`RowCore`, `WidthOne`), small-width (`SmallWidth`), and
AL12 Corollary 2.6 (`Cor26`, `Cor26Rows`, `Cor26Geom`) modules:
- `corollary_W1_5_proof`
- `theorem_W1_i_proof`
- `theorem_W1_ii_proof`
- `theorem_W1_iii_proof`
- `corollary_W1_2_proof`
- `corollary_W1_3_proof`
-/

@[expose] public noncomputable section

namespace HomometricPlanarLatticeConvexSets

open scoped BigOperators
open LaurentPolynomial

/-! ### Corollary W1.5 -/

/-- **Corollary W1.5**: when `N - n ≥ 2`, `S` is a translate of the lattice
parallelogram `{i (-N, 1) + j (n, 1) : 0 ≤ i ≤ p, 0 ≤ j ≤ q}` and `L ∈ [K]`. -/
theorem corollary_W1_5_proof (K L : Finset Pt) (hK : InKZ2 K) (hL : InKZ2 L)
    (N n : ℕ) (hn : 1 ≤ n) (hNn : n + 2 ≤ N) (S : Finset Pt)
    (hKS : IsDirectSum S (trapezoid (N - 1) (n - 1)) K)
    (hLS : IsDirectSum S (negSet (trapezoid (N - 1) (n - 1))) L) :
    (∃ (t : Pt) (p q : ℕ), S = translateSet (parallelogram N n p q) t) ∧
    InEquivClass L K := by
  have hKS_gf : genFun K = genFun S * genFun (trapezoid (N - 1) (n - 1)) :=
    (isDirectSum_iff_genFun _ _ _).mp hKS
  have hLS_gf : genFun L = genFun S * refl (genFun (trapezoid (N - 1) (n - 1))) := by
    rw [← genFun_negSet]
    exact (isDirectSum_iff_genFun _ _ _).mp hLS
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h] at hKS_gf
    simp only [genFun, Finset.sum_empty, zero_mul] at hKS_gf
    have hKemp : K = ∅ := genFun_eq_zero hKS_gf
    obtain ⟨p, hp⟩ := inKZ2_nonempty hK
    rw [hKemp] at hp
    exact Finset.notMem_empty p hp
  obtain ⟨s₀, hs₀⟩ := hS_ne
  set S' : Finset Pt := translateSet S (-s₀)
  set K' : Finset Pt := translateSet K (-s₀)
  set L' : Finset Pt := translateSet L (-s₀)
  have hS'0 : (0 : Pt) ∈ S' := Finset.mem_image.mpr ⟨s₀, hs₀, by abel⟩
  have hK'lc : LatticeConvex K' := latticeConvex_translateSet hK.1 (-s₀)
  have hL'lc : LatticeConvex L' := latticeConvex_translateSet hL.1 (-s₀)
  have hKS' : genFun K' = genFun S' * genFun (trapezoid (N - 1) (n - 1)) := by
    rw [genFun_translateSet, genFun_translateSet, hKS_gf, mul_assoc]
  have hLS' : genFun L' = genFun S' * refl (genFun (trapezoid (N - 1) (n - 1))) := by
    rw [genFun_translateSet, genFun_translateSet, hLS_gf, mul_assoc]
  set k : ℕ := N - 1
  set l : ℕ := n - 1
  have hlk : l < k := by omega
  have hge : l + 2 ≤ k := by omega
  obtain ⟨R⟩ := rows_lc hlk hS'0 hK'lc hL'lc hKS' hLS'
  classical
  let c : ℤ → ℤ := fun h => h - R.a h
  have hc_step : ∀ h, R.H1 < h → h ≤ R.H2 → c h = c (h - 1) + if R.eR h then 0 else 1 := by
    intro h hh1 hh2
    have ha := R.ha_step h hh1 hh2
    simp only [c]
    split_ifs at ha ⊢ <;> omega
  have hS_bounds : ∀ i j : ℤ, lcPt k l i j ∈ S' →
      R.a R.H1 ≤ i ∧ i ≤ R.b R.H2 ∧ R.H1 - R.b R.H1 ≤ j ∧ j ≤ R.H2 - R.a R.H2 := by
    intro i j hij
    obtain ⟨hh1, hh2, hai, hib⟩ := (R.hS_iff i j).mp hij
    have hmb1 := seq_mono R.hb_step le_rfl hh1 hh2
    have hmb2 := seq_mono R.hb_step hh1 hh2 le_rfl
    have hmc1 := seq_mono hc_step le_rfl hh1 hh2
    have hmc2 := seq_mono hc_step hh1 hh2 le_rfl
    simp only [c] at hmc1 hmc2
    omega
  set α1 : ℤ := R.a R.H1
  set α2 : ℤ := R.b R.H2
  set β1 : ℤ := R.H1 - R.b R.H1
  set β2 : ℤ := R.H2 - R.a R.H2
  have hbox : ∀ i j : ℤ, lcPt k l i j ∈ S' ↔ α1 ≤ i ∧ i ≤ α2 ∧ β1 ≤ j ∧ j ≤ β2 := by
    intro i j
    constructor
    · exact hS_bounds i j
    · rintro ⟨hi1, hi2, hj1, hj2⟩
      have ha1 := R.ha_H1
      have ha2 := R.ha_H2
      set h0 : ℤ := i + j
      have hh01 : R.H1 ≤ h0 := by omega
      have hh02 : h0 ≤ R.H2 := by omega
      have hib : i ≤ R.b h0 := by
        rcases seq_two (R.heL_10 hge) h0 with htr | htr
        · have hcon := seq_const R.hb_step hh01 hh02 le_rfl htr
          omega
        · have hlin := seq_lin R.hb_step le_rfl hh01 hh02 htr
          omega
      have hai : R.a h0 ≤ i := by
        rcases seq_two (R.heR_10 hge) h0 with htr | htr
        · have hcon := seq_const hc_step hh01 hh02 le_rfl htr
          simp only [c] at hcon
          omega
        · have hlin := seq_lin hc_step le_rfl hh01 hh02 htr
          simp only [c] at hlin
          omega
      exact (R.hS_iff i j).mpr ⟨hh01, hh02, hai, hib⟩
  have h0_lc : lcPt k l 0 0 = 0 := by simp [lcPt]
  have h0b := hS_bounds 0 0 (h0_lc.symm ▸ hS'0)
  have hα : α1 ≤ α2 := by omega
  have hβ : β1 ≤ β2 := by omega
  set p : ℕ := (α2 - α1).toNat
  set q : ℕ := (β2 - β1).toNat
  set t0 : Pt := lcPt k l α1 β1 + s₀
  have hw1 : w1 k = (-(N : ℤ), (1 : ℤ)) := by
    simp only [w1, k, Prod.mk.injEq, and_true]
    omega
  have hw2 : w2 l = ((n : ℤ), (1 : ℤ)) := by
    simp only [w2, l, Prod.mk.injEq, and_true]
    omega
  constructor
  · refine ⟨t0, p, q, ?_⟩
    ext x
    constructor
    · intro hxS
      have hxS' : x + -s₀ ∈ S' := Finset.mem_image.mpr ⟨x, hxS, rfl⟩
      obtain ⟨i, j, hij⟩ := (mem_tileLattice_iff k l (x + -s₀)).mp
        (R.hS_sub (Finset.mem_coe.mpr hxS'))
      rw [hij] at hxS'
      obtain ⟨hi1, hi2, hj1, hj2⟩ := (hbox i j).mp hxS'
      refine Finset.mem_image.mpr ⟨(i - α1) • w1 k + (j - β1) • w2 l, ?_, ?_⟩
      · refine Finset.mem_image.mpr ⟨((i - α1).toNat, (j - β1).toNat), ?_, ?_⟩
        · simp only [Finset.mem_product, Finset.mem_range]
          omega
        · rw [Int.toNat_of_nonneg (by omega : 0 ≤ i - α1),
            Int.toNat_of_nonneg (by omega : 0 ≤ j - β1), hw1, hw2]
      · have hx : x = lcPt k l i j + s₀ := by rw [← hij]; abel
        rw [hx]
        simp only [t0, lcPt]
        rw [sub_smul, sub_smul]
        abel
    · intro hxP
      obtain ⟨y, hyP, rfl⟩ := Finset.mem_image.mp hxP
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hyP
      simp only [Finset.mem_product, Finset.mem_range] at hab
      have hmem' : lcPt k l (α1 + (a : ℤ)) (β1 + (b : ℤ)) ∈ S' :=
        (hbox _ _).mpr ⟨by omega, by omega, by omega, by omega⟩
      obtain ⟨x₀, hx₀S, hx₀eq⟩ := Finset.mem_image.mp hmem'
      have hxe : x₀ = (a : ℤ) • (-(N : ℤ), (1 : ℤ)) + (b : ℤ) • ((n : ℤ), (1 : ℤ)) + t0 := by
        have h1 : x₀ = lcPt k l (α1 + (a : ℤ)) (β1 + (b : ℤ)) + s₀ := by rw [← hx₀eq]; abel
        rw [h1]
        simp only [t0, lcPt, hw1, hw2]
        rw [add_smul, add_smul]
        abel
      rwa [← hxe]
  · have hCS : ∀ x : Pt, x ∈ S' ↔ lcPt k l (α1 + α2) (β1 + β2) - x ∈ S' := by
      have hfwd : ∀ x : Pt, x ∈ S' → lcPt k l (α1 + α2) (β1 + β2) - x ∈ S' := by
        intro x hx
        obtain ⟨i, j, rfl⟩ := (mem_tileLattice_iff k l x).mp (R.hS_sub (Finset.mem_coe.mpr hx))
        obtain ⟨hi1, hi2, hj1, hj2⟩ := (hbox i j).mp hx
        rw [lcPt_sub]
        exact (hbox _ _).mpr ⟨by omega, by omega, by omega, by omega⟩
      intro x
      exact ⟨hfwd x, fun h => by simpa [sub_sub_cancel] using hfwd _ h⟩
    have hSrefl : genFun S' = mono (lcPt k l (α1 + α2) (β1 + β2)) * refl (genFun S') :=
      refl_genFun_of_centrallySymmetric hCS
    have hL'eq : genFun L' = mono (lcPt k l (α1 + α2) (β1 + β2)) * refl (genFun K') := by
      rw [hLS', hSrefl, mul_assoc, ← refl_mul, ← hKS']
    rw [inEquivClass_iff_genFun]
    right
    refine ⟨lcPt k l (α1 + α2) (β1 + β2) + (s₀ + s₀), ?_⟩
    have h1 := congrArg (mono s₀ * ·) hL'eq
    simp only [L', K', genFun_translateSet, refl_mul, refl_mono, neg_neg] at h1
    have hT : mono s₀ * mono (-s₀) = (1 : LPoly) := mono_mul_mono_eq_one (by abel)
    calc genFun L = (mono s₀ * mono (-s₀)) * genFun L := by rw [hT, one_mul]
      _ = mono s₀ * (mono (-s₀) * genFun L) := mul_assoc _ _ _
      _ = mono s₀ * (mono (lcPt k l (α1 + α2) (β1 + β2)) * (mono s₀ * refl (genFun K))) := h1
      _ = mono (lcPt k l (α1 + α2) (β1 + β2) + (s₀ + s₀)) * refl (genFun K) := by
          rw [mono_add, mono_add]; ring

/-! ### Theorem W1(i) helpers -/

/-- Central symmetry of `newtonPoly h₂` when `h₂` is supported on rows `0, 1` with
`row h₂ 1 = T r * invert (row h₂ 0)`. -/
private theorem centrallySymmetric_newtonPoly_of_rows {h₂ : LPoly} {r : ℤ}
    (hrow : ∀ p ∈ h₂.coeff.support, p.2 = 0 ∨ p.2 = 1)
    (hQ : row h₂ 1 = T r * invert (row h₂ 0)) :
    IsCentrallySymmetricSet (newtonPoly h₂) := by
  have hP : row h₂ 0 = T r * invert (row h₂ 1) := by
    have := congrArg invert hQ
    rw [map_mul, invert_T, invert_invert] at this
    have hT : (T r * T (-r) : XPoly) = 1 := by rw [← T_add]; exact T_eq_one (by ring)
    linear_combination T r * this.symm - row h₂ 0 * hT
  have hsupp : ∀ p : Pt, p ∈ h₂.coeff.support ↔ (r - p.1, 1 - p.2) ∈ h₂.coeff.support := by
    have hfwd : ∀ p : Pt, p ∈ h₂.coeff.support → (r - p.1, 1 - p.2) ∈ h₂.coeff.support := by
      intro p hp
      rcases hrow p hp with hp2 | hp2
      · have hne : (row h₂ 0).coeff p.1 ≠ 0 := by
          rw [coeff_row, show (p.1, (0 : ℤ)) = p from Prod.ext rfl hp2.symm]
          exact Finsupp.mem_support_iff.mp hp
        rw [Finsupp.mem_support_iff, ← coeff_row, hp2, sub_zero, hQ, coeff_T_mul, invert_apply]
        have : -(r - p.1 - r) = p.1 := by ring
        rw [this]; exact hne
      · have hne : (row h₂ 1).coeff p.1 ≠ 0 := by
          rw [coeff_row, show (p.1, (1 : ℤ)) = p from Prod.ext rfl hp2.symm]
          exact Finsupp.mem_support_iff.mp hp
        rw [Finsupp.mem_support_iff, ← coeff_row, hp2, sub_self, hP, coeff_T_mul, invert_apply]
        have : -(r - p.1 - r) = p.1 := by ring
        rw [this]; exact hne
    intro p
    refine ⟨hfwd p, fun h => ?_⟩
    have := hfwd (r - p.1, 1 - p.2) h
    have heq : (r - (r - p.1), 1 - (1 - p.2)) = p := by ext <;> dsimp <;> ring
    rwa [heq] at this
  let c : ℝ × ℝ := ((r : ℝ), (1 : ℝ))
  let φ : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
    ((LinearEquiv.neg ℝ).toAffineEquiv.trans (AffineEquiv.constVAdd ℝ (ℝ × ℝ) c)).toAffineMap
  have hφ_apply : ∀ x : ℝ × ℝ, φ x = c - x := fun x => by
    simp only [φ, AffineEquiv.coe_toAffineMap, AffineEquiv.trans_apply,
      LinearEquiv.coe_toAffineEquiv, LinearEquiv.neg_apply, AffineEquiv.constVAdd_apply,
      vadd_eq_add]
    abel
  have himg : φ '' (toReal '' (h₂.coeff.support : Set Pt)) =
      toReal '' (h₂.coeff.support : Set Pt) := by
    ext x
    simp only [Set.mem_image, hφ_apply, Finset.mem_coe]
    constructor
    · rintro ⟨y, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨(r - p.1, 1 - p.2), (hsupp p).mp hp, ?_⟩
      ext <;> simp [c, toReal]
    · rintro ⟨p, hp, rfl⟩
      refine ⟨toReal (r - p.1, 1 - p.2), ⟨(r - p.1, 1 - p.2), (hsupp p).mp hp, rfl⟩, ?_⟩
      ext <;> simp [c, toReal]
  have hconv : φ '' newtonPoly h₂ = newtonPoly h₂ := by
    unfold newtonPoly
    rw [AffineMap.image_convexHull, himg]
  refine ⟨c, fun x => ?_⟩
  constructor
  · intro hx
    rw [← hconv]
    exact ⟨x, hx, rfl⟩
  · intro hcx
    rw [← hconv] at hcx
    obtain ⟨y, hy, hyEq⟩ := hcx
    rw [hφ_apply] at hyEq
    have : y = x := by
      ext
      · have h1 := congrArg Prod.fst hyEq; dsimp at h1; linarith
      · have h2 := congrArg Prod.snd hyEq; dsimp at h2; linarith
    rwa [← this]

/-- Pulling back central symmetry of `newtonPoly` across `mapDomain e` and a monomial shift. -/
private theorem centrallySymmetric_newtonPoly_pullback (e : Pt ≃+ Pt) (s : Pt) {h : LPoly}
    (hcs : IsCentrallySymmetricSet (newtonPoly (mono s * AddMonoidAlgebra.mapDomain (⇑e) h))) :
    IsCentrallySymmetricSet (newtonPoly h) := by
  obtain ⟨c, hc⟩ := hcs
  let ψ : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ) :=
    (realLinearEquiv e).toAffineEquiv.trans (AffineEquiv.constVAdd ℝ (ℝ × ℝ) (toReal s))
  have hψ_pt : ∀ p : Pt, ψ (toReal p) = toReal (e p + s) := by
    intro p
    simp only [ψ, AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv,
      AffineEquiv.constVAdd_apply, vadd_eq_add]
    have h1 : (realLinearEquiv e) (toReal p) = toReal (e p) := realLin_toReal e.toAddMonoidHom p
    rw [h1]
    ext <;> simp [toReal, add_comm]
  have hsupp : (mono s * AddMonoidAlgebra.mapDomain (⇑e) h).coeff.support =
      h.coeff.support.image (fun p => e p + s) := by
    ext q
    simp only [Finsupp.mem_support_iff, Finset.mem_image, coeff_mono_mul, coeff_mapDomain_equiv]
    constructor
    · intro hne
      exact ⟨e.symm (q - s), hne, by rw [e.apply_symm_apply, sub_add_cancel]⟩
    · rintro ⟨p, hp, rfl⟩
      have : e.symm (e p + s - s) = p := by rw [add_sub_cancel_right, e.symm_apply_apply]
      rwa [this]
  have himg : ψ '' (toReal '' (h.coeff.support : Set Pt)) =
      toReal '' ((mono s * AddMonoidAlgebra.mapDomain (⇑e) h).coeff.support : Set Pt) := by
    rw [hsupp]
    ext x
    simp only [Set.mem_image, Finset.coe_image, Finset.mem_coe]
    constructor
    · rintro ⟨y, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨e p + s, ⟨p, hp, rfl⟩, (hψ_pt p).symm⟩
    · rintro ⟨q, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨toReal p, ⟨p, hp, rfl⟩, hψ_pt p⟩
  have hconv : ψ '' newtonPoly h = newtonPoly (mono s * AddMonoidAlgebra.mapDomain (⇑e) h) := by
    unfold newtonPoly
    rw [← AffineEquiv.coe_toAffineMap ψ, ψ.toAffineMap.image_convexHull,
      AffineEquiv.coe_toAffineMap ψ, himg]
  refine ⟨ψ.symm (c - ψ 0), fun x => ?_⟩
  have hlin : ∀ u : ℝ × ℝ, ψ (ψ.symm (c - ψ 0) - u) = c - ψ u := by
    intro u
    have hlin' : ∀ z : ℝ × ℝ, ψ z = (realLinearEquiv e) z + toReal s := fun z => by
      simp [ψ, AffineEquiv.trans_apply, vadd_eq_add, add_comm]
    have h0 : ψ 0 = toReal s := by rw [hlin', map_zero, zero_add]
    have hsym : (realLinearEquiv e) (ψ.symm (c - ψ 0)) = c - ψ 0 - toReal s := by
      have := ψ.apply_symm_apply (c - ψ 0)
      rw [hlin'] at this
      exact eq_sub_of_add_eq this
    rw [hlin', map_sub, hsym, h0, hlin']
    abel
  have hxiff : ∀ u : ℝ × ℝ,
      u ∈ newtonPoly h ↔ ψ u ∈ newtonPoly (mono s * AddMonoidAlgebra.mapDomain (⇑e) h) := by
    intro u
    rw [← hconv]
    exact ⟨fun hu => ⟨u, hu, rfl⟩, fun ⟨y, hy, hyEq⟩ => (ψ.injective hyEq) ▸ hy⟩
  rw [hxiff x, hxiff (ψ.symm (c - ψ 0) - x), hlin x]
  exact hc (ψ x)

/-- Shear fixes univariate polynomials in `x`. -/
private theorem mapDomain_shear_polyToLPoly (t : ℤ) (p : Polynomial ℤ) :
    AddMonoidAlgebra.mapDomain (⇑(shear t)) (polyToLPoly p) = polyToLPoly p := by
  ext q
  rw [coeff_mapDomain_equiv, polyToLPoly_coeff, polyToLPoly_coeff, shear_symm_apply]
  by_cases hq : q.2 = 0
  · simp [hq]
  · simp [hq]

/-- Shear `shear (-t0)` maps `twoRowPoly (geo g A) (T t0 * geo g B)` to
`blockXStep A g + mono (0, 1) * blockXStep B g`. -/
private theorem mapDomain_shear_twoRowPoly (t0 : ℤ) (A B g : ℕ) :
    AddMonoidAlgebra.mapDomain (⇑(shear (-t0)))
      (twoRowPoly (geo (g : ℤ) A) (T t0 * geo (g : ℤ) B)) =
      blockXStep A g + mono (0, 1) * blockXStep B g := by
  ext ⟨i, j⟩
  rw [coeff_mapDomain_equiv, shear_symm_apply]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_mono_mul, Prod.mk_sub_mk,
    sub_zero]
  rw [← coeff_row, row_twoRowPoly, ← coeff_row, row_blockXStep, ← coeff_row, row_blockXStep]
  by_cases hj0 : j = 0
  · subst hj0
    simp
  · by_cases hj1 : j = 1
    · subst hj1
      simp only [hj0, ↓reduceIte, sub_self, xcoeff_zero, zero_add, coeff_T_mul, mul_one]
      congr 1; ring
    · simp [hj0, hj1, show j - 1 ≠ 0 by omega]

/-- Row-level exact factorization in the case `n < N`: extracts `N > n ≥ 1`,
`c * q = blockPoly g`, `S₀`, shear `t0`, and exact formulas for `K, L, h₁, h₂`. -/
private theorem w1_i_rows_lt {K L : Finset Pt} (hK : LatticeConvex K) (hL : LatticeConvex L)
    {h₁ h₂ : LPoly} {c0 : Pt} (hfK : genFun K = h₁ * h₂)
    (hfL : genFun L = mono c0 * (h₁ * refl h₂))
    (hrow : ∀ p ∈ h₂.coeff.support, p.2 = 0 ∨ p.2 = 1)
    (hlo : ∃ p ∈ h₂.coeff.support, p.2 = 0)
    (hhi : ∃ p ∈ h₂.coeff.support, p.2 = 1)
    {lo hi : ℤ} (hlohi : lo ≤ hi) (hHlo : row h₁ lo ≠ 0) (hHhi : row h₁ hi ≠ 0)
    (hH0 : ∀ j, (j < lo ∨ hi < j) → row h₁ j = 0)
    {AK BK AL BL : ℤ → ℤ} (hABK : ∀ j, AK j ≤ BK j) (hABL : ∀ j, AL j ≤ BL j)
    (hKr : ∀ j i, (i, j) ∈ K ↔ AK j ≤ i ∧ i < BK j)
    (hLr : ∀ j i, (i, j) ∈ L ↔ AL j ≤ i ∧ i < BL j)
    (hNn : BL (lo - 1 + c0.2) - AL (lo - 1 + c0.2) < BK lo - AK lo) :
    ∃ (t0 : ℤ) (N n : ℕ) (S₀ : Finset Pt) (c q : Polynomial ℤ) (kc : ℤ) (wL : Pt),
      1 ≤ n ∧ n < N ∧ c * q = blockPoly (Nat.gcd N n) ∧
      let g := Nat.gcd N n
      let E := twoRowPoly (geo (g : ℤ) (N / g)) (T t0 * geo (g : ℤ) (n / g))
      h₂ = mono (kc, 0) * (polyToLPoly c * E) ∧
      h₁ = mono (-kc, 0) * (polyToLPoly q * genFun S₀) ∧
      genFun K = genFun S₀ * (polyToLPoly (blockPoly g) * E) ∧
      genFun L = mono wL * (genFun S₀ * refl (polyToLPoly (blockPoly g) * E)) := by
  have hG : ∀ j, j ≠ 0 → j ≠ 1 → row h₂ j = 0 := row_eq_zero_of_rows h₂ hrow
  have hP : row h₂ 0 ≠ 0 := by
    obtain ⟨p, hp, hp2⟩ := hlo
    have := row_ne_zero_of_mem h₂ p hp; rwa [hp2] at this
  have hQ : row h₂ 1 ≠ 0 := by
    obtain ⟨p, hp, hp2⟩ := hhi
    have := row_ne_zero_of_mem h₂ p hp; rwa [hp2] at this
  have hKrow : ∀ j, row (genFun K) j = ivl (AK j) (BK j) :=
    fun j => row_genFun_ivl K _ _ j (hKr j)
  have hLrow : ∀ j, row (genFun L) j = ivl (AL j) (BL j) :=
    fun j => row_genFun_ivl L _ _ j (hLr j)
  have hK1 : ∀ j, row h₁ j * row h₂ 0 + row h₁ (j - 1) * row h₂ 1 = ivl (AK j) (BK j) := by
    intro j; rw [← hKrow, hfK, row_mul_two _ _ hG]
  have hL1 : ∀ j, T c0.1 * (row h₁ (j - c0.2) * invert (row h₂ 0) +
      row h₁ (j - c0.2 + 1) * invert (row h₂ 1)) = ivl (AL j) (BL j) := by
    intro j; rw [← hLrow, hfL, row_mono_mul, row_mul_refl_two _ _ hG]
  set P := row h₂ 0
  set Q := row h₂ 1
  set H := row h₁
  have hb1 : H lo * P = ivl (AK lo) (BK lo) := by
    have := hK1 lo
    rwa [hH0 (lo - 1) (Or.inl (by omega)), zero_mul, add_zero] at this
  have hb2 : T c0.1 * (H lo * invert Q) = ivl (AL (lo - 1 + c0.2)) (BL (lo - 1 + c0.2)) := by
    have := hL1 (lo - 1 + c0.2)
    rwa [show lo - 1 + c0.2 - c0.2 + 1 = lo by ring, show lo - 1 + c0.2 - c0.2 = lo - 1 by ring,
      hH0 (lo - 1) (Or.inl (by omega)), zero_mul, zero_add] at this
  set Nz : ℤ := BK lo - AK lo
  set nz : ℤ := BL (lo - 1 + c0.2) - AL (lo - 1 + c0.2)
  have hN1 : 1 ≤ Nz := by
    have : AK lo < BK lo := lt_of_ivl_ne_zero (hABK lo) (hb1 ▸ mul_ne_zero hHlo hP)
    omega
  have hn1 : 1 ≤ nz := by
    have : AL (lo - 1 + c0.2) < BL (lo - 1 + c0.2) :=
      lt_of_ivl_ne_zero (hABL _) (hb2 ▸ mul_ne_zero (T_ne_zero c0.1) (mul_ne_zero hHlo (invert_ne_zero hQ)))
    omega
  set N : ℕ := Nz.toNat
  set n : ℕ := nz.toNat
  have hNz : (N : ℤ) = Nz := Int.toNat_of_nonneg (by omega)
  have hnz : (n : ℤ) = nz := Int.toNat_of_nonneg (by omega)
  have hn_pos : 1 ≤ n := by omega
  have hlt_Nn : n < N := by omega
  have hX1 : (T 1 - 1) * (H lo * P) = T (AK lo) * (T Nz - 1) := by
    rw [hb1, T_one_sub_one_mul_ivl _ _ (hABK lo), T_sub_T]
  have hX2 : (T 1 - 1) * (T c0.1 * (H lo * invert Q)) = T (AL (lo - 1 + c0.2)) * (T nz - 1) := by
    rw [hb2, T_one_sub_one_mul_ivl _ _ (hABL _), T_sub_T]
  have hstar : T (AK lo) * (T Nz - 1) * (T c0.1 * invert Q) =
      T (AL (lo - 1 + c0.2)) * (T nz - 1) * P := by
    linear_combination (-(T c0.1 * invert Q)) * hX1 + P * hX2
  have hPdvd : P ∣ T (N : ℤ) - 1 := by
    refine ⟨T (-(AK lo)) * (T 1 - 1) * H lo, ?_⟩
    have hT : (T (-(AK lo)) * T (AK lo) : XPoly) = 1 := by rw [← T_add]; exact T_eq_one (by ring)
    rw [hNz]; linear_combination (-(T (-(AK lo)))) * hX1 - (T Nz - 1) * hT
  obtain ⟨eP, rP, heP, hPe⟩ := invert_eq_of_dvd_T_sub_one (by omega : 0 < N) hPdvd
  have hevP : ev1 P ≠ 0 := by
    intro h0; have := congrArg ev1 hb1
    rw [map_mul, h0, mul_zero, ev1_ivl _ _ (hABK lo)] at this; omega
  have heP1 : eP = 1 := by
    have := congrArg ev1 hPe
    rw [ev1_invert, map_mul, map_mul, ev1_C, ev1_T, mul_one] at this
    rcases heP with h | h
    · exact h
    · rw [h] at this; exact absurd (by linarith : ev1 P = 0) hevP
  have hPr : invert P = T rP * P := by rw [hPe, heP1, map_one, one_mul]
  set g := Nat.gcd N n
  have hg : 1 ≤ g := Nat.gcd_pos_of_pos_left n (by omega)
  have hgN : (g : ℤ) * ((N / g : ℕ) : ℤ) = Nz := by
    rw [← hNz]; exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left N n)
  have hgn : (g : ℤ) * ((n / g : ℕ) : ℤ) = nz := by
    rw [← hnz]; exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right N n)
  set a : XPoly := geo (g : ℤ) (N / g)
  set b : XPoly := geo (g : ℤ) (n / g)
  have ha : (T (g : ℤ) - 1) * a = T Nz - 1 := by rw [T_sub_one_mul_geo, hgN]
  have hb : (T (g : ℤ) - 1) * b = T nz - 1 := by rw [T_sub_one_mul_geo, hgn]
  have ha0 : a ≠ 0 := geo_ne_zero _ (Nat.pos_iff_ne_zero.1 (Nat.div_pos
    (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left N n)) hg))
  have hinva : invert a = T ((g : ℤ) - Nz) * a := by
    rw [invert_geo]; exact congrArg (· * _) (T_congr (by linear_combination -hgN))
  have hinvb : invert b = T ((g : ℤ) - nz) * b := by
    rw [invert_geo]; exact congrArg (· * _) (T_congr (by linear_combination -hgn))
  have hu : (T (g : ℤ) - 1 : XPoly) ≠ 0 := T_sub_one_ne_zero (by omega)
  have hss : T (AK lo) * a * T c0.1 * invert Q = T (AL (lo - 1 + c0.2)) * b * P := by
    refine mul_left_cancel₀ hu ?_
    linear_combination hstar + (T (AK lo) * T c0.1 * invert Q) * ha -
      (T (AL (lo - 1 + c0.2)) * P) * hb
  set d0 : ℤ := AL (lo - 1 + c0.2) - AK lo - c0.1
  have haQ' : a * invert Q = T d0 * b * P := by
    have hT10 : (T (-(AK lo) - c0.1) * T (AK lo) * T c0.1 : XPoly) = 1 := by
      rw [← T_add, ← T_add]; exact T_eq_one (by ring)
    have hT11 : (T (-(AK lo) - c0.1) * T (AL (lo - 1 + c0.2)) : XPoly) = T d0 := by
      rw [← T_add]; exact T_congr (by ring)
    linear_combination (T (-(AK lo) - c0.1)) * hss - (a * invert Q) * hT10 + (b * P) * hT11
  set t0 : ℤ := rP + (Nz - nz) - d0
  have haQ : a * Q = T t0 * b * P := by
    have hinv := congrArg invert haQ'
    simp only [map_mul, invert_T, invert_invert, hinva, hinvb, hPr] at hinv
    have hT12 : (T (Nz - (g : ℤ)) * T ((g : ℤ) - Nz) : XPoly) = 1 := by
      rw [← T_add]; exact T_eq_one (by ring)
    have hT13 : (T (Nz - (g : ℤ)) * T (-d0) * T ((g : ℤ) - nz) * T rP : XPoly) = T t0 := by
      rw [← T_add, ← T_add, ← T_add]; exact T_congr (by ring)
    linear_combination (T (Nz - (g : ℤ))) * hinv - (a * Q) * hT12 + (b * P) * hT13
  set e1 : ℤ := c0.1 + rP
  have hKZ : ∀ j, a * ivl (AK j) (BK j) = a * (H j * P) + T t0 * b * (H (j - 1) * P) := by
    intro j; linear_combination (-a) * hK1 j + H (j - 1) * haQ
  have hT5 : (T e1 : XPoly) = T c0.1 * T rP := by rw [← T_add]
  have hT6 : (T (e1 + (Nz - nz) - t0) : XPoly) = T c0.1 * T d0 := by
    rw [← T_add]; exact T_congr (by simp only [e1, t0]; ring)
  have hLZ : ∀ j, a * ivl (AL (j - 1 + c0.2)) (BL (j - 1 + c0.2)) =
      T e1 * a * (H (j - 1) * P) + T (e1 + (Nz - nz) - t0) * b * (H j * P) := by
    intro j
    have hLj := hL1 (j - 1 + c0.2)
    rw [show j - 1 + c0.2 - c0.2 + 1 = j by ring, show j - 1 + c0.2 - c0.2 = j - 1 by ring] at hLj
    linear_combination (-a) * hLj + (a * T c0.1 * H (j - 1)) * hPr + (T c0.1 * H j) * haQ' -
      (a * H (j - 1) * P) * hT5 - (b * H j * P) * hT6
  have hlo' : ∀ j, j < lo → H j * P = 0 := fun j hj => by rw [hH0 j (Or.inl hj), zero_mul]
  have hgood := all_good hn1 (by omega) hg ha hb ha0 (fun j => H j * P) AK BK
    (fun j => AL (j - 1 + c0.2)) (fun j => BL (j - 1 + c0.2)) hABK (fun j => hABL _) hKZ hLZ lo hlo'
  choose sF mF hsm using hgood
  obtain ⟨Cx, hP_Cx⟩ := dvd_of_geo_mul_eq hn_pos hlt_Nn haQ
  have hQ_Cx : Q = T t0 * b * Cx := by
    refine mul_left_cancel₀ ha0 ?_
    rw [haQ, hP_Cx]; ring
  have hbg_mul : (T 1 - 1) * (blockPoly g).toLaurent = T (g : ℤ) - 1 := by
    rw [toLaurent_blockPoly, T_sub_one_mul_geo, one_mul]
  have hCxHlo : Cx * H lo = T (AK lo) * (blockPoly g).toLaurent := by
    have hX : (T 1 - 1 : XPoly) ≠ 0 := T_sub_one_ne_zero one_ne_zero
    refine mul_left_cancel₀ (mul_ne_zero hX ha0) ?_
    have h1 : (T 1 - 1) * (H lo * (a * Cx)) = T (AK lo) * ((T (g : ℤ) - 1) * a) := by
      rw [← hP_Cx, hX1, ha]
    rw [← hbg_mul] at h1
    linear_combination h1
  obtain ⟨c, q, kc, kq, hcq, hCx_eq, _⟩ := factor_blockPoly_of_xpoly hg hCxHlo
  have hc_dvd_Tg : c.toLaurent ∣ T (g : ℤ) - 1 := by
    refine ⟨(T 1 - 1) * q.toLaurent, ?_⟩
    calc T (g : ℤ) - 1 = (T 1 - 1) * (blockPoly g).toLaurent := hbg_mul.symm
      _ = (T 1 - 1) * (c * q).toLaurent := by rw [hcq]
      _ = c.toLaurent * ((T 1 - 1) * q.toLaurent) := by rw [map_mul]; ring
  obtain ⟨ec, r_c, hec, hcinv⟩ := invert_eq_of_dvd_T_sub_one (by omega : 0 < g) hc_dvd_Tg
  have hevc : ev1 c.toLaurent ≠ 0 := by
    intro h0
    have h1 := congrArg ev1 (congrArg Polynomial.toLaurent hcq)
    rw [map_mul, map_mul, h0, zero_mul, toLaurent_blockPoly, ev1_geo] at h1
    omega
  have hec1 : ec = 1 := by
    have h1 := congrArg ev1 hcinv
    rw [ev1_invert, map_mul, map_mul, ev1_C, ev1_T, mul_one] at h1
    rcases hec with h | h
    · exact h
    · rw [h] at h1; exact absurd (by linarith : ev1 c.toLaurent = 0) hevc
  have hc_pal : invert c.toLaurent = T r_c * c.toLaurent := by
    rw [hcinv, hec1, map_one, one_mul]
  let Srow : ℤ → XPoly := fun j => T (j * t0 + sF j) * geo (Nz + nz) (mF j)
  have hSrow_out : ∀ j, (j < lo ∨ hi < j) → Srow j = 0 := by
    intro j hj
    have h1 := hsm j
    rw [hH0 j hj, zero_mul, mul_zero] at h1
    have hGd0 : Gd g (Nz + nz) (sF j) (mF j) = 0 := (mul_eq_zero.mp h1.symm).resolve_left ha0
    have hm0 : mF j = 0 := (Gd_eq_zero_iff hg).mp hGd0
    simp [Srow, hm0, geo]
  have hSrow_01 : ∀ j k, (Srow j).coeff k = 0 ∨ (Srow j).coeff k = 1 := by
    intro j k
    simp only [Srow, coeff_T_mul]
    exact coeff_geo_01 (by omega : 1 ≤ Nz + nz) (mF j) (k - (j * t0 + sF j))
  obtain ⟨S₀, hS₀⟩ := ofRows_eq_genFun hSrow_out hSrow_01
  have hH_eq_row : ∀ j, H j = T (-kc) * q.toLaurent * Srow j := by
    intro j
    have ha_c0 : a * c.toLaurent ≠ 0 := by
      refine mul_ne_zero ha0 fun h0 => ?_
      have := congrArg ev1 h0; rw [map_zero] at this; exact hevc this
    refine mul_left_cancel₀ ha_c0 ?_
    have h1 := hsm j
    have hT : (T (j * t0) * T (-(j * t0)) : XPoly) = 1 := by rw [← T_add]; exact T_eq_one (by ring)
    have hTk : (T kc * T (-kc) : XPoly) = 1 := by rw [← T_add]; exact T_eq_one (by ring)
    have hGd : T (j * t0) * Gd g (Nz + nz) (sF j) (mF j) =
        c.toLaurent * q.toLaurent * Srow j := by
      simp only [Gd, Srow, ← toLaurent_blockPoly, ← hcq, map_mul, T_add]
      ring
    have h2 : H j * P = a * (c.toLaurent * q.toLaurent * Srow j) := by
      rw [← hGd]
      linear_combination T (j * t0) * h1 - (H j * P) * hT
    rw [hP_Cx, hCx_eq] at h2
    have h3 : T (-kc) * (H j * (a * (T kc * c.toLaurent))) =
        T (-kc) * (a * (c.toLaurent * q.toLaurent * Srow j)) := congrArg (T (-kc) * ·) h2
    linear_combination h3 - (a * c.toLaurent * H j) * hTk
  set E : LPoly := twoRowPoly a (T t0 * b)
  have hh₂_eq : h₂ = mono (kc, 0) * (polyToLPoly c * E) := by
    refine ext_row fun j => ?_
    have hE_rows : ∀ k, k ≠ 0 → k ≠ 1 → row E k = 0 := twoRowPoly_rows _ _
    rw [row_mono_mul, sub_zero, row_mul_two _ _ hE_rows, row_polyToLPoly, row_polyToLPoly,
      twoRowPoly_row0, twoRowPoly_row1]
    by_cases hj0 : j = 0
    · subst hj0
      simp only [↓reduceIte, zero_sub, show (-1 : ℤ) ≠ 0 by omega, zero_mul, add_zero]
      show P = T kc * (c.toLaurent * a)
      rw [hP_Cx, hCx_eq]; ring
    · by_cases hj1 : j = 1
      · subst hj1
        simp only [hj0, ↓reduceIte, sub_self, zero_mul, zero_add]
        show Q = T kc * (c.toLaurent * (T t0 * b))
        rw [hQ_Cx, hCx_eq]; ring
      · simp only [hj0, show j - 1 ≠ 0 by omega, ↓reduceIte, zero_mul, add_zero, mul_zero]
        exact hG j hj0 hj1
  have hh₁_eq : h₁ = mono (-kc, 0) * (polyToLPoly q * genFun S₀) := by
    refine ext_row fun j => ?_
    have hq_rows : ∀ k, k ≠ 0 → k ≠ 1 → row (polyToLPoly q) k = 0 := by
      intro k hk _; rw [row_polyToLPoly, ite_eq_right hk]
    rw [row_mono_mul, sub_zero, mul_comm (polyToLPoly q) (genFun S₀), row_mul_two _ _ hq_rows,
      row_polyToLPoly, row_polyToLPoly]
    simp only [↓reduceIte, one_ne_zero, mul_zero, add_zero, ← hS₀, row_ofRows_Icc hSrow_out]
    show H j = T (-kc) * (Srow j * q.toLaurent)
    rw [hH_eq_row j]; ring
  have hK_eq : genFun K = genFun S₀ * (polyToLPoly (blockPoly g) * E) := by
    rw [hfK, hh₁_eq, hh₂_eq]
    have hT : mono (-kc, 0) * mono (kc, 0) = (1 : LPoly) := mono_mul_mono_eq_one (by ext <;> simp)
    rw [← hcq, polyToLPoly_mul]
    linear_combination (polyToLPoly c * polyToLPoly q * genFun S₀ * E) * hT
  have hrefl_c : refl (polyToLPoly c) = mono (r_c, 0) * polyToLPoly c := by
    refine ext_row fun j => ?_
    rw [row_refl, row_mono_mul, sub_zero, row_polyToLPoly, row_polyToLPoly]
    by_cases hj : j = 0
    · subst hj; simp [hc_pal]
    · simp [hj, neg_eq_zero.not.mpr hj]
  have hbg_pal : refl (polyToLPoly (blockPoly g)) =
      mono (1 - (g : ℤ), 0) * polyToLPoly (blockPoly g) := by
    refine ext_row fun j => ?_
    rw [row_refl, row_mono_mul, sub_zero, row_polyToLPoly, row_polyToLPoly]
    by_cases hj : j = 0
    · subst hj
      simp only [neg_zero, ↓reduceIte, toLaurent_blockPoly, invert_geo, one_mul]
      congr 1; apply T_congr; omega
    · simp [hj, neg_eq_zero.not.mpr hj]
  have hL_eq : genFun L = mono (c0 + (r_c + (g : ℤ) - 1 - 2 * kc, 0)) *
      (genFun S₀ * refl (polyToLPoly (blockPoly g) * E)) := by
    rw [hfL, hh₁_eq, hh₂_eq, refl_mul, refl_mul, refl_mono, hrefl_c, refl_mul, hbg_pal]
    rw [← hcq, polyToLPoly_mul]
    have hT : mono c0 * mono (-kc, 0) * mono (-(kc, 0)) * mono (r_c, 0) =
        mono (c0 + (r_c + (g : ℤ) - 1 - 2 * kc, 0)) * mono (1 - (g : ℤ), 0) := by
      rw [← mono_add, ← mono_add, ← mono_add, ← mono_add]
      congr 1; ext <;> simp <;> ring
    linear_combination (polyToLPoly c * polyToLPoly q * genFun S₀ * refl E) * hT
  exact ⟨t0, N, n, S₀, c, q, kc, c0 + (r_c + (g : ℤ) - 1 - 2 * kc, 0),
    hn_pos, hlt_Nn, hcq, hh₂_eq, hh₁_eq, hK_eq, hL_eq⟩

/-! ### Theorem W1(i) -/

theorem theorem_W1_i_proof (K L : Finset Pt) (hK : InKZ2 K) (hL : InKZ2 L)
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
  obtain ⟨c₁, c₂, ε, hε, hfK0, hfL0⟩ := hRS
  obtain ⟨⟨u, hu_prim, hu_le⟩, hu_ge⟩ := hw1
  obtain ⟨e₁, g₁, hg₁_pos, he₁⟩ := exists_equiv_snd u (isPrimitive_ne_zero hu_prim)
  obtain ⟨p₀, hp₀, q₀, hq₀, hpq_ge⟩ := hu_ge u hu_prim
  have hg₁_eq : g₁ = 1 := by
    have hle1 := hu_le p₀ hp₀ q₀ hq₀
    have heq : u.1 * (p₀.1 - q₀.1) + u.2 * (p₀.2 - q₀.2) = g₁ * ((e₁ p₀).2 - (e₁ q₀).2) := by
      have hp := he₁ p₀; have hq := he₁ q₀; simp only [lin] at hp hq; linear_combination hp - hq
    rw [heq] at hpq_ge hle1
    have hprod : g₁ * ((e₁ p₀).2 - (e₁ q₀).2) = 1 := by omega
    have hpos2 : 0 < (e₁ p₀).2 - (e₁ q₀).2 := by nlinarith
    nlinarith
  set K₁ : Finset Pt := K.image (⇑e₁)
  set L₁ : Finset Pt := L.image (⇑e₁)
  set h₁' : LPoly := AddMonoidAlgebra.mapDomain (⇑e₁) h₁
  set h₂' : LPoly := AddMonoidAlgebra.mapDomain (⇑e₁) h₂
  have hK₁lc : LatticeConvex K₁ := latticeConvex_image_equiv e₁ hK.1
  have hL₁lc : LatticeConvex L₁ := latticeConvex_image_equiv e₁ hL.1
  have hh₂'_supp : ∀ p : Pt, p ∈ h₂'.coeff.support ↔ e₁.symm p ∈ h₂.coeff.support := by
    intro p
    simp only [Finsupp.mem_support_iff, h₂']
    rw [show p = e₁ (e₁.symm p) from (e₁.apply_symm_apply p).symm, coeff_mapDomain_equiv,
      e₁.symm_apply_apply]
  have hh₂'_ne : h₂'.coeff.support.Nonempty :=
    ⟨e₁ p₀, (hh₂'_supp _).mpr (by simpa using hp₀)⟩
  obtain ⟨pm, hpm, hpm_min⟩ := h₂'.coeff.support.exists_min_image (fun p => p.2) hh₂'_ne
  set y₀ : ℤ := pm.2
  set h₂'' : LPoly := mono (0, -y₀) * h₂'
  set h₁'' : LPoly := mono (e₁ c₁ + (0, y₀)) * h₁'
  set c' : Pt := e₁ c₂ - e₁ c₁ - (0, 2 * y₀)
  have hfK₁ : genFun K₁ = h₁'' * h₂'' := by
    rw [genFun_image_equiv, hfK0, mapDomain_equiv_mul, mapDomain_equiv_mul, mapDomain_equiv_mono]
    have hT : mono (e₁ c₁ + (0, y₀)) * mono (0, -y₀) = mono (e₁ c₁) := by
      rw [← mono_add]; congr 1; ext <;> simp
    simp only [h₁'', h₂'', h₁', h₂']
    linear_combination -(h₁' * h₂') * hT
  have hfL₁_eps : genFun L₁ = ε • (mono c' * (h₁'' * refl h₂'')) := by
    rw [genFun_image_equiv, hfL0, mapDomain_equiv_smul, mapDomain_equiv_mul, mapDomain_equiv_mul,
      mapDomain_equiv_mono, ← refl_mapDomain]
    congr 1
    simp only [h₁'', h₂'', h₁', h₂', refl_mul, refl_mono]
    have hT : mono c' * mono (e₁ c₁ + (0, y₀)) * mono (-(0, -y₀)) = mono (e₁ c₂) := by
      rw [← mono_add, ← mono_add]; congr 1; ext <;> simp [c'] <;> ring
    linear_combination -(h₁' * refl h₂') * hT
  have hK₁_ne : genFun K₁ ≠ 0 := by
    intro h0
    have hemp : K₁ = ∅ := genFun_eq_zero h0
    obtain ⟨p, hp⟩ := inKZ2_nonempty hK
    have : e₁ p ∈ K₁ := Finset.mem_image.mpr ⟨p, hp, rfl⟩
    rw [hemp] at this; exact Finset.notMem_empty _ this
  have hh₁''_ne : h₁'' ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hfK₁; exact hK₁_ne hfK₁
  have hε1 : ε = 1 := by
    rcases hε with h | h
    · exact h
    · exfalso
      have hKc : 0 < K₁.card := Finset.card_pos.mpr
        (by obtain ⟨p, hp⟩ := inKZ2_nonempty hK; exact ⟨e₁ p, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩)
      have hfL' : genFun L₁ = -(mono c' * (h₁'' * refl h₂'')) := by rw [hfL₁_eps, h]; simp
      have h1 := congrArg aug hfL'
      have h2 := congrArg aug hfK₁
      rw [aug_genFun, map_mul] at h2
      rw [aug_genFun, map_neg, map_mul, map_mul, aug_mono, aug_refl, one_mul, ← h2] at h1
      omega
  have hfL₁ : genFun L₁ = mono c' * (h₁'' * refl h₂'') := by rw [hfL₁_eps, hε1, one_smul]
  have hrow : ∀ p ∈ h₂''.coeff.support, p.2 = 0 ∨ p.2 = 1 := by
    intro p hp
    have hp' : p - (0, -y₀) ∈ h₂'.coeff.support := by
      rw [Finsupp.mem_support_iff]; rw [Finsupp.mem_support_iff, coeff_mono_mul] at hp; exact hp
    have hmin := hpm_min _ hp'
    have hle1 := hu_le (e₁.symm (p - (0, -y₀))) ((hh₂'_supp _).mp hp')
      (e₁.symm pm) ((hh₂'_supp _).mp hpm)
    have heq : u.1 * ((e₁.symm (p - (0, -y₀))).1 - (e₁.symm pm).1) +
        u.2 * ((e₁.symm (p - (0, -y₀))).2 - (e₁.symm pm).2) = (p - (0, -y₀)).2 - pm.2 := by
      have h1 := he₁ (e₁.symm (p - (0, -y₀)))
      have h2 := he₁ (e₁.symm pm)
      simp only [lin, hg₁_eq, one_mul, AddEquiv.apply_symm_apply] at h1 h2
      linear_combination h1 - h2
    rw [heq] at hle1
    simp only [Prod.snd_sub, sub_neg_eq_add] at hmin hle1
    omega
  have hlo : ∃ p ∈ h₂''.coeff.support, p.2 = 0 := by
    refine ⟨pm + (0, -y₀), ?_, by simp [y₀]⟩
    rw [Finsupp.mem_support_iff, coeff_mono_mul, add_sub_cancel_right]
    exact Finsupp.mem_support_iff.mp hpm
  have hhi : ∃ p ∈ h₂''.coeff.support, p.2 = 1 := by
    have hdiff : (e₁ p₀).2 - (e₁ q₀).2 = 1 := by
      have hle1 := hu_le p₀ hp₀ q₀ hq₀
      have heq : u.1 * (p₀.1 - q₀.1) + u.2 * (p₀.2 - q₀.2) = (e₁ p₀).2 - (e₁ q₀).2 := by
        have h1 := he₁ p₀; have h2 := he₁ q₀; simp only [lin, hg₁_eq, one_mul] at h1 h2
        linear_combination h1 - h2
      omega
    have hqmin := hpm_min (e₁ q₀) ((hh₂'_supp _).mpr (by simpa using hq₀))
    have hp_mem : e₁ p₀ + (0, -y₀) ∈ h₂''.coeff.support := by
      rw [Finsupp.mem_support_iff, coeff_mono_mul, add_sub_cancel_right]
      exact Finsupp.mem_support_iff.mp ((hh₂'_supp _).mpr (by simpa using hp₀))
    have hp_row := hrow _ hp_mem
    simp only [Prod.snd_add] at hp_row
    refine ⟨e₁ p₀ + (0, -y₀), hp_mem, by simp only [Prod.snd_add]; omega⟩
  obtain ⟨lo, hi, hlohi, hHlo, hHhi, hH0⟩ := exists_row_bounds h₁'' hh₁''_ne
  obtain ⟨AK, BK, hABK, hKr⟩ := exists_row_fns K₁ hK₁lc
  obtain ⟨AL, BL, hABL, hLr⟩ := exists_row_fns L₁ hL₁lc
  rcases lt_trichotomy (BL (lo - 1 + c'.2) - AL (lo - 1 + c'.2)) (BK lo - AK lo) with
    hlt | heq | hgt
  · -- Case `n < N`: direct application of `w1_i_rows_lt` + shear
    obtain ⟨t0, N, n, S₀, c, q, kc, wL, hn_pos, hlt_Nn, hcq, hh₂_eq, hh₁_eq, hK_eq, hL_eq⟩ :=
      w1_i_rows_lt hK₁lc hL₁lc hfK₁ hfL₁ hrow hlo hhi hlohi hHlo hHhi hH0 hABK hABL hKr hLr hlt
    set g := Nat.gcd N n
    set sh : Pt ≃+ Pt := shear (-t0)
    set e : Pt ≃+ Pt := e₁.trans sh
    set S : Finset Pt := S₀.image (⇑sh)
    have hAg : N / g * g = N := Nat.div_mul_cancel (Nat.gcd_dvd_left N n)
    have hBg : n / g * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_right N n)
    have hshE : AddMonoidAlgebra.mapDomain (⇑sh)
        (twoRowPoly (geo (g : ℤ) (N / g)) (T t0 * geo (g : ℤ) (n / g))) =
        blockXStep (N / g) g + mono (0, 1) * blockXStep (n / g) g :=
      mapDomain_shear_twoRowPoly t0 (N / g) (n / g) g
    have hshT : AddMonoidAlgebra.mapDomain (⇑sh)
        (polyToLPoly (blockPoly g) *
          twoRowPoly (geo (g : ℤ) (N / g)) (T t0 * geo (g : ℤ) (n / g))) =
        genFun (trapezoid (N - 1) (n - 1)) := by
      rw [mapDomain_equiv_mul, mapDomain_shear_polyToLPoly, hshE, mul_add,
        blockXStep_mul_blockPoly, hAg, mul_left_comm, blockXStep_mul_blockPoly, hBg,
        genFun_trapezoid_eq_blockXStep N n (by omega) hn_pos]
    refine ⟨e, 0, -(sh wL), N, n, N / g, n / g, S, c, q, 1,
      sh (-e₁ c₁ - (0, y₀) + (-kc, 0)), sh ((0, y₀) + (kc, 0)),
      hn_pos, hlt_Nn, hAg, hBg, ?_, ?_, Or.inl rfl, hcq, ?_, ?_⟩
    · rw [isDirectSum_iff_genFun, translateSet_zero, ← image_equiv_comp, genFun_image_equiv,
        hK_eq, mapDomain_equiv_mul, hshT, ← genFun_image_equiv]
    · rw [isDirectSum_iff_genFun, genFun_translateSet, genFun_negSet, ← image_equiv_comp,
        genFun_image_equiv, hL_eq, mapDomain_equiv_mul, mapDomain_equiv_mul,
        mapDomain_equiv_mono, ← refl_mapDomain, hshT, ← genFun_image_equiv]
      have hT : mono (-(sh wL)) * mono (sh wL) = (1 : LPoly) := mono_mul_mono_eq_one (by abel)
      linear_combination (genFun S * refl (genFun (trapezoid (N - 1) (n - 1)))) * hT
    · rw [one_smul, show AddMonoidAlgebra.mapDomain (⇑e) h₂ =
          AddMonoidAlgebra.mapDomain (⇑sh) h₂' from mapDomain_trans e₁ sh h₂]
      have hh₂'_eq : h₂' = mono (0, y₀) * h₂'' := by
        simp only [h₂'', ← mul_assoc, ← mono_add]
        have : ((0 : ℤ), y₀) + (0, -y₀) = 0 := by ext <;> simp
        rw [this, mono_zero, one_mul]
      rw [hh₂'_eq, hh₂_eq, ← mul_assoc, ← mono_add, mapDomain_equiv_mul, mapDomain_equiv_mono,
        mapDomain_equiv_mul, mapDomain_shear_polyToLPoly, hshE]
    · rw [one_smul, show AddMonoidAlgebra.mapDomain (⇑e) h₁ =
          AddMonoidAlgebra.mapDomain (⇑sh) h₁' from mapDomain_trans e₁ sh h₁]
      have hh₁'_eq : h₁' = mono (-e₁ c₁ - (0, y₀)) * h₁'' := by
        simp only [h₁'', ← mul_assoc, ← mono_add]
        have : -e₁ c₁ - (0, y₀) + (e₁ c₁ + (0, y₀)) = 0 := by abel
        rw [this, mono_zero, one_mul]
      rw [hh₁'_eq, hh₁_eq, ← mul_assoc, ← mono_add, mapDomain_equiv_mul, mapDomain_equiv_mono,
        mapDomain_equiv_mul, mapDomain_shear_polyToLPoly, ← genFun_image_equiv]
  · -- Case `n = N`: `newtonPoly h₂` is centrally symmetric, contradicting `hncs`
    exfalso
    have hG : ∀ j, j ≠ 0 → j ≠ 1 → row h₂'' j = 0 := row_eq_zero_of_rows h₂'' hrow
    have hP : row h₂'' 0 ≠ 0 := by
      obtain ⟨p, hp, hp2⟩ := hlo; have := row_ne_zero_of_mem h₂'' p hp; rwa [hp2] at this
    have hQ : row h₂'' 1 ≠ 0 := by
      obtain ⟨p, hp, hp2⟩ := hhi; have := row_ne_zero_of_mem h₂'' p hp; rwa [hp2] at this
    have hKrow : ∀ j, row (genFun K₁) j = ivl (AK j) (BK j) :=
      fun j => row_genFun_ivl K₁ _ _ j (hKr j)
    have hLrow : ∀ j, row (genFun L₁) j = ivl (AL j) (BL j) :=
      fun j => row_genFun_ivl L₁ _ _ j (hLr j)
    have hb1 : row h₁'' lo * row h₂'' 0 = ivl (AK lo) (BK lo) := by
      have := congrArg (fun F => row F lo) hfK₁
      rw [hKrow, row_mul_two _ _ hG, hH0 (lo - 1) (Or.inl (by omega)), zero_mul, add_zero] at this
      exact this.symm
    have hb2 : T c'.1 * (row h₁'' lo * invert (row h₂'' 1)) =
        ivl (AL (lo - 1 + c'.2)) (BL (lo - 1 + c'.2)) := by
      have := congrArg (fun F => row F (lo - 1 + c'.2)) hfL₁
      rw [hLrow, row_mono_mul, row_mul_refl_two _ _ hG,
        show lo - 1 + c'.2 - c'.2 + 1 = lo by ring, show lo - 1 + c'.2 - c'.2 = lo - 1 by ring,
        hH0 (lo - 1) (Or.inl (by omega)), zero_mul, zero_add] at this
      exact this.symm
    have hN1 : AK lo < BK lo := lt_of_ivl_ne_zero (hABK lo) (hb1 ▸ mul_ne_zero hHlo hP)
    have hX1 : (T 1 - 1) * (row h₁'' lo * row h₂'' 0) = T (AK lo) * (T (BK lo - AK lo) - 1) := by
      rw [hb1, T_one_sub_one_mul_ivl _ _ (hABK lo), T_sub_T]
    have hX2 : (T 1 - 1) * (T c'.1 * (row h₁'' lo * invert (row h₂'' 1))) =
        T (AL (lo - 1 + c'.2)) * (T (BK lo - AK lo) - 1) := by
      rw [hb2, T_one_sub_one_mul_ivl _ _ (hABL _), T_sub_T, heq]
    have hu : (T (BK lo - AK lo) - 1 : XPoly) ≠ 0 := T_sub_one_ne_zero (by omega)
    have hQs : invert (row h₂'' 1) = T (AL (lo - 1 + c'.2) - AK lo - c'.1) * row h₂'' 0 := by
      refine mul_left_cancel₀ (mul_ne_zero hu (mul_ne_zero (T_ne_zero (AK lo)) (T_ne_zero c'.1))) ?_
      have hT : (T (AK lo) * T c'.1 * T (AL (lo - 1 + c'.2) - AK lo - c'.1) : XPoly) =
          T (AL (lo - 1 + c'.2)) := by
        rw [← T_add, ← T_add]; exact T_congr (by ring)
      linear_combination (-(T c'.1 * invert (row h₂'' 1))) * hX1 + row h₂'' 0 * hX2 -
        ((T (BK lo - AK lo) - 1) * row h₂'' 0) * hT
    have hQeq : row h₂'' 1 = T (-(AL (lo - 1 + c'.2) - AK lo - c'.1)) * invert (row h₂'' 0) := by
      have := congrArg invert hQs
      rwa [invert_invert, map_mul, invert_T] at this
    exact hncs (centrallySymmetric_newtonPoly_pullback e₁ (0, -y₀)
      (centrallySymmetric_newtonPoly_of_rows hrow hQeq))
  · -- Case `n > N`: apply `w1_i_rows_lt` to `(L₁, K₁)` then reflect via `AddEquiv.neg Pt`
    set h₁_sw : LPoly := mono (c' + (0, -1)) * h₁''
    set h₂_sw : LPoly := mono (0, 1) * refl h₂''
    set c_sw : Pt := -c' + (0, 2)
    have hfL_sw : genFun L₁ = h₁_sw * h₂_sw := by
      rw [hfL₁]; simp only [h₁_sw, h₂_sw]
      have hT : mono (c' + (0, -1)) * mono (0, 1) = mono c' := by
        rw [← mono_add]; congr 1; ext <;> simp
      linear_combination -(h₁'' * refl h₂'') * hT
    have hfK_sw : genFun K₁ = mono c_sw * (h₁_sw * refl h₂_sw) := by
      rw [hfK₁]; simp only [h₁_sw, h₂_sw, c_sw, refl_mul, refl_mono, refl_refl]
      have hT : mono (-c' + (0, 2)) * mono (c' + (0, -1)) * mono (-(0, 1)) = (1 : LPoly) := by
        rw [← mono_add, ← mono_add]
        have : -c' + (0, 2) + (c' + (0, -1)) + -(0, 1) = 0 := by ext <;> simp <;> ring
        rw [this, mono_zero]
      linear_combination -(h₁'' * h₂'') * hT
    have hrow_sw : ∀ p ∈ h₂_sw.coeff.support, p.2 = 0 ∨ p.2 = 1 := by
      intro p hp
      rw [Finsupp.mem_support_iff, coeff_mono_mul, coeff_refl] at hp
      have hm := hrow (-(p - (0, 1))) (Finsupp.mem_support_iff.mpr hp)
      simp only [Prod.snd_neg, Prod.snd_sub] at hm
      omega
    have hlo_sw : ∃ p ∈ h₂_sw.coeff.support, p.2 = 0 := by
      obtain ⟨p, hp, hp2⟩ := hhi
      refine ⟨-p + (0, 1), ?_, by simp [hp2]⟩
      rw [Finsupp.mem_support_iff, coeff_mono_mul, add_sub_cancel_right, coeff_refl, neg_neg]
      exact Finsupp.mem_support_iff.mp hp
    have hhi_sw : ∃ p ∈ h₂_sw.coeff.support, p.2 = 1 := by
      obtain ⟨p, hp, hp2⟩ := hlo
      refine ⟨-p + (0, 1), ?_, by simp [hp2]⟩
      rw [Finsupp.mem_support_iff, coeff_mono_mul, add_sub_cancel_right, coeff_refl, neg_neg]
      exact Finsupp.mem_support_iff.mp hp
    set lo' : ℤ := lo + c'.2 - 1
    set hi' : ℤ := hi + c'.2 - 1
    have hrow_h1sw : ∀ j, row h₁_sw j = T c'.1 * row h₁'' (j - c'.2 + 1) := fun j => by
      simp only [h₁_sw, row_mono_mul, Prod.fst_add, Prod.snd_add, add_zero]
      congr 1; ring
    have hHlo' : row h₁_sw lo' ≠ 0 := by
      rw [hrow_h1sw, show lo' - c'.2 + 1 = lo by simp only [lo']; ring]
      exact mul_ne_zero (T_ne_zero _) hHlo
    have hHhi' : row h₁_sw hi' ≠ 0 := by
      rw [hrow_h1sw, show hi' - c'.2 + 1 = hi by simp only [hi']; ring]
      exact mul_ne_zero (T_ne_zero _) hHhi
    have hH0' : ∀ j, (j < lo' ∨ hi' < j) → row h₁_sw j = 0 := fun j hj => by
      rw [hrow_h1sw, hH0 (j - c'.2 + 1) (by omega), mul_zero]
    have hgt' : BK (lo' - 1 + c_sw.2) - AK (lo' - 1 + c_sw.2) < BL lo' - AL lo' := by
      have h1 : lo' - 1 + c_sw.2 = lo := by simp only [lo', c_sw, Prod.snd_add, Prod.snd_neg]; ring
      have h2 : lo' = lo - 1 + c'.2 := by simp only [lo']; ring
      rw [h1, h2]; exact hgt
    obtain ⟨t0, N, n, S₀, c, q, kc, wK, hn_pos, hlt_Nn, hcq, hh₂sw_eq, _, hL_eq, hK_eq⟩ :=
      w1_i_rows_lt hL₁lc hK₁lc hfL_sw hfK_sw hrow_sw hlo_sw hhi_sw (by omega : lo' ≤ hi')
        hHlo' hHhi' hH0' hABL hABK hLr hKr hgt'
    set g := Nat.gcd N n
    set sh : Pt ≃+ Pt := shear (-t0)
    set eNeg : Pt ≃+ Pt := AddEquiv.neg Pt
    set e : Pt ≃+ Pt := e₁.trans (eNeg.trans sh)
    set S : Finset Pt := (negSet S₀).image (⇑sh)
    have hAg : N / g * g = N := Nat.div_mul_cancel (Nat.gcd_dvd_left N n)
    have hBg : n / g * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_right N n)
    have hshE : AddMonoidAlgebra.mapDomain (⇑sh)
        (twoRowPoly (geo (g : ℤ) (N / g)) (T t0 * geo (g : ℤ) (n / g))) =
        blockXStep (N / g) g + mono (0, 1) * blockXStep (n / g) g :=
      mapDomain_shear_twoRowPoly t0 (N / g) (n / g) g
    have hshT : AddMonoidAlgebra.mapDomain (⇑sh)
        (polyToLPoly (blockPoly g) *
          twoRowPoly (geo (g : ℤ) (N / g)) (T t0 * geo (g : ℤ) (n / g))) =
        genFun (trapezoid (N - 1) (n - 1)) := by
      rw [mapDomain_equiv_mul, mapDomain_shear_polyToLPoly, hshE, mul_add,
        blockXStep_mul_blockPoly, hAg, mul_left_comm, blockXStep_mul_blockPoly, hBg,
        genFun_trapezoid_eq_blockXStep N n (by omega) hn_pos]
    have hK_neg : AddMonoidAlgebra.mapDomain (⇑e) (genFun K) =
        mono (sh (-wK)) * (genFun S * genFun (trapezoid (N - 1) (n - 1))) := by
      rw [show e = e₁.trans (eNeg.trans sh) from rfl, mapDomain_trans, mapDomain_trans,
        ← genFun_image_equiv e₁ K, hK_eq]
      change AddMonoidAlgebra.mapDomain (⇑sh) (refl _) = _
      rw [refl_mul, refl_mul, refl_mono, refl_refl, mapDomain_equiv_mul, mapDomain_equiv_mul,
        mapDomain_equiv_mono, hshT, ← genFun_negSet, ← genFun_image_equiv]
    have hL_neg : AddMonoidAlgebra.mapDomain (⇑e) (genFun L) =
        genFun S * refl (genFun (trapezoid (N - 1) (n - 1))) := by
      rw [show e = e₁.trans (eNeg.trans sh) from rfl, mapDomain_trans, mapDomain_trans,
        ← genFun_image_equiv e₁ L, hL_eq]
      change AddMonoidAlgebra.mapDomain (⇑sh) (refl _) = _
      rw [refl_mul, mapDomain_equiv_mul, ← genFun_negSet, ← genFun_image_equiv,
        ← refl_mapDomain, hshT]
    have hh₂_neg : AddMonoidAlgebra.mapDomain (⇑e) h₂ =
        mono (sh ((0, -y₀) + (kc, -1))) *
          (polyToLPoly c * (blockXStep (N / g) g + mono (0, 1) * blockXStep (n / g) g)) := by
      rw [show e = e₁.trans (eNeg.trans sh) from rfl, mapDomain_trans, mapDomain_trans]
      change AddMonoidAlgebra.mapDomain (⇑sh) (refl h₂') = _
      have hh₂'_refl : refl h₂' = mono (0, -y₀) * (mono (0, -1) * h₂_sw) := by
        simp only [h₂_sw, h₂'', refl_mul, refl_mono, ← mul_assoc, ← mono_add]
        have : ((0 : ℤ), -y₀) + (((0 : ℤ), -1) + (((0 : ℤ), 1) + -((0 : ℤ), -y₀))) = 0 := by
          ext <;> simp
        rw [this, mono_zero, one_mul]
      rw [hh₂'_refl, hh₂sw_eq, ← mul_assoc, ← mul_assoc, ← mono_add, ← mono_add,
        mapDomain_equiv_mul, mapDomain_equiv_mono, mapDomain_equiv_mul,
        mapDomain_shear_polyToLPoly, hshE]
      congr 2; ext <;> simp <;> ring
    have hh₁_neg : AddMonoidAlgebra.mapDomain (⇑e) h₁ =
        mono (sh (-wK) - e c₁ - sh ((0, -y₀) + (kc, -1))) * (polyToLPoly q * genFun S) := by
      set F₂ : LPoly := polyToLPoly c * (blockXStep (N / g) g + mono (0, 1) * blockXStep (n / g) g)
      have hF₂_ne : F₂ ≠ 0 := by
        intro h0
        have hK0' : AddMonoidAlgebra.mapDomain (⇑e) (genFun K) = 0 := by
          rw [hfK0, mapDomain_equiv_mul, mapDomain_equiv_mul, hh₂_neg, h0, mul_zero, mul_zero,
            mul_zero]
        have := congrArg (AddMonoidAlgebra.mapDomain (⇑e.symm)) hK0'
        rw [mapDomain_symm_mapDomain, AddMonoidAlgebra.mapDomain_zero] at this
        have hemp := genFun_eq_zero this
        obtain ⟨p, hp⟩ := inKZ2_nonempty hK
        rw [hemp] at hp; exact Finset.notMem_empty p hp
      refine mul_right_cancel₀ hF₂_ne ?_
      have hKe := congrArg (AddMonoidAlgebra.mapDomain (⇑e)) hfK0
      rw [hK_neg, mapDomain_equiv_mul, mapDomain_equiv_mul, mapDomain_equiv_mono, hh₂_neg] at hKe
      have hT_fac : genFun (trapezoid (N - 1) (n - 1)) = polyToLPoly q * F₂ := by
        rw [genFun_trapezoid_eq_blockXStep N n (by omega) hn_pos, ← hAg, ← hBg,
          ← blockXStep_mul_blockPoly, ← blockXStep_mul_blockPoly, ← mul_left_comm, ← mul_add,
          ← hcq, polyToLPoly_mul]
        simp only [F₂]; ring
      rw [hT_fac] at hKe
      have hM : mono (e c₁) * mono (sh ((0, -y₀) + (kc, -1))) *
          mono (sh (-wK) - e c₁ - sh ((0, -y₀) + (kc, -1))) = mono (sh (-wK)) := by
        rw [← mono_add, ← mono_add]; congr 1; abel
      have hMne : mono (e c₁) * mono (sh ((0, -y₀) + (kc, -1))) ≠ (0 : LPoly) := by
        rw [← mono_add]; exact fun h0 => by
          have := congrArg (fun F : LPoly => F.coeff (e c₁ + sh ((0, -y₀) + (kc, -1)))) h0
          simp [mono] at this
      refine mul_left_cancel₀ hMne ?_
      linear_combination -hKe - (polyToLPoly q * genFun S * F₂) * hM
    refine ⟨e, sh wK, 0, N, n, N / g, n / g, S, c, q, 1,
      sh (-wK) - e c₁ - sh ((0, -y₀) + (kc, -1)), sh ((0, -y₀) + (kc, -1)),
      hn_pos, hlt_Nn, hAg, hBg, ?_, ?_, Or.inl rfl, hcq, ?_, ?_⟩
    · rw [isDirectSum_iff_genFun, genFun_translateSet, genFun_image_equiv, hK_neg]
      have hT : mono (sh wK) * mono (sh (-wK)) = (1 : LPoly) :=
        mono_mul_mono_eq_one (by rw [← map_add, add_neg_cancel, map_zero])
      linear_combination (genFun S * genFun (trapezoid (N - 1) (n - 1))) * hT
    · rw [isDirectSum_iff_genFun, translateSet_zero, genFun_negSet, genFun_image_equiv, hL_neg]
    · rw [one_smul]; exact hh₂_neg
    · rw [one_smul]; exact hh₁_neg

/-! ### Theorem W1(ii) -/

/-- A divisor of `1` in `Polynomial ℤ` is `1` or `-1`. -/
private theorem poly_eq_one_or_neg_one_of_mul_eq_one {c q : Polynomial ℤ} (h : c * q = 1) :
    (c = 1 ∧ q = 1) ∨ (c = -1 ∧ q = -1) := by
  have hc0 : c ≠ 0 := by rintro rfl; rw [zero_mul] at h; exact zero_ne_one h
  have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at h; exact zero_ne_one h
  have hdeg : c.natDegree + q.natDegree = 0 := by
    rw [← Polynomial.natDegree_mul hc0 hq0, h, Polynomial.natDegree_one]
  have hcdeg : c.natDegree = 0 := by omega
  have hqdeg : q.natDegree = 0 := by omega
  have hcC : c = Polynomial.C (c.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hcdeg
  have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hqdeg
  have hmul : c.coeff 0 * q.coeff 0 = 1 := by
    have := congrArg (fun p : Polynomial ℤ => p.coeff 0) h
    simpa [Polynomial.mul_coeff_zero] using this
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hmul with h1 | h1
  · left
    have hq1 : q.coeff 0 = 1 := by rw [h1, one_mul] at hmul; exact hmul
    exact ⟨by rw [hcC, h1, map_one], by rw [hqC, hq1, map_one]⟩
  · right
    have hq1 : q.coeff 0 = -1 := by rw [h1] at hmul; omega
    exact ⟨by rw [hcC, h1, map_neg, map_one], by rw [hqC, hq1, map_neg, map_one]⟩

/-- Universal W1(ii) rigidity on any W1(i) direct-sum decomposition of a nontrivial pair. -/
private theorem w1_ii_universal {K L : Finset Pt} (hK : InKZ2 K) (hL : InKZ2 L)
    (hnt : ¬ InEquivClass L K) (e : Pt ≃+ Pt) (tK tL : Pt) (N n : ℕ) (S : Finset Pt)
    (c q : Polynomial ℤ) (hn : 1 ≤ n) (hNn : n < N)
    (hKS : IsDirectSum S (trapezoid (N - 1) (n - 1)) (translateSet (K.image e) tK))
    (hLS : IsDirectSum S (negSet (trapezoid (N - 1) (n - 1))) (translateSet (L.image e) tL))
    (hcq : c * q = blockPoly (Nat.gcd N n)) :
    N = n + 1 ∧ Nat.gcd N n = 1 ∧ (c = 1 ∨ c = -1) := by
  set K' : Finset Pt := translateSet (K.image e) tK
  set L' : Finset Pt := translateSet (L.image e) tL
  have hK' : InKZ2 K' := inKZ2_translateSet (inKZ2_image_equiv e hK) tK
  have hL' : InKZ2 L' := inKZ2_translateSet (inKZ2_image_equiv e hL) tL
  have hnt' : ¬ InEquivClass L' K' := by
    intro heq
    apply hnt
    have h1 : InEquivClass (L.image e) (K.image e) :=
      inEquivClass_trans (inEquivClass_symm (inEquivClass_translateSet _ tL))
        (inEquivClass_trans heq (inEquivClass_translateSet _ tK))
    have h2 := inEquivClass_map_equiv e.symm h1
    rwa [image_equiv_symm_image, image_equiv_symm_image] at h2
  have hN_eq : N = n + 1 := by
    by_contra hne
    have hge : n + 2 ≤ N := by omega
    exact hnt' (corollary_W1_5_proof K' L' hK' hL' N n hn hge S hKS hLS).2
  have hg1 : Nat.gcd N n = 1 := by
    rw [hN_eq]
    have hd1 : Nat.gcd (n + 1) n ∣ n + 1 := Nat.gcd_dvd_left (n + 1) n
    have hd2 : Nat.gcd (n + 1) n ∣ n := Nat.gcd_dvd_right (n + 1) n
    have hd : Nat.gcd (n + 1) n ∣ (n + 1) - n := Nat.dvd_sub hd1 hd2
    rw [Nat.add_sub_cancel_left] at hd
    exact Nat.dvd_one.mp hd
  rw [hg1] at hcq
  have hbp1 : blockPoly 1 = 1 := by simp [blockPoly]
  rw [hbp1] at hcq
  rcases poly_eq_one_or_neg_one_of_mul_eq_one hcq with ⟨hc1, _⟩ | ⟨hc1, _⟩
  · exact ⟨hN_eq, hg1, Or.inl hc1⟩
  · exact ⟨hN_eq, hg1, Or.inr hc1⟩

/-- Helper turning `IsDirectSum S T K'`, `IsDirectSum S (-T) L'` (with `K', L'` lattice-convex,
`L' ∉ [K']`, `0 ∈ S`, `1 ≤ n`) into `IsAL12Cor26PairWith n S K' L'`. -/
private theorem isAL12Cor26PairWith_of_directSum {n : ℕ} (hn : 1 ≤ n) {S K' L' : Finset Pt}
    (hS0 : (0 : Pt) ∈ S) (hK' : LatticeConvex K') (hL' : LatticeConvex L')
    (hnt' : ¬ InEquivClass L' K')
    (hKS : IsDirectSum S (trapezoid n (n - 1)) K')
    (hLS : IsDirectSum S (negSet (trapezoid n (n - 1))) L') :
    IsAL12Cor26PairWith n S K' L' := by
  have hKS_gf : genFun K' = genFun S * genFun (trapezoid n (n - 1)) :=
    (isDirectSum_iff_genFun _ _ _).mp hKS
  have hLS_gf : genFun L' = genFun S * refl (genFun (trapezoid n (n - 1))) := by
    rw [← genFun_negSet]; exact (isDirectSum_iff_genFun _ _ _).mp hLS
  have hnt_gf : (¬ ∃ v : Pt, genFun L' = mono v * genFun K') ∧
      ¬ ∃ v : Pt, genFun L' = mono v * refl (genFun K') := by
    rw [inEquivClass_iff_genFun, not_or] at hnt'
    exact hnt'
  obtain ⟨_, hlc, hedges, hncs⟩ :=
    cor26_shape_proof n (n - 1) (by omega) S K' L' hS0 hK' hL' hKS_gf hLS_gf hnt_gf
  exact ⟨hn, hS0, hKS, hLS, hlc, isTwoDim_conv_of_cor26 hS0 hlc hncs, hedges, hncs⟩

theorem theorem_W1_ii_proof (K L : Finset Pt) (hK : InKZ2 K) (hL : InKZ2 L)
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
  obtain ⟨e, tK, tL, N, n, a, b, S, c, q, σ, v₁, v₂, hn, hNn, ha, hb, hKS, hLS, hσ, hcq,
    hh₂, hh₁⟩ := theorem_W1_i_proof K L hK hL hKL.1 h₁ h₂ hRS h2d hw1 hncs
  obtain ⟨hNeq, hg1, _⟩ := w1_ii_universal hK hL hKL.2 e tK tL N n S c q hn hNn hKS hLS hcq
  subst hNeq
  have ha_eq : a = n + 1 := by rw [hg1, mul_one] at ha; exact ha
  have hb_eq : b = n := by rw [hg1, mul_one] at hb; exact hb
  rw [hg1, show blockPoly 1 = 1 by simp [blockPoly]] at hcq
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hgf := (isDirectSum_iff_genFun _ _ _).mp hKS
    rw [h] at hgf
    simp only [genFun, Finset.sum_empty, zero_mul] at hgf
    have hemp := genFun_eq_zero hgf
    obtain ⟨p, hp⟩ := inKZ2_nonempty hK
    have : e p + tK ∈ translateSet (K.image e) tK :=
      Finset.mem_image.mpr ⟨e p, Finset.mem_image.mpr ⟨p, hp, rfl⟩, rfl⟩
    rw [hemp] at this; exact Finset.notMem_empty _ this
  obtain ⟨s₀, hs₀⟩ := hS_ne
  set S' : Finset Pt := translateSet S (-s₀)
  set tK' : Pt := tK + (-s₀)
  set tL' : Pt := tL + (-s₀)
  have hS'0 : (0 : Pt) ∈ S' := Finset.mem_image.mpr ⟨s₀, hs₀, by abel⟩
  have hKS' : IsDirectSum S' (trapezoid n (n - 1)) (translateSet (K.image e) tK') := by
    rw [isDirectSum_iff_genFun, show translateSet (K.image e) tK' =
        translateSet (translateSet (K.image e) tK) (-s₀) from (translateSet_add _ _ _).symm,
      genFun_translateSet, (isDirectSum_iff_genFun _ _ _).mp hKS, genFun_translateSet,
      show n + 1 - 1 = n from Nat.add_sub_cancel n 1, mul_assoc]
  have hLS' : IsDirectSum S' (negSet (trapezoid n (n - 1))) (translateSet (L.image e) tL') := by
    rw [isDirectSum_iff_genFun, show translateSet (L.image e) tL' =
        translateSet (translateSet (L.image e) tL) (-s₀) from (translateSet_add _ _ _).symm,
      genFun_translateSet, (isDirectSum_iff_genFun _ _ _).mp hLS, genFun_translateSet,
      show n + 1 - 1 = n from Nat.add_sub_cancel n 1, mul_assoc]
  have hnt' : ¬ InEquivClass (translateSet (L.image e) tL') (translateSet (K.image e) tK') := by
    intro heq
    apply hKL.2
    have h1 : InEquivClass (L.image e) (K.image e) :=
      inEquivClass_trans (inEquivClass_symm (inEquivClass_translateSet _ tL'))
        (inEquivClass_trans heq (inEquivClass_translateSet _ tK'))
    have h2 := inEquivClass_map_equiv e.symm h1
    rwa [image_equiv_symm_image, image_equiv_symm_image] at h2
  have hcor := isAL12Cor26PairWith_of_directSum hn hS'0
    (latticeConvex_translateSet (latticeConvex_image_equiv e hK.1) tK')
    (latticeConvex_translateSet (latticeConvex_image_equiv e hL.1) tL')
    hnt' hKS' hLS'
  have hE_eq : blockXStep a (Nat.gcd (n + 1) n) +
      mono (0, 1) * blockXStep b (Nat.gcd (n + 1) n) = genFun (trapezoid n (n - 1)) := by
    rw [ha_eq, hb_eq, hg1, ← genFun_trapezoid_eq_blockXStep (n + 1) n (by omega) hn]
    rfl
  have hS_gf : genFun S = mono s₀ * genFun S' := by
    rw [genFun_translateSet, ← mul_assoc, mono_mul_mono_eq_one (by abel), one_mul]
  have hGC : GeometricallyConstructible K L := by
    refine ⟨S'.image (⇑e.symm), (trapezoid n (n - 1)).image (⇑e.symm),
      translateSet K (e.symm tK'), translateSet L (e.symm tL'),
      inEquivClass_translateSet K _, inEquivClass_translateSet L _, ?_, ?_⟩
    · rw [isDirectSum_iff_genFun, genFun_translateSet, genFun_image_equiv, genFun_image_equiv,
        ← mapDomain_equiv_mul, ← (isDirectSum_iff_genFun _ _ _).mp hKS',
        genFun_translateSet, genFun_image_equiv, mapDomain_equiv_mul, mapDomain_equiv_mono,
        mapDomain_symm_mapDomain]
    · rw [isDirectSum_iff_genFun, genFun_translateSet, genFun_image_equiv, genFun_negSet,
        genFun_image_equiv, refl_mapDomain, ← genFun_negSet, ← mapDomain_equiv_mul,
        ← (isDirectSum_iff_genFun _ _ _).mp hLS', genFun_translateSet, genFun_image_equiv,
        mapDomain_equiv_mul, mapDomain_equiv_mono, mapDomain_symm_mapDomain]
  refine ⟨?_, hGC, fun e' tK0 tL0 N0 n0 S0 c0 q0 hn0 hNn0 hKS0 hLS0 hcq0 =>
    w1_ii_universal hK hL hKL.2 e' tK0 tL0 N0 n0 S0 c0 q0 hn0 hNn0 hKS0 hLS0 hcq0⟩
  rcases poly_eq_one_or_neg_one_of_mul_eq_one hcq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨e, tK', tL', n, S', σ, v₁ + s₀, v₂, hcor, hσ, ?_, ?_⟩
    · rw [hh₂, polyToLPoly_one, one_mul, hE_eq]
    · rw [hh₁, polyToLPoly_one, one_mul, hS_gf, ← mul_assoc, ← mono_add]
  · have hpm1 : polyToLPoly (-1 : Polynomial ℤ) = (-1 : ℤ) • (1 : LPoly) := by
      refine ext_row fun j => ?_
      rw [row_polyToLPoly, row_smul, map_neg, map_one]
      have h1 : row (1 : LPoly) j = if j = 0 then (1 : XPoly) else 0 := by
        rw [← polyToLPoly_one, row_polyToLPoly, map_one]
      rw [h1]
      by_cases hj : j = 0 <;> simp [hj]
    refine ⟨e, tK', tL', n, S', -σ, v₁ + s₀, v₂, hcor, by omega, ?_, ?_⟩
    · rw [hh₂, hpm1, hE_eq, smul_mul_assoc, one_mul, mul_smul_comm, smul_smul, mul_neg, mul_one]
    · rw [hh₁, hpm1, hS_gf, smul_mul_assoc, one_mul, mul_smul_comm, smul_smul, mul_neg, mul_one,
        ← mul_assoc, ← mono_add]

/-! ### Theorem W1(iii) -/

theorem theorem_W1_iii_proof (K L : Finset Pt) (hK : InKZ2 K) (hL : InKZ2 L)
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
  have hLneg : InKZ2 (negSet L) := inKZ2_negSet hL
  have hKLneg : Homometric K (negSet L) := by
    rw [homometric_iff_poly] at hKL ⊢
    unfold HomometricPoly at hKL ⊢
    rw [genFun_negSet, refl_refl, mul_comm (refl (genFun L)), hKL]
  have hRSneg : IsRSFactorization K (negSet L) h₂ h₁ := by
    rcases hRS with ⟨c₁, c₂, ε, hε, hfK, hfL⟩
    refine ⟨c₁, -c₂, ε, hε, by rw [hfK, mul_comm h₁ h₂], ?_⟩
    rw [genFun_negSet, hfL, refl_smul, refl_mul, refl_mul, refl_mono, refl_refl]
    congr 1; ring
  constructor
  · obtain ⟨e, tK, tL, N, n, a, b, S, c, q, σ, v₂, v₁, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
      theorem_W1_i_proof K (negSet L) hK hLneg hKLneg h₂ h₁ hRSneg h2d hw1 hncs
    exact ⟨e, tK, tL, N, n, a, b, S, c, q, σ, v₁, v₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  · intro hnt
    have hnt_neg : ¬ InEquivClass (negSet L) K := fun h =>
      hnt (inEquivClass_trans (inEquivClass_symm (inEquivClass_negSet L)) h)
    obtain ⟨⟨e, tK, tL, n, S, σ, v₂, v₁, hcor, hσ, hh₁, hh₂⟩, hGCneg, huniv⟩ :=
      theorem_W1_ii_proof K (negSet L) hK hLneg ⟨hKLneg, hnt_neg⟩ h₂ h₁ hRSneg h2d hw1 hncs
    refine ⟨⟨e, tK, tL, n, S, σ, v₁, v₂, hcor, hσ, hh₁, hh₂⟩, ?_, huniv⟩
    rcases hGCneg with ⟨S', T', K', L', hK'K, hL'nL, hDS1, hDS2⟩
    exact ⟨S', T', K', L', hK'K, inEquivClass_trans hL'nL (inEquivClass_negSet L), hDS1, hDS2⟩

/-! ### Corollary W1.2 -/

/-- Converts `SWConcl K L` (from `SmallWidth`) for a nontrivial pair in `K(ℤ²)`
directly into `EquivToAL12Cor26Pair K L`. -/
private theorem equivToAL12Cor26Pair_of_SWConcl {K L : Finset Pt} (hK : InKZ2 K) (hL : InKZ2 L)
    (hnt : ¬ InEquivClass L K) (hsw : SWConcl K L) :
    EquivToAL12Cor26Pair K L := by
  have hnt_gf : (¬ ∃ v : Pt, genFun L = mono v * genFun K) ∧
      ¬ ∃ v : Pt, genFun L = mono v * refl (genFun K) := by
    rw [inEquivClass_iff_genFun, not_or] at hnt
    exact hnt
  rcases hsw with h1 | h2 | ⟨e, n, S, v, w, hn, hKeq, hLeq⟩
  · exact absurd h1 hnt_gf.1
  · exact absurd h2 hnt_gf.2
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h] at hKeq
    simp only [genFun, Finset.sum_empty, zero_mul, AddMonoidAlgebra.mapDomain_zero, mul_zero] at hKeq
    have hemp := genFun_eq_zero hKeq
    obtain ⟨p, hp⟩ := inKZ2_nonempty hK
    rw [hemp] at hp; exact Finset.notMem_empty p hp
  obtain ⟨s₀, hs₀⟩ := hS_ne
  set S' : Finset Pt := translateSet S (-s₀)
  have hS'0 : (0 : Pt) ∈ S' := Finset.mem_image.mpr ⟨s₀, hs₀, by abel⟩
  set e' : Pt ≃+ Pt := e.symm
  set t : Pt := -e.symm v + (-s₀)
  have hK'eq : genFun (translateSet (K.image e') t) = genFun S' * genFun (trapezoid n (n - 1)) := by
    rw [genFun_translateSet, genFun_image_equiv, hKeq, mapDomain_equiv_mul, mapDomain_equiv_mono,
      mapDomain_symm_mapDomain, genFun_translateSet]
    have hT : mono (-e.symm v + -s₀) * mono (e' v) = mono (-s₀) := by
      rw [← mono_add]; congr 1; simp only [e']; abel
    linear_combination (genFun S * genFun (trapezoid n (n - 1))) * hT
  have hK'lc : LatticeConvex (translateSet (K.image e') t) :=
    latticeConvex_translateSet (latticeConvex_image_equiv e' hK.1) t
  rcases hLeq with hL1 | hL2
  · set L' : Finset Pt := translateSet L (v - w)
    have hL'in : InEquivClass L' L := inEquivClass_translateSet L (v - w)
    have hL''eq : genFun (translateSet (L'.image e') t) =
        genFun S' * refl (genFun (trapezoid n (n - 1))) := by
      rw [genFun_translateSet, genFun_image_equiv, genFun_translateSet, hL1,
        mapDomain_equiv_mul, mapDomain_equiv_mul, mapDomain_equiv_mono, mapDomain_equiv_mono,
        mapDomain_symm_mapDomain, genFun_translateSet]
      have hT : mono (-e.symm v + -s₀) * (mono (e' (v - w)) * mono (e' w)) = mono (-s₀) := by
        rw [← mono_add, ← mono_add, ← map_add, sub_add_cancel]; congr 1; simp only [e']; abel
      linear_combination (genFun S * refl (genFun (trapezoid n (n - 1)))) * hT
    have hL''lc : LatticeConvex (translateSet (L'.image e') t) :=
      latticeConvex_translateSet (latticeConvex_image_equiv e' (latticeConvex_translateSet hL.1 _)) t
    have hnt' : ¬ InEquivClass (translateSet (L'.image e') t) (translateSet (K.image e') t) := by
      intro heq; apply hnt
      have h1 : InEquivClass (L'.image e') (K.image e') :=
        inEquivClass_trans (inEquivClass_symm (inEquivClass_translateSet _ t))
          (inEquivClass_trans heq (inEquivClass_translateSet _ t))
      have h2 := inEquivClass_map_equiv e'.symm h1
      rw [image_equiv_symm_image, image_equiv_symm_image] at h2
      exact inEquivClass_trans (inEquivClass_symm hL'in) h2
    refine ⟨e', t, L', hL'in, n, S', isAL12Cor26PairWith_of_directSum hn hS'0 hK'lc hL''lc hnt'
      ((isDirectSum_iff_genFun _ _ _).mpr hK'eq)
      ((isDirectSum_iff_genFun _ _ _).mpr (by rw [genFun_negSet]; exact hL''eq))⟩
  · set L' : Finset Pt := translateSet (negSet L) (v + w)
    have hL'in : InEquivClass L' L := ⟨v + w, Or.inr rfl⟩
    have hL''eq : genFun (translateSet (L'.image e') t) =
        genFun S' * refl (genFun (trapezoid n (n - 1))) := by
      rw [genFun_translateSet, genFun_image_equiv, genFun_translateSet, genFun_negSet, hL2,
        refl_mul, refl_mono, refl_refl, mapDomain_equiv_mul, mapDomain_equiv_mul,
        mapDomain_equiv_mono, mapDomain_equiv_mono, mapDomain_symm_mapDomain, genFun_translateSet]
      have hT : mono (-e.symm v + -s₀) * (mono (e' (v + w)) * mono (e' (-w))) = mono (-s₀) := by
        rw [← mono_add, ← mono_add, ← map_add, add_neg_cancel_right]; congr 1; simp only [e']; abel
      linear_combination (genFun S * refl (genFun (trapezoid n (n - 1)))) * hT
    have hL''lc : LatticeConvex (translateSet (L'.image e') t) :=
      latticeConvex_translateSet (latticeConvex_image_equiv e'
        (latticeConvex_translateSet (latticeConvex_negSet hL.1) _)) t
    have hnt' : ¬ InEquivClass (translateSet (L'.image e') t) (translateSet (K.image e') t) := by
      intro heq; apply hnt
      have h1 : InEquivClass (L'.image e') (K.image e') :=
        inEquivClass_trans (inEquivClass_symm (inEquivClass_translateSet _ t))
          (inEquivClass_trans heq (inEquivClass_translateSet _ t))
      have h2 := inEquivClass_map_equiv e'.symm h1
      rw [image_equiv_symm_image, image_equiv_symm_image] at h2
      exact inEquivClass_trans (inEquivClass_symm hL'in) h2
    refine ⟨e', t, L', hL'in, n, S', isAL12Cor26PairWith_of_directSum hn hS'0 hK'lc hL''lc hnt'
      ((isDirectSum_iff_genFun _ _ _).mpr hK'eq)
      ((isDirectSum_iff_genFun _ _ _).mpr (by rw [genFun_negSet]; exact hL''eq))⟩

theorem corollary_W1_2_proof (K L : Finset Pt) (hK : InKZ2 K) (hL : InKZ2 L)
    (hKL : NontriviallyHomometric K L) (hw : LatticeWidthLE K 3) :
    EquivToAL12Cor26Pair K L :=
  equivToAL12Cor26Pair_of_SWConcl hK hL hKL.2
    (small_width_pairs_proof K L hK.1 hL.1 ((homometric_iff_poly K L).mp hKL.1)
      (latticeWidthLE_imp_le0 hw))

/-! ### Corollary W1.3 -/

private theorem geometricallyConstructible_of_equivToAL12Cor26Pair {K L : Finset Pt}
    (h : EquivToAL12Cor26Pair K L) : GeometricallyConstructible K L := by
  rcases h with ⟨e, t, L', hL'in, n, S, _, _, hKS, hLS, _, _, _, _⟩
  refine ⟨S.image (⇑e.symm), (trapezoid n (n - 1)).image (⇑e.symm),
    translateSet K (e.symm t), translateSet L' (e.symm t),
    inEquivClass_translateSet K _,
    inEquivClass_trans (inEquivClass_translateSet L' _) hL'in, ?_, ?_⟩
  · rw [isDirectSum_iff_genFun, genFun_translateSet, genFun_image_equiv, genFun_image_equiv,
      ← mapDomain_equiv_mul, ← (isDirectSum_iff_genFun _ _ _).mp hKS,
      genFun_translateSet, genFun_image_equiv, mapDomain_equiv_mul, mapDomain_equiv_mono,
      mapDomain_symm_mapDomain]
  · rw [isDirectSum_iff_genFun, genFun_translateSet, genFun_image_equiv, genFun_negSet,
      genFun_image_equiv, refl_mapDomain, ← genFun_negSet, ← mapDomain_equiv_mul,
      ← (isDirectSum_iff_genFun _ _ _).mp hLS, genFun_translateSet, genFun_image_equiv,
      mapDomain_equiv_mul, mapDomain_equiv_mono, mapDomain_symm_mapDomain]

/-- If `(K, L)` is nontrivially homometric in `K(ℤ²)` and not equivalent to an
AL12 Corollary 2.6 pair, then `h₂` has lattice width at least `2` in any RS
factorization `(h₁, h₂)`. -/
private theorem factor_width_ge_two {K L : Finset Pt} (hK : InKZ2 K) (hL : InKZ2 L)
    (hKL : NontriviallyHomometric K L) (hnot : ¬ EquivToAL12Cor26Pair K L)
    {h₁ h₂ : LPoly} (hRS : IsRSFactorization K L h₁ h₂) :
    LatticeWidthGE h₂.coeff.support 2 := by
  intro u hu
  by_contra hlt
  push Not at hlt
  have hle1 : ∀ p ∈ h₂.coeff.support, ∀ q ∈ h₂.coeff.support,
      u.1 * (p.1 - q.1) + u.2 * (p.2 - q.2) ≤ 1 := fun p hp q hq => by
    have := hlt p hp q hq; omega
  obtain ⟨c₁, c₂, ε, hε, hfK, hfL⟩ := hRS
  obtain ⟨e, g, hg, he⟩ := exists_equiv_snd u (isPrimitive_ne_zero hu)
  set K₁ : Finset Pt := K.map e.toEquiv.toEmbedding
  set L₁ : Finset Pt := L.map e.toEquiv.toEmbedding
  set h₁' : LPoly := mono (e c₁) * AddMonoidAlgebra.mapDomain (⇑e) h₁
  set h₂' : LPoly := AddMonoidAlgebra.mapDomain (⇑e) h₂
  have hfK₁ : genFun K₁ = h₁' * h₂' := by
    rw [genFun_map, hfK, mapDomain_equiv_mul, mapDomain_equiv_mul, mapDomain_equiv_mono]
    simp only [h₁', h₂']; ring
  have hfL₁ : genFun L₁ = ε • (mono (e c₂ - e c₁) * (h₁' * refl h₂')) := by
    rw [genFun_map, hfL, mapDomain_equiv_smul, mapDomain_equiv_mul, mapDomain_equiv_mul,
      mapDomain_equiv_mono, ← refl_mapDomain]
    congr 1
    have hT : mono (e c₂ - e c₁) * mono (e c₁) = mono (e c₂) := by
      rw [← mono_add, sub_add_cancel]
    simp only [h₁', h₂']
    linear_combination -(AddMonoidAlgebra.mapDomain (⇑e) h₁ * refl (AddMonoidAlgebra.mapDomain (⇑e) h₂)) * hT
  have hK₁0 : genFun K₁ ≠ 0 := by
    intro h0
    have hemp := genFun_eq_zero h0
    obtain ⟨p, hp⟩ := inKZ2_nonempty hK
    have : e p ∈ K₁ := Finset.mem_map.mpr ⟨p, hp, rfl⟩
    rw [hemp] at this; exact Finset.notMem_empty _ this
  have hrow1 : ∀ t ∈ h₂'.coeff.support, ∀ t' ∈ h₂'.coeff.support, t.2 - t'.2 ≤ 1 := by
    intro t ht t' ht'
    have hts : e.symm t ∈ h₂.coeff.support := by
      rw [Finsupp.mem_support_iff, coeff_mapDomain_equiv] at ht
      exact Finsupp.mem_support_iff.mpr ht
    have ht's : e.symm t' ∈ h₂.coeff.support := by
      rw [Finsupp.mem_support_iff, coeff_mapDomain_equiv] at ht'
      exact Finsupp.mem_support_iff.mpr ht'
    have h1 := hle1 _ hts _ ht's
    have h2 : u.1 * ((e.symm t).1 - (e.symm t').1) + u.2 * ((e.symm t).2 - (e.symm t').2) =
        g * (t.2 - t'.2) := by
      have ha := he (e.symm t); have hb := he (e.symm t')
      simp only [lin, AddEquiv.apply_symm_apply] at ha hb
      linear_combination ha - hb
    rw [h2] at h1
    by_contra hcon
    have : 2 ≤ t.2 - t'.2 := by omega
    nlinarith
  have hsw₁ : SWConcl K₁ L₁ :=
    sw_core_rows width_one_factor_proof (latticeConvex_map e hK.1) (latticeConvex_map e hL.1)
      hε hfK₁ hfL₁ hK₁0 hrow1
  have hsw : SWConcl K L := SWConcl_of_map e hsw₁
  exact hnot (equivToAL12Cor26Pair_of_SWConcl hK hL hKL.2 hsw)

theorem corollary_W1_3_proof (K L : Finset Pt) (hK : InKZ2 K) (hL : InKZ2 L)
    (hKL : NontriviallyHomometric K L)
    (hnot : ¬ GeometricallyConstructible K L ∨
      (GeometricallyConstructible K L ∧ ¬ EquivToAL12Cor26Pair K L)) :
    (∀ h₁ h₂ : LPoly, IsRSFactorization K L h₁ h₂ →
      LatticeWidthGE h₁.coeff.support 2 ∧ LatticeWidthGE h₂.coeff.support 2) ∧
    LatticeWidthGE K 4 ∧ LatticeWidthGE L 4 := by
  have hnot_cor : ¬ EquivToAL12Cor26Pair K L := by
    rcases hnot with hngc | ⟨_, hnc⟩
    · exact fun h => hngc (geometricallyConstructible_of_equivToAL12Cor26Pair h)
    · exact hnc
  have hnot_cor_neg : ¬ EquivToAL12Cor26Pair K (negSet L) := by
    rintro ⟨e, t, L', hL'in, hcor⟩
    exact hnot_cor ⟨e, t, L', inEquivClass_trans hL'in (inEquivClass_negSet L), hcor⟩
  have hfac : ∀ h₁ h₂ : LPoly, IsRSFactorization K L h₁ h₂ →
      LatticeWidthGE h₁.coeff.support 2 ∧ LatticeWidthGE h₂.coeff.support 2 := by
    intro h₁ h₂ hRS
    refine ⟨?_, factor_width_ge_two hK hL hKL hnot_cor hRS⟩
    have hLneg : InKZ2 (negSet L) := inKZ2_negSet hL
    have hKLneg : NontriviallyHomometric K (negSet L) := by
      refine ⟨?_, fun h => hKL.2 (inEquivClass_trans (inEquivClass_symm (inEquivClass_negSet L)) h)⟩
      rw [homometric_iff_poly]
      unfold HomometricPoly
      rw [genFun_negSet, refl_refl, mul_comm (refl (genFun L))]
      exact (homometric_iff_poly K L).mp hKL.1
    have hRSneg : IsRSFactorization K (negSet L) h₂ h₁ := by
      rcases hRS with ⟨c₁, c₂, ε, hε, hfK, hfL⟩
      refine ⟨c₁, -c₂, ε, hε, by rw [hfK, mul_comm h₁ h₂], ?_⟩
      rw [genFun_negSet, hfL, refl_smul, refl_mul, refl_mul, refl_mono, refl_refl]
      congr 1; ring
    exact factor_width_ge_two hK hLneg hKLneg hnot_cor_neg hRSneg
  refine ⟨hfac, ?_, ?_⟩
  · -- `LatticeWidthGE K 4`: contrapositive of W1.2
    intro u hu
    by_contra hlt
    push Not at hlt
    have hw3 : LatticeWidthLE K 3 := ⟨u, hu, fun p hp q hq => by have := hlt p hp q hq; omega⟩
    exact hnot_cor (corollary_W1_2_proof K L hK hL hKL hw3)
  · -- `LatticeWidthGE L 4`: by `rs_factor` + `rows_split`
    intro u hu
    by_contra hlt
    push Not at hlt
    have hle3 : ∀ p ∈ L, ∀ q ∈ L, u.1 * (p.1 - q.1) + u.2 * (p.2 - q.2) ≤ 3 :=
      fun p hp q hq => by have := hlt p hp q hq; omega
    have hK0 : genFun K ≠ 0 := by
      intro h0
      have hemp := genFun_eq_zero h0
      obtain ⟨p, hp⟩ := inKZ2_nonempty hK
      rw [hemp] at hp; exact Finset.notMem_empty p hp
    obtain ⟨h₁, h₂, c, ε, hε, hfK, hfL⟩ :=
      rs_factor K L ((homometric_iff_poly K L).mp hKL.1) hK0
    have hRS : IsRSFactorization K L h₁ h₂ :=
      ⟨0, c, ε, hε, by rw [mono_zero, one_mul]; exact hfK, hfL⟩
    obtain ⟨hw1_ge, hw2_ge⟩ := hfac h₁ h₂ hRS
    obtain ⟨e, g, hg, he⟩ := exists_equiv_snd u (isPrimitive_ne_zero hu)
    have hL_row3 : ∀ p ∈ L.map e.toEquiv.toEmbedding, ∀ q ∈ L.map e.toEquiv.toEmbedding,
        p.2 - q.2 ≤ 3 := by
      intro p hp q hq
      have hp' : e.symm p ∈ L := Finset.mem_map_equiv.mp hp
      have hq' : e.symm q ∈ L := Finset.mem_map_equiv.mp hq
      have h1 := hle3 _ hp' _ hq'
      have h2 : u.1 * ((e.symm p).1 - (e.symm q).1) + u.2 * ((e.symm p).2 - (e.symm q).2) =
          g * (p.2 - q.2) := by
        have ha := he (e.symm p); have hb := he (e.symm q)
        simp only [lin, AddEquiv.apply_symm_apply] at ha hb
        linear_combination ha - hb
      rw [h2] at h1
      by_contra hcon
      have : 4 ≤ p.2 - q.2 := by omega
      nlinarith
    have hL_fac : genFun (L.map e.toEquiv.toEmbedding) =
        (ε • (mono (e c) * AddMonoidAlgebra.mapDomain (⇑e) h₁)) *
          refl (AddMonoidAlgebra.mapDomain (⇑e) h₂) := by
      rw [genFun_map, hfL, mapDomain_equiv_smul, mapDomain_equiv_mul, mapDomain_equiv_mul,
        mapDomain_equiv_mono, refl_mapDomain, smul_mul_assoc, mul_assoc]
    rcases rows_split hL_fac hL_row3 with h1r | h2r
    · obtain ⟨p, hp, q, hq, hpq⟩ := hw1_ge u hu
      have hp' : e p + e c ∈ (ε • (mono (e c) * AddMonoidAlgebra.mapDomain (⇑e) h₁)).coeff.support := by
        rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_smul_apply, coeff_mono_mul,
          add_sub_cancel_right, coeff_mapDomain_equiv, e.symm_apply_apply]
        have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
        exact smul_ne_zero hε0 (Finsupp.mem_support_iff.mp hp)
      have hq' : e q + e c ∈ (ε • (mono (e c) * AddMonoidAlgebra.mapDomain (⇑e) h₁)).coeff.support := by
        rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_smul_apply, coeff_mono_mul,
          add_sub_cancel_right, coeff_mapDomain_equiv, e.symm_apply_apply]
        have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
        exact smul_ne_zero hε0 (Finsupp.mem_support_iff.mp hq)
      have hr := h1r _ hp' _ hq'
      simp only [Prod.snd_add, add_sub_add_right_eq_sub] at hr
      -- Since `u` is primitive, `g = 1`!
      have hg1 : g = 1 := by
        have hg_dvd : g ∣ u.1 ∧ g ∣ u.2 := by
          constructor
          · have h1 := he (1, 0); simp only [lin, mul_one, mul_zero, add_zero] at h1
            exact ⟨(e (1, 0)).2, h1⟩
          · have h2 := he (0, 1); simp only [lin, mul_one, mul_zero, zero_add] at h2
            exact ⟨(e (0, 1)).2, h2⟩
        have hnat : g.natAbs ∣ Int.gcd u.1 u.2 :=
          Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hg_dvd.1) (Int.natAbs_dvd_natAbs.mpr hg_dvd.2)
        rw [hu] at hnat
        have := Nat.dvd_one.mp hnat
        omega
      have heq : u.1 * (p.1 - q.1) + u.2 * (p.2 - q.2) = (e p).2 - (e q).2 := by
        have ha := he p; have hb := he q; simp only [lin, hg1, one_mul] at ha hb
        linear_combination ha - hb
      omega
    · obtain ⟨p, hp, q, hq, hpq⟩ := hw2_ge u hu
      have hp' : -(e q) ∈ (refl (AddMonoidAlgebra.mapDomain (⇑e) h₂)).coeff.support := by
        rw [Finsupp.mem_support_iff, coeff_refl, neg_neg, coeff_mapDomain_equiv, e.symm_apply_apply]
        exact Finsupp.mem_support_iff.mp hq
      have hq' : -(e p) ∈ (refl (AddMonoidAlgebra.mapDomain (⇑e) h₂)).coeff.support := by
        rw [Finsupp.mem_support_iff, coeff_refl, neg_neg, coeff_mapDomain_equiv, e.symm_apply_apply]
        exact Finsupp.mem_support_iff.mp hp
      have hr := h2r _ hp' _ hq'
      simp only [Prod.snd_neg, neg_sub_neg] at hr
      have hg1 : g = 1 := by
        have hg_dvd : g ∣ u.1 ∧ g ∣ u.2 := by
          constructor
          · have h1 := he (1, 0); simp only [lin, mul_one, mul_zero, add_zero] at h1
            exact ⟨(e (1, 0)).2, h1⟩
          · have h2 := he (0, 1); simp only [lin, mul_one, mul_zero, zero_add] at h2
            exact ⟨(e (0, 1)).2, h2⟩
        have hnat : g.natAbs ∣ Int.gcd u.1 u.2 :=
          Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hg_dvd.1) (Int.natAbs_dvd_natAbs.mpr hg_dvd.2)
        rw [hu] at hnat
        have := Nat.dvd_one.mp hnat
        omega
      have heq : u.1 * (p.1 - q.1) + u.2 * (p.2 - q.2) = (e p).2 - (e q).2 := by
        have ha := he p; have hb := he q; simp only [lin, hg1, one_mul] at ha hb
        linear_combination ha - hb
      omega

end HomometricPlanarLatticeConvexSets
