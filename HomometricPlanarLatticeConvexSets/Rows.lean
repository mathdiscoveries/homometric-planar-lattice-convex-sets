/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HomometricPlanarLatticeConvexSets.Defs
public import HomometricPlanarLatticeConvexSets.RowPoly
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Finset.Max

set_option autoImplicit false

/-!
# Rows of two-variable Laurent polynomials

A two-variable Laurent polynomial `F ∈ ℤ[x^{±1}, y^{±1}]` is viewed in
`(ℤ[x^{±1}])[y^{±1}]` through the ring isomorphism `rowE`; the coefficient of
`y^j` is the row `row F j`. This file proves the row calculus (products with
monomials and with two-row polynomials, reflection), the coefficients of
generating functions, the reflection of a two-row set, and the augmentation
`F ↦ F(1, 1)`.
-/

@[expose] public noncomputable section

namespace HomometricPlanarLatticeConvexSets

open LaurentPolynomial

/-- `F` viewed in `(ℤ[x^{±1}])[y^{±1}]`: the coefficient of `y^j` is row `j`. -/
def rowE : LPoly ≃+* AddMonoidAlgebra XPoly ℤ :=
  (AddMonoidAlgebra.mapDomainRingEquiv ℤ (AddEquiv.prodComm : Pt ≃+ Pt)).trans
    AddMonoidAlgebra.curryRingEquiv

/-- Row `j` of `F`, a Laurent polynomial in `x`. -/
def row (F : LPoly) (j : ℤ) : XPoly := (rowE F).coeff j

/-- The two-variable polynomial with rows `R j` for `j ∈ S` and zero rows elsewhere. -/
def ofRows (R : ℤ → XPoly) (S : Finset ℤ) : LPoly :=
  rowE.symm (∑ j ∈ S, AddMonoidAlgebra.single j (R j))

lemma xcoeff_zero (i : ℤ) : (0 : XPoly).coeff i = 0 := by
  simp

lemma rowE_single (a b r : ℤ) :
    rowE (AddMonoidAlgebra.single (a, b) r) =
      AddMonoidAlgebra.single b (AddMonoidAlgebra.single a r) := by
  rw [rowE, RingEquiv.trans_apply, AddMonoidAlgebra.mapDomainRingEquiv_single]
  exact AddMonoidAlgebra.curryRingEquiv_single b a r

theorem row_add (F G : LPoly) (j : ℤ) : row (F + G) j = row F j + row G j := by
  simp only [row, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

theorem row_zero (j : ℤ) : row 0 j = 0 := by
  simp only [row, map_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

theorem coeff_row (F : LPoly) (i j : ℤ) : (row F j).coeff i = F.coeff (i, j) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => rw [row_zero, xcoeff_zero]; simp
  | add x y hx hy =>
    simp only [row_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy]
  | single m r =>
    obtain ⟨a, b⟩ := m
    rw [row, rowE_single]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Prod.mk.injEq]
    by_cases hb : b = j <;> by_cases ha : a = i <;>
      simp [ha, hb, -LaurentPolynomial.single_eq_C_mul_T]

theorem ext_row {F G : LPoly} (h : ∀ j, row F j = row G j) : F = G := by
  apply rowE.injective
  exact AddMonoidAlgebra.ext (Finsupp.ext fun j => h j)

theorem row_smul (ε : ℤ) (F : LPoly) (j : ℤ) : row (ε • F) j = ε • row F j := by
  ext i
  rw [coeff_row]
  simp only [AddMonoidAlgebra.coeff_smul_apply, coeff_row]

/-- Coefficients of a product with a monomial. -/
lemma coeff_mono_mul (v : Pt) (F : LPoly) (p : Pt) : (mono v * F).coeff p = F.coeff (p - v) := by
  rw [mono, AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_add_eq_sub]

/-- Coefficients of the reflection. -/
lemma coeff_refl (F : LPoly) (p : Pt) : (refl F).coeff p = F.coeff (-p) := by
  have h := Finsupp.mapDomain_apply_of_injective (f := fun q : Pt => -q) neg_injective F.coeff (-p)
  simp only [neg_neg] at h
  exact h

lemma refl_zero : refl 0 = 0 := AddMonoidAlgebra.mapDomain_zero _

lemma refl_add (F G : LPoly) : refl (F + G) = refl F + refl G :=
  AddMonoidAlgebra.mapDomain_add _ _ _

lemma refl_single (p : Pt) (r : ℤ) :
    refl (AddMonoidAlgebra.single p r) = AddMonoidAlgebra.single (-p) r :=
  AddMonoidAlgebra.mapDomain_single

theorem row_mono_mul (v : Pt) (F : LPoly) (j : ℤ) :
    row (mono v * F) j = T v.1 * row F (j - v.2) := by
  ext i
  rw [coeff_row, coeff_T_mul, coeff_row]
  exact coeff_mono_mul v F (i, j)

theorem row_refl (F : LPoly) (j : ℤ) : row (refl F) j = invert (row F (-j)) := by
  ext i
  simp only [coeff_row, coeff_refl, invert_apply, Prod.neg_mk]

/-- A polynomial with only two nonzero rows `a ≠ b`, in the row picture. -/
lemma rowE_eq_two (H : LPoly) (a b : ℤ) (hab : a ≠ b)
    (h : ∀ j, j ≠ a → j ≠ b → row H j = 0) :
    rowE H = AddMonoidAlgebra.single a (row H a) + AddMonoidAlgebra.single b (row H b) := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun j => ?_)
  change row H j = _
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_single a (row H a), AddMonoidAlgebra.coeff_single b (row H b),
    Finsupp.single_apply, Finsupp.single_apply]
  by_cases ha : a = j
  · subst ha
    rw [ite_eq_left rfl, ite_eq_right (Ne.symm hab), add_zero]
  · by_cases hb : b = j
    · subst hb
      rw [ite_eq_right ha, ite_eq_left rfl, zero_add]
    · rw [ite_eq_right ha, ite_eq_right hb, add_zero]
      exact h j (Ne.symm ha) (Ne.symm hb)

theorem row_mul_two (F G : LPoly) (hG : ∀ j, j ≠ 0 → j ≠ 1 → row G j = 0) (j : ℤ) :
    row (F * G) j = row F j * row G 0 + row F (j - 1) * row G 1 := by
  have hE := rowE_eq_two G 0 1 (by omega) hG
  show (rowE (F * G)).coeff j = _
  rw [map_mul, hE, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_mul_single_apply, AddMonoidAlgebra.coeff_mul_single_apply,
    neg_zero, add_zero, ← sub_eq_add_neg]
  rfl

theorem row_mul_refl_two (F G : LPoly) (hG : ∀ j, j ≠ 0 → j ≠ 1 → row G j = 0) (j : ℤ) :
    row (F * refl G) j = row F j * invert (row G 0) + row F (j + 1) * invert (row G 1) := by
  have hR : ∀ j, j ≠ 0 → j ≠ -1 → row (refl G) j = 0 := by
    intro j h0 h1
    rw [row_refl, hG (-j) (by omega) (by omega), map_zero]
  have hE := rowE_eq_two (refl G) 0 (-1) (by omega) hR
  rw [row_refl, row_refl, neg_zero, neg_neg] at hE
  show (rowE (F * refl G)).coeff j = _
  rw [map_mul, hE, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_mul_single_apply, AddMonoidAlgebra.coeff_mul_single_apply,
    neg_zero, add_zero, neg_neg]
  rfl

theorem row_ofRows (R : ℤ → XPoly) (S : Finset ℤ) (j : ℤ) :
    row (ofRows R S) j = if j ∈ S then R j else 0 := by
  rw [row, ofRows, RingEquiv.apply_symm_apply, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']

theorem coeff_genFun (S : Finset Pt) (p : Pt) :
    (genFun S).coeff p = if p ∈ S then 1 else 0 := by
  simp only [genFun, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']

theorem row_genFun_ivl (K : Finset Pt) (A B j : ℤ) (h : ∀ i, (i, j) ∈ K ↔ A ≤ i ∧ i < B) :
    row (genFun K) j = ivl A B := by
  ext i
  rw [coeff_row, coeff_genFun, coeff_ivl]
  by_cases hk : (i, j) ∈ K
  · rw [ite_eq_left hk, ite_eq_left ((h i).1 hk)]
  · rw [ite_eq_right hk, ite_eq_right (fun h' => hk ((h i).2 h'))]

theorem eq_genFun_of_coeff (F : LPoly) (h : ∀ p, F.coeff p = 0 ∨ F.coeff p = 1) :
    F = genFun F.coeff.support := by
  ext p
  rw [coeff_genFun]
  rcases h p with hp | hp
  · rw [ite_eq_right (fun hm => (Finsupp.mem_support_iff.1 hm) hp), hp]
  · rw [ite_eq_left (Finsupp.mem_support_iff.2 (by rw [hp]; exact one_ne_zero)), hp]

theorem genFun_eq_zero {S : Finset Pt} (h : genFun S = 0) : S = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun p hp => ?_
  have h1 := congrArg (fun F : LPoly => F.coeff p) h
  simp [coeff_genFun, hp] at h1

theorem mono_zero : mono 0 = 1 := rfl

theorem mono_add (v w : Pt) : mono (v + w) = mono v * mono w := by
  simp only [mono, AddMonoidAlgebra.single_mul_single, one_mul]

theorem refl_mul (F G : LPoly) : refl (F * G) = refl F * refl G :=
  AddMonoidAlgebra.mapDomain_mul (negAddMonoidHom : Pt →+ Pt) F G

theorem refl_refl (F : LPoly) : refl (refl F) = F := by
  ext p
  rw [coeff_refl, coeff_refl, neg_neg]

theorem refl_mono (v : Pt) : refl (mono v) = mono (-v) := refl_single v 1

theorem refl_smul (ε : ℤ) (F : LPoly) : refl (ε • F) = ε • refl F := by
  ext p
  simp only [coeff_refl, AddMonoidAlgebra.coeff_smul_apply]

theorem mono_mul_genFun (v : Pt) (S : Finset Pt) :
    mono v * genFun S = genFun (S.image (· + v)) := by
  ext p
  rw [coeff_mono_mul, coeff_genFun, coeff_genFun]
  by_cases h : p - v ∈ S
  · rw [ite_eq_left h, ite_eq_left (Finset.mem_image.2 ⟨p - v, h, sub_add_cancel p v⟩)]
  · rw [ite_eq_right h, ite_eq_right]
    intro hm
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hm
    exact h (by rwa [add_sub_cancel_right])

/-- The two-row set with `p` consecutive points starting at `(a, 0)` and `q`
consecutive points starting at `(b, 1)`. -/
def twoRow (a b : ℤ) (p q : ℕ) : Finset Pt :=
  (Finset.range p).image (fun i : ℕ => (a + (i : ℤ), (0 : ℤ))) ∪
    (Finset.range q).image (fun i : ℕ => (b + (i : ℤ), (1 : ℤ)))

theorem mem_twoRow (a b : ℤ) (p q : ℕ) (i j : ℤ) :
    (i, j) ∈ twoRow a b p q ↔ (j = 0 ∧ a ≤ i ∧ i < a + p) ∨ (j = 1 ∧ b ≤ i ∧ i < b + q) := by
  simp only [twoRow, Finset.mem_union, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · left; omega
    · right; omega
  · rintro (h | h)
    · left; exact ⟨(i - a).toNat, by omega⟩
    · right; exact ⟨(i - b).toNat, by omega⟩

theorem row_genFun_twoRow (a b : ℤ) (p q : ℕ) (j : ℤ) :
    row (genFun (twoRow a b p q)) j =
      if j = 0 then ivl a (a + p) else if j = 1 then ivl b (b + q) else 0 := by
  ext i
  rw [coeff_row, coeff_genFun]
  rcases eq_or_ne j 0 with rfl | h0
  · rw [ite_eq_left rfl, coeff_ivl]
    by_cases h : a ≤ i ∧ i < a + p
    · rw [ite_eq_left h, ite_eq_left ((mem_twoRow a b p q i 0).2 (Or.inl ⟨rfl, h⟩))]
    · rw [ite_eq_right h, ite_eq_right]
      rw [mem_twoRow]
      omega
  · rw [ite_eq_right h0]
    rcases eq_or_ne j 1 with rfl | h1
    · rw [ite_eq_left rfl, coeff_ivl]
      by_cases h : b ≤ i ∧ i < b + q
      · rw [ite_eq_left h, ite_eq_left ((mem_twoRow a b p q i 1).2 (Or.inr ⟨rfl, h⟩))]
      · rw [ite_eq_right h, ite_eq_right]
        rw [mem_twoRow]
        omega
    · have hm : (i, j) ∉ twoRow a b p q := by
        rw [mem_twoRow]
        omega
      rw [ite_eq_right h1, ite_eq_right hm, xcoeff_zero]

theorem refl_genFun_twoRow (a b : ℤ) (p q : ℕ) :
    refl (genFun (twoRow a b p q)) =
      mono (0, -1) * genFun (twoRow (1 - b - q) (1 - a - p) q p) := by
  ext ⟨i, j⟩
  rw [coeff_refl, coeff_mono_mul, coeff_genFun, coeff_genFun]
  have e1 : (-(i, j) : Pt) = (-i, -j) := rfl
  have e2 : ((i, j) - (0, -1) : Pt) = (i, j + 1) := Prod.ext (sub_zero i) (sub_neg_eq_add j 1)
  rw [e1, e2]
  by_cases h : (-i, -j) ∈ twoRow a b p q
  · rw [ite_eq_left h, ite_eq_left]
    rw [mem_twoRow] at h ⊢
    omega
  · rw [ite_eq_right h, ite_eq_right]
    rw [mem_twoRow] at h ⊢
    omega

theorem row_ne_zero_of_mem (G : LPoly) (p : Pt) (hp : p ∈ G.coeff.support) : row G p.2 ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : XPoly => f.coeff p.1) h
  simp only [coeff_row, xcoeff_zero] at h1
  exact (Finsupp.mem_support_iff.1 hp) h1

theorem row_eq_zero_of_rows (G : LPoly) (hrow : ∀ p ∈ G.coeff.support, p.2 = 0 ∨ p.2 = 1)
    (j : ℤ) (hj0 : j ≠ 0) (hj1 : j ≠ 1) : row G j = 0 := by
  ext i
  rw [coeff_row, xcoeff_zero]
  by_contra h
  rcases hrow (i, j) (Finsupp.mem_support_iff.2 h) with h' | h'
  · exact hj0 h'
  · exact hj1 h'

theorem exists_row_bounds (F : LPoly) (hF : F ≠ 0) : ∃ lo hi : ℤ, lo ≤ hi ∧ row F lo ≠ 0 ∧
    row F hi ≠ 0 ∧ ∀ j, (j < lo ∨ hi < j) → row F j = 0 := by
  have hne : (F.coeff.support.image Prod.snd).Nonempty := by
    rw [Finset.image_nonempty, Finsupp.support_nonempty_iff]
    exact fun h => hF (AddMonoidAlgebra.coeff_eq_zero.1 h)
  refine ⟨(F.coeff.support.image Prod.snd).min' hne, (F.coeff.support.image Prod.snd).max' hne,
    Finset.min'_le _ _ (Finset.max'_mem _ hne), ?_, ?_, ?_⟩
  · obtain ⟨p, hp, hp2⟩ := Finset.mem_image.1 (Finset.min'_mem _ hne)
    rw [← hp2]
    exact row_ne_zero_of_mem F p hp
  · obtain ⟨p, hp, hp2⟩ := Finset.mem_image.1 (Finset.max'_mem _ hne)
    rw [← hp2]
    exact row_ne_zero_of_mem F p hp
  · intro j hj
    ext i
    rw [coeff_row, xcoeff_zero]
    by_contra h
    have hm : j ∈ F.coeff.support.image Prod.snd :=
      Finset.mem_image.2 ⟨(i, j), Finsupp.mem_support_iff.2 h, rfl⟩
    have h1 : (F.coeff.support.image Prod.snd).min' hne ≤ j := Finset.min'_le _ j hm
    have h2 : j ≤ (F.coeff.support.image Prod.snd).max' hne := Finset.le_max' _ j hm
    omega

/-- The augmentation `F ↦ F(1, 1)`. -/
def aug : LPoly →+* ℤ := (eval₂ ev1 1).comp (rowE : LPoly →+* AddMonoidAlgebra XPoly ℤ)

theorem aug_single (p : Pt) (r : ℤ) : aug (AddMonoidAlgebra.single p r) = r := by
  obtain ⟨a, b⟩ := p
  show eval₂ ev1 1 (rowE (AddMonoidAlgebra.single (a, b) r)) = r
  rw [rowE_single, single_eq_C_mul_T (AddMonoidAlgebra.single a r) b, eval₂_C_mul_T, ev1_single,
    one_zpow, Units.val_one, mul_one]

theorem aug_genFun (S : Finset Pt) : aug (genFun S) = S.card := by
  simp [genFun, map_sum, aug_single]

theorem aug_mono (v : Pt) : aug (mono v) = 1 := aug_single v 1

theorem aug_refl (F : LPoly) : aug (refl F) = aug F := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => rw [refl_zero]
  | add x y hx hy => rw [refl_add, map_add, map_add, hx, hy]
  | single p r => rw [refl_single, aug_single, aug_single]

end HomometricPlanarLatticeConvexSets
