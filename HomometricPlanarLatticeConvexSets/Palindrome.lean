/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

/-!
# Divisors of `X ^ N - 1` are palindromic up to sign

A divisor `p` of `X ^ N - 1` in `ℤ[X]` satisfies `p.reverse = ± p`: over `ℂ` its roots are
distinct roots of unity, closed under `z ↦ z⁻¹ = conj z`, and its leading and constant
coefficients are units. The Laurent form: a divisor `P` of `T N - 1` in `ℤ[T, T⁻¹]` satisfies
`invert P = ± T r * P` for some `r : ℤ`.
-/

@[expose] public noncomputable section

namespace HomometricPlanarLatticeConvexSets

open Polynomial

/-- A divisor of `X ^ N - 1` in `ℤ[X]` is self-reciprocal up to sign. -/
theorem reverse_eq_of_dvd_X_pow_sub_one {p : Polynomial ℤ} {N : ℕ} (hN : 0 < N)
    (hp : p ∣ Polynomial.X ^ N - 1) :
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ p.reverse = Polynomial.C e * p := by
  obtain ⟨q, hq⟩ := hp
  have hp0 : p ≠ 0 := by
    rintro rfl
    have h := congrArg Polynomial.leadingCoeff hq
    rw [zero_mul, leadingCoeff_X_pow_sub_one hN, leadingCoeff_zero] at h
    exact one_ne_zero h
  have hlc : p.leadingCoeff * q.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul, ← hq, leadingCoeff_X_pow_sub_one hN]
  have hc0 : p.coeff 0 * q.coeff 0 = -1 := by
    rw [← mul_coeff_zero, ← hq, coeff_sub, coeff_X_pow, ite_eq_right hN.ne, coeff_one_zero,
      zero_sub]
  have hu : p.leadingCoeff = 1 ∨ p.leadingCoeff = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hlc
  have hv : p.coeff 0 = 1 ∨ p.coeff 0 = -1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one' hc0 with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hc0ne : p.coeff 0 ≠ 0 := by
    rcases hv with h | h <;> rw [h] <;> norm_num
  have htd : p.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (Or.inr hc0ne)
  have hrdeg : p.reverse.natDegree = p.natDegree := by
    rw [reverse_natDegree, htd, Nat.sub_zero]
  have hrlc : p.reverse.leadingCoeff = p.coeff 0 := by
    rw [reverse_leadingCoeff, trailingCoeff_eq_coeff_zero hc0ne]
  -- Pass to `ℂ`.
  have hinj : Function.Injective (Int.castRingHom ℂ) := (Int.castRingHom ℂ).injective_int
  have hP0 : p.map (Int.castRingHom ℂ) ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hp0
  have hR0 : p.reverse.map (Int.castRingHom ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff hinj).mpr (reverse_eq_zero.not.mpr hp0)
  have hPdvd : p.map (Int.castRingHom ℂ) ∣ (X ^ N - 1 : ℂ[X]) := by
    have h := Polynomial.map_dvd (Int.castRingHom ℂ) (Dvd.intro q hq.symm)
    simpa using h
  have hsep : (p.map (Int.castRingHom ℂ)).Separable := by
    refine Polynomial.Separable.of_dvd ?_ hPdvd
    simpa using separable_X_pow_sub_C (1 : ℂ) (Nat.cast_ne_zero.mpr hN.ne') one_ne_zero
  have hroots :
      (p.map (Int.castRingHom ℂ)).roots ≤ (p.reverse.map (Int.castRingHom ℂ)).roots := by
    refine (Multiset.le_iff_subset (nodup_roots hsep)).mpr ?_
    intro z hz
    rw [mem_roots hP0, IsRoot.def, eval_map] at hz
    rw [mem_roots hR0, IsRoot.def, eval_map]
    have hzN : z ^ N = 1 := by
      obtain ⟨g, hg⟩ := hPdvd
      have h := congrArg (eval z) hg
      rw [eval_mul, eval_map, hz, zero_mul, eval_sub, eval_pow, eval_X, eval_one,
        sub_eq_zero] at h
      exact h
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow hN.ne'] at hzN
      exact zero_ne_one hzN
    have hzinv : z⁻¹ = (starRingEnd ℂ) z :=
      Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hzN hN.ne')
    have hconj : eval₂ (Int.castRingHom ℂ) z⁻¹ p = 0 := by
      have h := hom_eval₂ p (Int.castRingHom ℂ) (starRingEnd ℂ) z
      rw [hz, map_zero,
        RingHom.ext_int ((starRingEnd ℂ).comp (Int.castRingHom ℂ)) (Int.castRingHom ℂ),
        ← hzinv] at h
      exact h.symm
    have : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz0)
    have h := (eval₂_reverse_eq_zero_iff (Int.castRingHom ℂ) z⁻¹ p).mpr hconj
    rwa [invOf_eq_inv, inv_inv] at h
  obtain ⟨g, hg⟩ := (IsAlgClosed.dvd_iff_roots_le_roots hP0 hR0).mpr hroots
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hg
    exact hR0 hg
  have hgdeg : g.natDegree = 0 := by
    have h := congrArg natDegree hg
    rw [natDegree_mul hP0 hg0, natDegree_map_eq_of_injective hinj,
      natDegree_map_eq_of_injective hinj, hrdeg] at h
    omega
  rw [eq_C_of_natDegree_eq_zero hgdeg] at hg
  have hlead := congrArg leadingCoeff hg
  rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_map_of_injective hinj,
    leadingCoeff_map_of_injective hinj, hrlc] at hlead
  have hv2 : Int.castRingHom ℂ p.leadingCoeff * Int.castRingHom ℂ p.leadingCoeff = 1 := by
    rw [← map_mul]
    rcases hu with h | h <;> rw [h] <;> simp
  have hc : g.coeff 0 = Int.castRingHom ℂ (p.coeff 0 * p.leadingCoeff) := by
    rw [map_mul, hlead]
    linear_combination (-(g.coeff 0)) * hv2
  refine ⟨p.coeff 0 * p.leadingCoeff, ?_, ?_⟩
  · rcases hu with h | h <;> rcases hv with h' | h' <;> rw [h, h'] <;> norm_num
  · apply Polynomial.map_injective (Int.castRingHom ℂ) hinj
    rw [hg, hc, Polynomial.map_mul, Polynomial.map_C, mul_comm]

/-- The reverse of `X ^ N - 1` is `1 - X ^ N`. -/
theorem reverse_X_pow_sub_one (N : ℕ) :
    (X ^ N - 1 : Polynomial ℤ).reverse = 1 - X ^ N := by
  have hdeg : (X ^ N - 1 : Polynomial ℤ).natDegree = N := by
    simpa using (natDegree_X_pow_sub_C (n := N) (r := (1 : ℤ)))
  rw [Polynomial.reverse, hdeg, reflect_sub, reflect_monomial, reflect_one, revAt_le le_rfl,
    Nat.sub_self, pow_zero]

/-- A Laurent polynomial dividing `T N - 1` is palindromic up to a sign and a monomial. -/
theorem invert_eq_of_dvd_T_sub_one {P : LaurentPolynomial ℤ} {N : ℕ} (hN : 0 < N)
    (hP : P ∣ (LaurentPolynomial.T (N : ℤ) : LaurentPolynomial ℤ) - 1) :
    ∃ e r : ℤ, (e = 1 ∨ e = -1) ∧
      LaurentPolynomial.invert P = LaurentPolynomial.C e * LaurentPolynomial.T r * P := by
  obtain ⟨Q, hQ⟩ := hP
  obtain ⟨k, p, hp⟩ := LaurentPolynomial.exists_T_pow P
  obtain ⟨m, q, hq⟩ := LaurentPolynomial.exists_T_pow Q
  have hpq : p * q = (X ^ N - 1) * X ^ (k + m) := by
    apply Polynomial.toLaurent_injective
    simp only [map_mul, map_sub, map_one, Polynomial.toLaurent_X_pow, hp, hq, Nat.cast_add,
      LaurentPolynomial.T_add]
    rw [hQ]
    ring
  have hrev : p.reverse * (-q.reverse) = X ^ N - 1 := by
    have h := congrArg Polynomial.reverse hpq
    rw [reverse_mul_X_pow, reverse_mul_of_domain, reverse_X_pow_sub_one] at h
    rw [mul_neg, h]
    ring
  obtain ⟨e, he, hre⟩ := reverse_eq_of_dvd_X_pow_sub_one hN (Dvd.intro _ hrev)
  have h1 := LaurentPolynomial.toLaurent_reverse p
  have h2 := LaurentPolynomial.toLaurent_reverse p.reverse
  rw [hre, map_mul, Polynomial.toLaurent_C, h1, hp] at h2
  simp only [map_mul, LaurentPolynomial.invert_T, LaurentPolynomial.involutive_invert P,
    neg_neg] at h2
  refine ⟨e,
    (k : ℤ) + k + -(p.natDegree : ℤ) + -(p.natDegree : ℤ) + (p.reverse.natDegree : ℤ),
    he, ?_⟩
  have hee : LaurentPolynomial.C e * LaurentPolynomial.C e = (1 : LaurentPolynomial ℤ) := by
    rw [← map_mul]
    rcases he with rfl | rfl <;> simp
  have hk :
      (LaurentPolynomial.T (-(k : ℤ)) : LaurentPolynomial ℤ) * LaurentPolynomial.T k = 1 := by
    rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
  have hd : (LaurentPolynomial.T (p.natDegree : ℤ) : LaurentPolynomial ℤ) *
      LaurentPolynomial.T (-(p.natDegree : ℤ)) = 1 := by
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  simp only [LaurentPolynomial.T_add]
  linear_combination
    (LaurentPolynomial.C e * LaurentPolynomial.T (k : ℤ) *
      LaurentPolynomial.T (-(p.natDegree : ℤ))) * h2 -
    (LaurentPolynomial.invert P * LaurentPolynomial.T (-(k : ℤ)) * LaurentPolynomial.T (k : ℤ) *
      LaurentPolynomial.T (p.natDegree : ℤ) * LaurentPolynomial.T (-(p.natDegree : ℤ))) * hee -
    (LaurentPolynomial.invert P * LaurentPolynomial.T (p.natDegree : ℤ) *
      LaurentPolynomial.T (-(p.natDegree : ℤ))) * hk -
    LaurentPolynomial.invert P * hd

end HomometricPlanarLatticeConvexSets
