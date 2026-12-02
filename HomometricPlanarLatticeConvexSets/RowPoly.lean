/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Data.Int.Interval

set_option autoImplicit false

/-!
# One-variable Laurent polynomials for the width-one factor theorem

Interval polynomials `ivl A B = x^A + ⋯ + x^(B-1)`, geometric sums
`geo g m = 1 + x^g + ⋯ + x^(g(m-1))`, evaluation at `x = 1`, and their basic
identities in `ℤ[x, x⁻¹]` (`LaurentPolynomial ℤ`).
-/

@[expose] public noncomputable section

namespace HomometricPlanarLatticeConvexSets

open LaurentPolynomial

/-- One-variable Laurent polynomials `ℤ[x, x⁻¹]`. -/
abbrev XPoly := LaurentPolynomial ℤ

/-- The interval polynomial `∑_{A ≤ i < B} x^i`. -/
def ivl (A B : ℤ) : XPoly := ∑ i ∈ Finset.Ico A B, T i

/-- The geometric sum `∑_{i < m} x^(g i)`. -/
def geo (g : ℤ) (m : ℕ) : XPoly := ∑ i ∈ Finset.range m, T (g * i)

/-- Evaluation at `x = 1`. -/
def ev1 : XPoly →+* ℤ := eval₂ (RingHom.id ℤ) 1

lemma coeff_T (n k : ℤ) : (T n : XPoly).coeff k = if n = k then 1 else 0 := by
  simp only [T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

lemma coeff_ivl (A B k : ℤ) : (ivl A B).coeff k = if A ≤ k ∧ k < B then 1 else 0 := by
  classical
  simp only [ivl, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, coeff_T]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_Ico]

lemma coeff_T_mul (n k : ℤ) (f : XPoly) : (T n * f).coeff k = f.coeff (k - n) := by
  rw [show (T n : XPoly) = AddMonoidAlgebra.single n 1 from rfl,
    AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_add_eq_sub]

lemma coeff_mul_T (n k : ℤ) (f : XPoly) : (f * T n).coeff k = f.coeff (k - n) := by
  rw [mul_comm, coeff_T_mul]

lemma T_one_sub_one_mul_ivl (A B : ℤ) (h : A ≤ B) : (T 1 - 1) * ivl A B = T B - T A := by
  ext k
  rw [sub_mul, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    Finsupp.sub_apply, coeff_T_mul, one_mul, coeff_ivl, coeff_ivl, coeff_T, coeff_T]
  split_ifs <;> omega

lemma T_mul_ivl (n A B : ℤ) : T n * ivl A B = ivl (A + n) (B + n) := by
  ext k
  rw [coeff_T_mul, coeff_ivl, coeff_ivl]
  split_ifs <;> omega

lemma ivl_self (A : ℤ) : ivl A A = 0 := by simp [ivl]

lemma geo_succ (g : ℤ) (m : ℕ) : geo g (m + 1) = geo g m + T (g * m) := by
  simp [geo, Finset.sum_range_succ]

lemma T_sub_one_mul_geo (g : ℤ) (m : ℕ) : (T g - 1) * geo g m = T (g * m) - 1 := by
  induction m with
  | zero => simp [geo, T_zero]
  | succ m ih =>
    rw [geo_succ, mul_add, ih, sub_mul, ← T_add, one_mul]
    push_cast
    rw [show g + g * (m : ℤ) = g * (m + 1) by ring]
    abel

lemma invert_geo (g : ℤ) (m : ℕ) : invert (geo g m) = T (-(g * (m - 1))) * geo g m := by
  simp only [geo, map_sum, invert_T, Finset.mul_sum, ← T_add]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  congr 1
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  ring

lemma ev1_T (n : ℤ) : ev1 (T n) = 1 := by simp [ev1]

lemma ev1_C (r : ℤ) : ev1 (C r) = r := by simp [ev1]

lemma ev1_single (n r : ℤ) : ev1 (AddMonoidAlgebra.single n r) = r := by
  rw [single_eq_C_mul_T, map_mul, ev1_C, ev1_T, mul_one]

lemma invert_single (n r : ℤ) :
    invert (AddMonoidAlgebra.single n r : XPoly) = AddMonoidAlgebra.single (-n) r := by
  rw [single_eq_C_mul_T, single_eq_C_mul_T, map_mul, invert_C, invert_T]

lemma ev1_invert (f : XPoly) : ev1 (invert f) = ev1 f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single m r => rw [invert_single, ev1_single, ev1_single]

lemma ev1_ivl (A B : ℤ) (h : A ≤ B) : ev1 (ivl A B) = B - A := by
  simp only [ivl, map_sum, ev1_T, Finset.sum_const, Int.card_Ico, nsmul_eq_mul, mul_one]
  omega

lemma ev1_geo (g : ℤ) (m : ℕ) : ev1 (geo g m) = m := by
  simp [geo, map_sum, ev1_T]

lemma T_sub_one_ne_zero {n : ℤ} (hn : n ≠ 0) : (T n : XPoly) - 1 ≠ 0 := by
  intro h
  have := congrArg (fun f : XPoly => f.coeff 0) h
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_T] at this
  rw [← T_zero, coeff_T] at this
  simp [hn] at this

lemma T_ne_zero (n : ℤ) : (T n : XPoly) ≠ 0 := by
  intro h
  have := congrArg (fun f : XPoly => f.coeff n) h
  simp at this

lemma ivl_ne_zero {A B : ℤ} (h : A < B) : ivl A B ≠ 0 := by
  intro h0
  have := congrArg ev1 h0
  rw [ev1_ivl A B h.le, map_zero] at this
  omega

lemma geo_ne_zero (g : ℤ) {m : ℕ} (hm : m ≠ 0) : geo g m ≠ 0 := by
  intro h0
  have := congrArg ev1 h0
  rw [ev1_geo, map_zero] at this
  omega

/-- Two equal sums of two monomials have the same exponents. -/
lemma T_add_T_eq {a b c d : ℤ} (h : (T a : XPoly) + T b = T c + T d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have h1 := congrArg (fun f : XPoly => f.coeff a) h
  have h2 := congrArg (fun f : XPoly => f.coeff b) h
  have h3 := congrArg (fun f : XPoly => f.coeff c) h
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_T] at h1 h2 h3
  split_ifs at h1 h2 h3 <;> omega

end HomometricPlanarLatticeConvexSets
