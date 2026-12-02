/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

/-!
# The row-pair lemma (Lemma 3 of W1)

`rowPair` classifies the integers `A ≤ B`, `C ≤ D` with
`(T^N - 1)(T^D - T^C) - T^δ (T^n - 1)(T^B - T^A) = T^s (T^W - 1)(T^δ - 1)` in `ℤ[T, T⁻¹]`,
where `δ = N - n ≥ 1`, `n ≥ 1`, `M = N + n` and `W = 0` or `W ≥ M`: both sides expand to an
identity between two sums of six monomials, so the exponent multisets agree (`eq_of_sum_map_T`),
and an exhaustive matching search pruned by `omega` (`combi`) leaves the six listed cases.
-/

@[expose] public noncomputable section

namespace HomometricPlanarLatticeConvexSets

open LaurentPolynomial

namespace RowPair

theorem coeff_sum_map_T (m : Multiset ℤ) (k : ℤ) :
    ((m.map T).sum : LaurentPolynomial ℤ).coeff k = (m.count k : ℤ) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih,
      T_apply, Multiset.count_cons]
    by_cases hk : k = a
    · subst hk; simp; ring
    · simp [hk, Ne.symm hk]

theorem eq_of_sum_map_T {m₁ m₂ : Multiset ℤ}
    (h : ((m₁.map T).sum : LaurentPolynomial ℤ) = (m₂.map T).sum) : m₁ = m₂ := by
  refine Multiset.ext.2 fun k => ?_
  have := congrArg (fun p : LaurentPolynomial ℤ => p.coeff k) h
  simp only [coeff_sum_map_T] at this
  exact_mod_cast this

theorem split {a b : ℤ} {s t : Multiset ℤ} (h : a ::ₘ s = b ::ₘ t) :
    (a = b ∧ s = t) ∨ ∃ u, s = b ::ₘ u ∧ a ::ₘ u = t := by
  rcases Multiset.cons_eq_cons.1 h with ⟨h1, h2⟩ | ⟨-, u, h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨u, h1, h2.symm⟩

theorem mem1 {a q₁ : ℤ} {s : Multiset ℤ} (h : a ::ₘ s = q₁ ::ₘ 0) : a = q₁ ∧ s = 0 := by
  rcases split h with h | ⟨u, -, h⟩
  · exact h
  · exact absurd h Multiset.cons_ne_zero

theorem mem2 {a q₁ q₂ : ℤ} {s : Multiset ℤ} (h : a ::ₘ s = q₁ ::ₘ q₂ ::ₘ 0) :
    (a = q₁ ∧ s = q₂ ::ₘ 0) ∨ (a = q₂ ∧ s = q₁ ::ₘ 0) := by
  rcases split h with h | ⟨u, hs, h⟩
  · exact Or.inl h
  · obtain ⟨e, rfl⟩ := mem1 h
    exact Or.inr ⟨e, hs⟩

theorem mem3 {a q₁ q₂ q₃ : ℤ} {s : Multiset ℤ} (h : a ::ₘ s = q₁ ::ₘ q₂ ::ₘ q₃ ::ₘ 0) :
    (a = q₁ ∧ s = q₂ ::ₘ q₃ ::ₘ 0) ∨ (a = q₂ ∧ s = q₁ ::ₘ q₃ ::ₘ 0) ∨
      (a = q₃ ∧ s = q₁ ::ₘ q₂ ::ₘ 0) := by
  rcases split h with h | ⟨u, hs, h⟩
  · exact Or.inl h
  · rcases mem2 h with ⟨e, rfl⟩ | ⟨e, rfl⟩
    · exact Or.inr (Or.inl ⟨e, hs⟩)
    · exact Or.inr (Or.inr ⟨e, hs⟩)

theorem mem4 {a q₁ q₂ q₃ q₄ : ℤ} {s : Multiset ℤ}
    (h : a ::ₘ s = q₁ ::ₘ q₂ ::ₘ q₃ ::ₘ q₄ ::ₘ 0) :
    (a = q₁ ∧ s = q₂ ::ₘ q₃ ::ₘ q₄ ::ₘ 0) ∨ (a = q₂ ∧ s = q₁ ::ₘ q₃ ::ₘ q₄ ::ₘ 0) ∨
      (a = q₃ ∧ s = q₁ ::ₘ q₂ ::ₘ q₄ ::ₘ 0) ∨ (a = q₄ ∧ s = q₁ ::ₘ q₂ ::ₘ q₃ ::ₘ 0) := by
  rcases split h with h | ⟨u, hs, h⟩
  · exact Or.inl h
  · rcases mem3 h with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩
    · exact Or.inr (Or.inl ⟨e, hs⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨e, hs⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨e, hs⟩))

theorem mem5 {a q₁ q₂ q₃ q₄ q₅ : ℤ} {s : Multiset ℤ}
    (h : a ::ₘ s = q₁ ::ₘ q₂ ::ₘ q₃ ::ₘ q₄ ::ₘ q₅ ::ₘ 0) :
    (a = q₁ ∧ s = q₂ ::ₘ q₃ ::ₘ q₄ ::ₘ q₅ ::ₘ 0) ∨
      (a = q₂ ∧ s = q₁ ::ₘ q₃ ::ₘ q₄ ::ₘ q₅ ::ₘ 0) ∨
      (a = q₃ ∧ s = q₁ ::ₘ q₂ ::ₘ q₄ ::ₘ q₅ ::ₘ 0) ∨
      (a = q₄ ∧ s = q₁ ::ₘ q₂ ::ₘ q₃ ::ₘ q₅ ::ₘ 0) ∨
      (a = q₅ ∧ s = q₁ ::ₘ q₂ ::ₘ q₃ ::ₘ q₄ ::ₘ 0) := by
  rcases split h with h | ⟨u, hs, h⟩
  · exact Or.inl h
  · rcases mem4 h with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩
    · exact Or.inr (Or.inl ⟨e, hs⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨e, hs⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e, hs⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e, hs⟩)))

theorem mem6 {a q₁ q₂ q₃ q₄ q₅ q₆ : ℤ} {s : Multiset ℤ}
    (h : a ::ₘ s = q₁ ::ₘ q₂ ::ₘ q₃ ::ₘ q₄ ::ₘ q₅ ::ₘ q₆ ::ₘ 0) :
    (a = q₁ ∧ s = q₂ ::ₘ q₃ ::ₘ q₄ ::ₘ q₅ ::ₘ q₆ ::ₘ 0) ∨
      (a = q₂ ∧ s = q₁ ::ₘ q₃ ::ₘ q₄ ::ₘ q₅ ::ₘ q₆ ::ₘ 0) ∨
      (a = q₃ ∧ s = q₁ ::ₘ q₂ ::ₘ q₄ ::ₘ q₅ ::ₘ q₆ ::ₘ 0) ∨
      (a = q₄ ∧ s = q₁ ::ₘ q₂ ::ₘ q₃ ::ₘ q₅ ::ₘ q₆ ::ₘ 0) ∨
      (a = q₅ ∧ s = q₁ ::ₘ q₂ ::ₘ q₃ ::ₘ q₄ ::ₘ q₆ ::ₘ 0) ∨
      (a = q₆ ∧ s = q₁ ::ₘ q₂ ::ₘ q₃ ::ₘ q₄ ::ₘ q₅ ::ₘ 0) := by
  rcases split h with h | ⟨u, hs, h⟩
  · exact Or.inl h
  · rcases mem5 h with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩
    · exact Or.inr (Or.inl ⟨e, hs⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨e, hs⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e, hs⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, hs⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, hs⟩))))

/-- The six-vs-six exponent identity of Lemma 3 and its case analysis. -/
theorem combi {N n δ M s W A B C D : ℤ} (hn : 1 ≤ n) (hδ : δ = N - n) (hδpos : 1 ≤ δ)
    (hM : M = N + n) (hW : W = 0 ∨ M ≤ W) (hAB : A ≤ B) (hCD : C ≤ D)
    (h : (N + D) ::ₘ C ::ₘ (N + A) ::ₘ (δ + B) ::ₘ (s + W) ::ₘ (s + δ) ::ₘ 0 =
      (N + C) ::ₘ D ::ₘ (N + B) ::ₘ (δ + A) ::ₘ (s + W + δ) ::ₘ s ::ₘ 0) :
    (W = 0 ∧ A = B ∧ C = D) ∨
    (W = 0 ∧ B = A + N ∧ C = A + δ ∧ D = A + N) ∨
    (M ≤ W ∧ A = s - N ∧ B = s + W ∧ C = s - n ∧ D = s + W) ∨
    (M ≤ W ∧ A = s ∧ B = s + W ∧ C = s ∧ D = s + W) ∨
    (M ≤ W ∧ A = s - N ∧ B = s + W - N ∧ C = s - n ∧ D = s + W - n) ∨
    (M ≤ W ∧ A = s ∧ B = s + W - N ∧ C = s ∧ D = s + W - n) := by
  subst hM
  rcases hW with rfl | hW
  all_goals
    rcases mem6 h with ⟨e1, h⟩ | ⟨e1, h⟩ | ⟨e1, h⟩ | ⟨e1, h⟩ | ⟨e1, h⟩ | ⟨e1, h⟩
  all_goals try (exfalso; omega)
  all_goals rcases mem5 h with ⟨e2, h⟩ | ⟨e2, h⟩ | ⟨e2, h⟩ | ⟨e2, h⟩ | ⟨e2, h⟩
  all_goals try (exfalso; omega)
  all_goals rcases mem4 h with ⟨e3, h⟩ | ⟨e3, h⟩ | ⟨e3, h⟩ | ⟨e3, h⟩
  all_goals try (exfalso; omega)
  all_goals rcases mem3 h with ⟨e4, h⟩ | ⟨e4, h⟩ | ⟨e4, h⟩
  all_goals try (exfalso; omega)
  all_goals rcases mem2 h with ⟨e5, h⟩ | ⟨e5, h⟩
  all_goals try (exfalso; omega)
  all_goals obtain ⟨e6, -⟩ := mem1 h
  all_goals first
    | (left; omega)
    | (right; left; omega)
    | (right; right; left; omega)
    | (right; right; right; left; omega)
    | (right; right; right; right; left; omega)
    | (right; right; right; right; right; omega)

end RowPair

open LaurentPolynomial in
/-- Lemma 3 (row pair). -/
theorem rowPair {N n δ M s W A B C D : ℤ} (hn : 1 ≤ n) (hδ : δ = N - n) (hδpos : 1 ≤ δ)
    (hM : M = N + n) (hW : W = 0 ∨ M ≤ W) (hAB : A ≤ B) (hCD : C ≤ D)
    (h : ((T N : LaurentPolynomial ℤ) - 1) * (T D - T C) - T δ * (T n - 1) * (T B - T A) =
      T s * (T W - 1) * (T δ - 1)) :
    (W = 0 ∧ A = B ∧ C = D) ∨
    (W = 0 ∧ B = A + N ∧ C = A + δ ∧ D = A + N) ∨
    (M ≤ W ∧ A = s - N ∧ B = s + W ∧ C = s - n ∧ D = s + W) ∨
    (M ≤ W ∧ A = s ∧ B = s + W ∧ C = s ∧ D = s + W) ∨
    (M ≤ W ∧ A = s - N ∧ B = s + W - N ∧ C = s - n ∧ D = s + W - n) ∨
    (M ≤ W ∧ A = s ∧ B = s + W - N ∧ C = s ∧ D = s + W - n) := by
  refine RowPair.combi hn hδ hδpos hM hW hAB hCD (RowPair.eq_of_sum_map_T ?_)
  obtain rfl : N = δ + n := by omega
  simp only [Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons, Multiset.sum_zero, T_add]
    at h ⊢
  linear_combination h

end HomometricPlanarLatticeConvexSets
