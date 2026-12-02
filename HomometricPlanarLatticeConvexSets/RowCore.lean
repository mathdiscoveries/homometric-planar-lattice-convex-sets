/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HomometricPlanarLatticeConvexSets.RowStep
public import HomometricPlanarLatticeConvexSets.Palindrome
public import HomometricPlanarLatticeConvexSets.W15Core
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Int.LeastGreatest

set_option autoImplicit false

/-!
# The one-variable core of the width-one factor theorem

The rows of `h₁` are `H j`, the two rows of `h₂` are `P` and `Q`, the rows of `K` are the
interval polynomials `H j P + H (j-1) Q` and the rows of `L` are
`x^c₁ (H (j - c₂) P* + H (j - c₂ + 1) Q*)` (paper W1, sections 1-4). `core_rows_eq` is the case
of equal bottom lengths (`L` is a translate of `K`); `core_rows` is the case `n < N`: the pair
factors again with a cofactor `R` and the two-row factor `(a, x^t₀ b)`, and either
`N = n + 1` with `0/1` cofactor rows, or the cofactor is centrally symmetric
(Proposition W1.5).
-/

@[expose] public noncomputable section

namespace HomometricPlanarLatticeConvexSets

open LaurentPolynomial

lemma T_sub_T (A B : ℤ) : (T B - T A : XPoly) = T A * (T (B - A) - 1) := by
  rw [mul_sub, ← T_add, mul_one, show A + (B - A) = B by ring]

lemma lt_of_ivl_ne_zero {A B : ℤ} (hAB : A ≤ B) (h : ivl A B ≠ 0) : A < B := by
  rcases eq_or_lt_of_le hAB with rfl | h'
  · exact absurd (ivl_self A) h
  · exact h'

lemma invert_invert (f : XPoly) : invert (invert f) = f := involutive_invert f

lemma invert_ne_zero {f : XPoly} (hf : f ≠ 0) : invert f ≠ 0 := by
  intro h
  apply hf
  rw [← invert_invert f, h, map_zero]

lemma geo_one_right (g : ℤ) : geo g 1 = 1 := by simp [geo]

lemma coeff_geo_01 {M : ℤ} (hM : 1 ≤ M) (m : ℕ) (k : ℤ) :
    (geo M m).coeff k = 0 ∨ (geo M m).coeff k = 1 := by
  classical
  have hc : ((Finset.range m).filter (fun i : ℕ => M * (i : ℤ) = k)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    rw [Finset.mem_filter] at hx hy
    have h1 : M * (x : ℤ) = M * y := hx.2.trans hy.2.symm
    exact_mod_cast mul_left_cancel₀ (by omega : M ≠ 0) h1
  have h : (geo M m).coeff k =
      ((Finset.range m).filter (fun i : ℕ => M * (i : ℤ) = k)).card := by
    simp only [geo, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, coeff_T]
    exact Finset.sum_boole _ _
  rw [h]
  omega

/-- **Equal bottom lengths**: `L` is a translate of `K` (row form). -/
theorem core_rows_eq {H : ℤ → XPoly} {P Q : XPoly} {c1 c2 lo : ℤ}
    (hHlo : H lo ≠ 0) (hbelow : ∀ j, j < lo → H j = 0) (hP : P ≠ 0) (hQ : Q ≠ 0)
    {AK BK AL BL : ℤ → ℤ} (hABK : ∀ j, AK j ≤ BK j) (hABL : ∀ j, AL j ≤ BL j)
    (hK : ∀ j, H j * P + H (j - 1) * Q = ivl (AK j) (BK j))
    (hL : ∀ j, T c1 * (H (j - c2) * invert P + H (j - c2 + 1) * invert Q) =
      ivl (AL j) (BL j))
    (hNn : BL (lo - 1 + c2) - AL (lo - 1 + c2) = BK lo - AK lo) :
    ∃ v1 : ℤ, ∀ j, ivl (AL j) (BL j) = T v1 * ivl (AK (j - (c2 - 1))) (BK (j - (c2 - 1))) := by
  have hb1 : H lo * P = ivl (AK lo) (BK lo) := by
    have := hK lo
    rwa [hbelow (lo - 1) (by omega), zero_mul, add_zero] at this
  have hb2 : T c1 * (H lo * invert Q) = ivl (AL (lo - 1 + c2)) (BL (lo - 1 + c2)) := by
    have := hL (lo - 1 + c2)
    rwa [show lo - 1 + c2 - c2 + 1 = lo by ring, show lo - 1 + c2 - c2 = lo - 1 by ring,
      hbelow (lo - 1) (by omega), zero_mul, zero_add] at this
  have hN1 : AK lo < BK lo := by
    refine lt_of_ivl_ne_zero (hABK lo) ?_
    rw [← hb1]; exact mul_ne_zero hHlo hP
  have hX1 : (T 1 - 1) * (H lo * P) = T (AK lo) * (T (BK lo - AK lo) - 1) := by
    rw [hb1, T_one_sub_one_mul_ivl _ _ (hABK lo), T_sub_T]
  have hX2 : (T 1 - 1) * (T c1 * (H lo * invert Q)) =
      T (AL (lo - 1 + c2)) * (T (BK lo - AK lo) - 1) := by
    rw [hb2, T_one_sub_one_mul_ivl _ _ (hABL _), T_sub_T, hNn]
  -- `x^(a1 + c1) Q* = x^(a2) P`
  have hu : (T (BK lo - AK lo) - 1 : XPoly) ≠ 0 := T_sub_one_ne_zero (by omega)
  have hQs : invert Q = T (AL (lo - 1 + c2) - AK lo - c1) * P := by
    refine mul_left_cancel₀ (mul_ne_zero hu (mul_ne_zero (T_ne_zero (AK lo)) (T_ne_zero c1))) ?_
    have hT : (T (AK lo) * T c1 * T (AL (lo - 1 + c2) - AK lo - c1) : XPoly) =
        T (AL (lo - 1 + c2)) := by
      rw [← T_add, ← T_add]; exact T_congr (by ring)
    linear_combination (-(T c1 * invert Q)) * hX1 + P * hX2 -
      ((T (BK lo - AK lo) - 1) * P) * hT
  have hQ' : Q = T (-(AL (lo - 1 + c2) - AK lo - c1)) * invert P := by
    have := congrArg invert hQs
    rwa [invert_invert, map_mul, invert_T] at this
  refine ⟨AL (lo - 1 + c2) - AK lo, fun j => ?_⟩
  rw [← hL j, ← hK (j - (c2 - 1)), show j - (c2 - 1) - 1 = j - c2 by ring,
    show j - (c2 - 1) = j - c2 + 1 by ring, hQs, hQ']
  have hT1 : (T (AL (lo - 1 + c2) - AK lo) * T (-(AL (lo - 1 + c2) - AK lo - c1)) : XPoly) =
      T c1 := by
    rw [← T_add]; exact T_congr (by ring)
  have hT2 : (T c1 * T (AL (lo - 1 + c2) - AK lo - c1) : XPoly) =
      T (AL (lo - 1 + c2) - AK lo) := by
    rw [← T_add]; exact T_congr (by ring)
  linear_combination (-(H (j - c2) * invert P)) * hT1 + (H (j - c2 + 1) * P) * hT2

/-- **Proposition W1.5 and the `N = n + 1` case**, from the normalized data `a`, `b`. -/
theorem core_factor {H : ℤ → XPoly} {P Q : XPoly} {c1 c2 lo hi : ℤ} (hlohi : lo ≤ hi)
    (hHlo : H lo ≠ 0) (hHhi : H hi ≠ 0) (hH0 : ∀ j, (j < lo ∨ hi < j) → H j = 0)
    (hP : P ≠ 0)
    {AK BK AL BL : ℤ → ℤ} (hABK : ∀ j, AK j ≤ BK j) (hABL : ∀ j, AL j ≤ BL j)
    (hK : ∀ j, H j * P + H (j - 1) * Q = ivl (AK j) (BK j))
    (hL : ∀ j, T c1 * (H (j - c2) * invert P + H (j - c2 + 1) * invert Q) =
      ivl (AL j) (BL j))
    (hleft : ∀ j, AK (j - 1) < BK (j - 1) → AK j < BK j → AK (j + 1) < BK (j + 1) →
      2 * AK j - 1 ≤ AK (j - 1) + AK (j + 1))
    (hright : ∀ j, AK (j - 1) < BK (j - 1) → AK j < BK j → AK (j + 1) < BK (j + 1) →
      BK (j - 1) + BK (j + 1) ≤ 2 * BK j + 1)
    (hmid : ∀ j k : ℤ, 2 ≤ k → k ≤ BK (j - 1) - AK (j - 1) → k ≤ BK (j + 1) - AK (j + 1) →
      k - 1 ≤ BK j - AK j)
    (hgap : ∀ j j1 k : ℤ, 3 ≤ k → j + 2 ≤ j1 → AK j < BK j → k ≤ BK j1 - AK j1 →
      (∀ t, j < t → t < j1 → BK t ≤ AK t) → False)
    {N n : ℤ} {g : ℕ} {a b : XPoly} (hn : 1 ≤ n) (hδ : 1 ≤ N - n) (hg : 1 ≤ g)
    (hgN : (g : ℤ) ∣ N) (hgn : (g : ℤ) ∣ n)
    (ha : (T (g : ℤ) - 1) * a = T N - 1) (hb : (T (g : ℤ) - 1) * b = T n - 1) (ha0 : a ≠ 0)
    (hinva : invert a = T (g - N) * a) (hinvb : invert b = T (g - n) * b)
    {r d : ℤ} (hPr : invert P = T r * P) (haQ : a * Q = T (r + (N - n) - d) * b * P)
    (haQ' : a * invert Q = T d * b * P) :
    ∃ (R : ℤ → XPoly) (E0 E1 : XPoly) (w1 : ℤ),
      (∀ j, (j < lo ∨ hi < j) → R j = 0) ∧
      (∀ j, ivl (AK j) (BK j) = R j * E0 + R (j - 1) * E1) ∧
      (∀ j, ivl (AL j) (BL j) =
        T w1 * (R (j - c2) * invert E0 + R (j - c2 + 1) * invert E1)) ∧
      ((∃ (n' : ℕ) (t0 : ℤ), 1 ≤ n' ∧ E0 = ivl 0 ((n' : ℤ) + 1) ∧
          E1 = ivl t0 (t0 + (n' : ℤ)) ∧ ∀ j k, (R j).coeff k = 0 ∨ (R j).coeff k = 1) ∨
        ∃ u1 : ℤ, ∀ t, invert (R t) = T u1 * R (lo + hi - t)) := by
  obtain ⟨t0, ht0⟩ : ∃ t0, t0 = r + (N - n) - d := ⟨_, rfl⟩
  rw [← ht0] at haQ
  obtain ⟨e1, he1⟩ : ∃ e1, e1 = c1 + r := ⟨_, rfl⟩
  have hM : 1 ≤ N + n := by omega
  have hKZ : ∀ j, a * ivl (AK j) (BK j) = a * (H j * P) + T t0 * b * (H (j - 1) * P) := by
    intro j
    linear_combination (-a) * hK j + H (j - 1) * haQ
  have hT5 : (T e1 : XPoly) = T c1 * T r := by rw [← T_add, he1]
  have hT6 : (T (e1 + (N - n) - t0) : XPoly) = T c1 * T d := by
    rw [← T_add]; exact T_congr (by rw [ht0, he1]; ring)
  have hLZ : ∀ j, a * ivl (AL (j - 1 + c2)) (BL (j - 1 + c2)) =
      T e1 * a * (H (j - 1) * P) + T (e1 + (N - n) - t0) * b * (H j * P) := by
    intro j
    have hLj := hL (j - 1 + c2)
    rw [show j - 1 + c2 - c2 + 1 = j by ring, show j - 1 + c2 - c2 = j - 1 by ring] at hLj
    linear_combination (-a) * hLj + (a * T c1 * H (j - 1)) * hPr + (T c1 * H j) * haQ' -
      (a * H (j - 1) * P) * hT5 - (b * H j * P) * hT6
  have hlo' : ∀ j, j < lo → H j * P = 0 := fun j hj => by rw [hH0 j (Or.inl hj), zero_mul]
  have hgood := all_good hn hδ hg ha hb ha0 (fun j => H j * P) AK BK
    (fun j => AL (j - 1 + c2)) (fun j => BL (j - 1 + c2)) hABK (fun j => hABL _) hKZ hLZ lo hlo'
  choose sF mF hsm using hgood
  have hsm' : ∀ j, T (-(j * t0)) * (H j * P) = a * Gd g (N + n) (sF j) (mF j) := hsm
  -- the cofactor rows
  obtain ⟨R, hRdef⟩ : ∃ R : ℤ → XPoly, R = fun j => T (j * t0) * Gd g (N + n) (sF j) (mF j) :=
    ⟨_, rfl⟩
  have hRj : ∀ j, R j = T (j * t0) * Gd g (N + n) (sF j) (mF j) := fun j => by rw [hRdef]
  have hR : ∀ j, H j * P = a * R j := by
    intro j
    have hT : (T (j * t0) * T (-(j * t0)) : XPoly) = 1 := by
      rw [← T_add]; exact T_eq_one (by ring)
    rw [hRj]
    linear_combination (T (j * t0)) * hsm' j - (H j * P) * hT
  refine ⟨R, a, T t0 * b, e1 + N - g, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have := hR j
    rw [hH0 j hj, zero_mul] at this
    exact (mul_eq_zero.1 this.symm).resolve_left ha0
  · intro j
    refine mul_left_cancel₀ ha0 ?_
    linear_combination hKZ j + a * hR j + (T t0 * b) * hR (j - 1)
  · intro j
    refine mul_left_cancel₀ ha0 ?_
    have hLZ' := hLZ (j - c2 + 1)
    rw [show j - c2 + 1 - 1 + c2 = j by ring, show j - c2 + 1 - 1 = j - c2 by ring] at hLZ'
    rw [map_mul, invert_T, hinva, hinvb]
    have hT7 : (T (e1 + N - g) * T (g - N) : XPoly) = T e1 := by
      rw [← T_add]; exact T_congr (by ring)
    have hT8 : (T (e1 + N - g) * (T (-t0) * T (g - n)) : XPoly) = T (e1 + (N - n) - t0) := by
      rw [← T_add, ← T_add]; exact T_congr (by ring)
    linear_combination hLZ' + (T e1 * a) * hR (j - c2) +
      (T (e1 + (N - n) - t0) * b) * hR (j - c2 + 1) -
      (a ^ 2 * R (j - c2)) * hT7 - (a * b * R (j - c2 + 1)) * hT8
  rcases (show N - n = 1 ∨ 2 ≤ N - n by omega) with hδ1 | hδ2
  · -- `N = n + 1`: `g = 1`, the factor is a two-row set and the cofactor rows are `0/1`
    left
    have hg1 : g = 1 := by
      have h1 : (g : ℤ) ∣ 1 := by
        have := dvd_sub hgN hgn
        rwa [hδ1] at this
      have h2 : g ∣ 1 := by exact_mod_cast h1
      exact Nat.dvd_one.mp h2
    subst hg1
    have hX : (T 1 - 1 : XPoly) ≠ 0 := T_sub_one_ne_zero one_ne_zero
    have hai : a = ivl 0 N := by
      refine mul_left_cancel₀ hX ?_
      rw [T_one_sub_one_mul_ivl 0 N (by omega), T_zero]
      simpa using ha
    have hbi : b = ivl 0 n := by
      refine mul_left_cancel₀ hX ?_
      rw [T_one_sub_one_mul_ivl 0 n (by omega), T_zero]
      simpa using hb
    refine ⟨n.toNat, t0, by omega, ?_, ?_, ?_⟩
    · rw [hai, show ((n.toNat : ℕ) : ℤ) + 1 = N by omega]
    · rw [hbi, T_mul_ivl, show ((n.toNat : ℕ) : ℤ) = n by omega]
      congr 1 <;> ring
    · intro j k
      have e : T (j * t0) * Gd 1 (N + n) (sF j) (mF j) =
          T (j * t0 + sF j) * geo (N + n) (mF j) := by
        simp only [Gd, geo_one_right, T_add]
        ring
      rw [hRj, e, coeff_T_mul]
      exact coeff_geo_01 hM _ _
  · -- `N ≥ n + 2`: the cofactor is centrally symmetric (Proposition W1.5)
    right
    -- the transition at every row
    have htr : ∀ j, ∃ s', Trans N n (sF (j - 1)) (mF (j - 1)) (AK j + -(j * t0))
        (BK j + -(j * t0)) (AL (j - 1 + c2) + -(e1 + (j - 1) * t0))
        (BL (j - 1 + c2) + -(e1 + (j - 1) * t0)) s' (mF j) ∧ (mF j ≠ 0 → s' = sF j) := by
      intro j
      obtain ⟨s', m', hV, htj⟩ := good_step hn hδ hg ha hb ha0 (fun j => H j * P) AK BK
        (fun j => AL (j - 1 + c2)) (fun j => BL (j - 1 + c2)) hABK (fun j => hABL _) hKZ hLZ j
        (hsm (j - 1))
      have hG : Gd g (N + n) s' m' = Gd g (N + n) (sF j) (mF j) :=
        mul_left_cancel₀ ha0 (hV.symm.trans (hsm j))
      obtain ⟨hm, hs⟩ := Gd_inj hg hM hG
      subst hm
      exact ⟨s', htj, hs⟩
    have hmz : ∀ j, mF j = 0 ↔ H j = 0 := by
      intro j
      rw [← Gd_eq_zero_iff (M := N + n) (s := sF j) (m := mF j) hg]
      constructor
      · intro h0
        have h1 := hR j
        rw [hRj, h0, mul_zero, mul_zero] at h1
        exact (mul_eq_zero.1 h1).resolve_right hP
      · intro h0
        have h1 := hsm' j
        rw [h0, zero_mul, mul_zero] at h1
        exact (mul_eq_zero.1 h1.symm).resolve_left ha0
    have hmlo : mF lo ≠ 0 := fun h => hHlo ((hmz lo).1 h)
    have hmhi : mF hi ≠ 0 := fun h => hHhi ((hmz hi).1 h)
    have hmout : ∀ j, (j < lo ∨ hi < j) → mF j = 0 := fun j hj => (hmz j).2 (hH0 j hj)
    -- Step 1: no zero cofactor row between `lo` and `hi`
    have step1 : ∀ j, lo ≤ j → j ≤ hi → mF j ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      obtain ⟨j0, ⟨hj0lo, hj0hi, hj0⟩, hmin⟩ := Int.exists_least_of_bdd
        (P := fun j => lo ≤ j ∧ j ≤ hi ∧ mF j = 0) ⟨lo, fun z hz => hz.1⟩ hcon
      have hj0lo' : lo < j0 := by
        rcases eq_or_lt_of_le hj0lo with h | h
        · subst h; exact absurd hj0 hmlo
        · exact h
      have hj0prev : mF (j0 - 1) ≠ 0 := by
        intro h
        have := hmin (j0 - 1) ⟨by omega, by omega, h⟩
        omega
      have hj0hi' : j0 < hi := by
        rcases eq_or_lt_of_le hj0hi with h | h
        · subst h; exact absurd hj0 hmhi
        · exact h
      obtain ⟨j1, ⟨hj1a, hj1b, hj1⟩, hmin1⟩ := Int.exists_least_of_bdd
        (P := fun j => j0 < j ∧ j ≤ hi ∧ mF j ≠ 0) ⟨j0, fun z hz => hz.1.le⟩
        ⟨hi, hj0hi', le_rfl, hmhi⟩
      have hzero : ∀ t, j0 ≤ t → t < j1 → mF t = 0 := by
        intro t ht1 ht2
        rcases eq_or_lt_of_le ht1 with h | h
        · subst h; exact hj0
        · by_contra hne
          have := hmin1 t ⟨h, by omega, hne⟩
          omega
      -- row `j0` has length `n`
      obtain ⟨s0, htr0, -⟩ := htr j0
      obtain ⟨hm01, hA0, hB0⟩ := Trans.last htr0 hj0prev hj0
      -- row `j0 - 1` has length at least `N`
      obtain ⟨sp, htrp, -⟩ := htr (j0 - 1)
      have hlenp := Trans.len_one hn htrp hm01
      -- rows strictly between `j0` and `j1` are empty
      have hempty : ∀ t, j0 < t → t < j1 → BK t ≤ AK t := by
        intro t ht1 ht2
        obtain ⟨st, htrt, -⟩ := htr t
        have := Trans.empty htrt (hzero (t - 1) (by omega) (by omega)) (hzero t (by omega) ht2)
        omega
      -- row `j1` is a fresh tile bottom, of length `N`
      obtain ⟨s1, htr1, -⟩ := htr j1
      obtain ⟨-, hB1, -⟩ := Trans.fresh htr1 (hzero (j1 - 1) (by omega) (by omega)) hj1
      rcases eq_or_lt_of_le (show j0 + 1 ≤ j1 by omega) with h | h
      · subst h
        have := hmid j0 N (by omega) (by omega) (by omega)
        omega
      · exact hgap j0 j1 N (by omega) (by omega) (by omega) (by omega) hempty
    -- the data of Proposition W1.5
    have hfresh : mF lo = 1 ∧ BK lo + -(lo * t0) = AK lo + -(lo * t0) + N ∧
        sF lo = AK lo + -(lo * t0) := by
      obtain ⟨s', htr', hs'⟩ := htr lo
      obtain ⟨h1, h2, h3⟩ := Trans.fresh htr' (hmout (lo - 1) (Or.inl (by omega))) hmlo
      exact ⟨h1, h2, by rw [← hs' hmlo]; exact h3⟩
    have hlast : mF hi = 1 := by
      obtain ⟨s', htr', -⟩ := htr (hi + 1)
      rw [show hi + 1 - 1 = hi by ring] at htr'
      exact (Trans.last htr' hmhi (hmout (hi + 1) (Or.inr (by omega)))).1
    have hne : ∀ t, lo ≤ t → t ≤ hi → AK t < BK t := by
      intro t ht1 ht2
      rcases eq_or_lt_of_le ht1 with h | h
      · subst h; omega
      · obtain ⟨s', htr', -⟩ := htr t
        have := Trans.nonempty hn (by omega) htr' (step1 (t - 1) (by omega) (by omega))
        omega
    have hMn : (0 : ℤ) ≤ N + n := by omega
    obtain ⟨c, hc⟩ := w15_core hn hδ2 rfl hlohi sF (fun j => (mF j : ℤ) * (N + n))
      (fun j => AK j + -(j * t0)) (fun j => BK j + -(j * t0))
      (fun j hj1 hj2 => by
        have h1 : (1 : ℤ) ≤ mF j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (step1 j hj1 hj2)
        have := mul_le_mul_of_nonneg_right h1 hMn
        show N + n ≤ (mF j : ℤ) * (N + n)
        linarith)
      (by
        refine ⟨?_, hfresh.2.2.symm, ?_⟩
        · show (mF lo : ℤ) * (N + n) = N + n
          rw [hfresh.1, Nat.cast_one, one_mul]
        · show BK lo + -(lo * t0) = sF lo + N
          rw [hfresh.2.2]; exact hfresh.2.1)
      (fun j hj1 hj2 => by
        obtain ⟨s', htr', hs'⟩ := htr j
        have hm1 := step1 (j - 1) (by omega) (by omega)
        have hm2 := step1 j (by omega) hj2
        rw [hs' hm2] at htr'
        unfold Trans at htr'
        rcases htr' with h | h | h | h | h | h
        · exact absurd h.1 hm1
        · exact absurd h.1 hm1
        · obtain ⟨-, hA, hB, -, -, hs, hm⟩ := h
          refine Or.inl ⟨hA, hB, hs, ?_⟩
          show (mF j : ℤ) * (N + n) = (mF (j - 1) : ℤ) * (N + n) + (N + n)
          rw [hm]; push_cast; ring
        · obtain ⟨-, hA, hB, -, -, hs, hm⟩ := h
          refine Or.inr (Or.inl ⟨hA, hB, hs, ?_⟩)
          show (mF j : ℤ) * (N + n) = (mF (j - 1) : ℤ) * (N + n)
          rw [hm]
        · obtain ⟨-, hA, hB, -, -, hs, hm⟩ := h
          refine Or.inr (Or.inr (Or.inl ⟨hA, hB, hs, ?_⟩))
          show (mF j : ℤ) * (N + n) = (mF (j - 1) : ℤ) * (N + n)
          rw [hm]
        · obtain ⟨-, hA, hB, -, -, hs, hm⟩ := h
          refine Or.inr (Or.inr (Or.inr ⟨hA, hB, hs, ?_⟩))
          show (mF j : ℤ) * (N + n) = (mF (j - 1) : ℤ) * (N + n) - (N + n)
          rw [← hm]; push_cast; ring)
      (by
        show (mF hi : ℤ) * (N + n) = N + n
        rw [hlast, Nat.cast_one, one_mul])
      (fun j hj1 hj2 => by
        have := hleft j (hne (j - 1) (by omega) (by omega)) (hne j (by omega) (by omega))
          (hne (j + 1) (by omega) (by omega))
        show 2 * (AK j + -(j * t0)) - 1 ≤
          (AK (j - 1) + -((j - 1) * t0)) + (AK (j + 1) + -((j + 1) * t0))
        rw [show (j - 1) * t0 = j * t0 - t0 by ring, show (j + 1) * t0 = j * t0 + t0 by ring]
        omega)
      (fun j hj1 hj2 => by
        have := hright j (hne (j - 1) (by omega) (by omega)) (hne j (by omega) (by omega))
          (hne (j + 1) (by omega) (by omega))
        show (BK (j - 1) + -((j - 1) * t0)) + (BK (j + 1) + -((j + 1) * t0)) ≤
          2 * (BK j + -(j * t0)) + 1
        rw [show (j - 1) * t0 = j * t0 - t0 by ring, show (j + 1) * t0 = j * t0 + t0 by ring]
        omega)
    -- central symmetry of the cofactor
    refine ⟨-c - (lo + hi) * t0 - (g - 1), fun t => ?_⟩
    rw [hRj, hRj]
    by_cases ht : lo ≤ t ∧ t ≤ hi
    · obtain ⟨hc1, hc2⟩ := hc t ht.1 ht.2
      have hc1' : sF t + (sF (lo + hi - t) + (mF (lo + hi - t) : ℤ) * (N + n) - (N + n)) = c :=
        hc1
      have hc2' : (mF t : ℤ) * (N + n) = (mF (lo + hi - t) : ℤ) * (N + n) := hc2
      have hW' : (mF (lo + hi - t) : ℤ) = mF t :=
        (mul_right_cancel₀ (by omega : N + n ≠ 0) hc2').symm
      have hmeq : mF (lo + hi - t) = mF t := by exact_mod_cast hW'
      simp only [T_mul_Gd]
      rw [invert_Gd, hmeq]
      exact congrArg (fun x => Gd g (N + n) x (mF t))
        (by linear_combination -hc1' + (N + n) * hW')
    · have h1 : t < lo ∨ hi < t := by omega
      have h2 : lo + hi - t < lo ∨ hi < lo + hi - t := by omega
      rw [Gd_eq_zero_iff hg |>.2 (hmout t h1), Gd_eq_zero_iff hg |>.2 (hmout _ h2)]
      simp

/-- **The case `n < N`** (W1 sections 1-4 and Proposition W1.5), row form. -/
theorem core_rows {H : ℤ → XPoly} {P Q : XPoly} {c1 c2 lo hi : ℤ} (hlohi : lo ≤ hi)
    (hHlo : H lo ≠ 0) (hHhi : H hi ≠ 0) (hH0 : ∀ j, (j < lo ∨ hi < j) → H j = 0)
    (hP : P ≠ 0) (hQ : Q ≠ 0)
    {AK BK AL BL : ℤ → ℤ} (hABK : ∀ j, AK j ≤ BK j) (hABL : ∀ j, AL j ≤ BL j)
    (hK : ∀ j, H j * P + H (j - 1) * Q = ivl (AK j) (BK j))
    (hL : ∀ j, T c1 * (H (j - c2) * invert P + H (j - c2 + 1) * invert Q) =
      ivl (AL j) (BL j))
    (hNn : BL (lo - 1 + c2) - AL (lo - 1 + c2) < BK lo - AK lo)
    (hleft : ∀ j, AK (j - 1) < BK (j - 1) → AK j < BK j → AK (j + 1) < BK (j + 1) →
      2 * AK j - 1 ≤ AK (j - 1) + AK (j + 1))
    (hright : ∀ j, AK (j - 1) < BK (j - 1) → AK j < BK j → AK (j + 1) < BK (j + 1) →
      BK (j - 1) + BK (j + 1) ≤ 2 * BK j + 1)
    (hmid : ∀ j k : ℤ, 2 ≤ k → k ≤ BK (j - 1) - AK (j - 1) → k ≤ BK (j + 1) - AK (j + 1) →
      k - 1 ≤ BK j - AK j)
    (hgap : ∀ j j1 k : ℤ, 3 ≤ k → j + 2 ≤ j1 → AK j < BK j → k ≤ BK j1 - AK j1 →
      (∀ t, j < t → t < j1 → BK t ≤ AK t) → False) :
    ∃ (R : ℤ → XPoly) (E0 E1 : XPoly) (w1 : ℤ),
      (∀ j, (j < lo ∨ hi < j) → R j = 0) ∧
      (∀ j, ivl (AK j) (BK j) = R j * E0 + R (j - 1) * E1) ∧
      (∀ j, ivl (AL j) (BL j) =
        T w1 * (R (j - c2) * invert E0 + R (j - c2 + 1) * invert E1)) ∧
      ((∃ (n' : ℕ) (t0 : ℤ), 1 ≤ n' ∧ E0 = ivl 0 ((n' : ℤ) + 1) ∧
          E1 = ivl t0 (t0 + (n' : ℤ)) ∧ ∀ j k, (R j).coeff k = 0 ∨ (R j).coeff k = 1) ∨
        ∃ u1 : ℤ, ∀ t, invert (R t) = T u1 * R (lo + hi - t)) := by
  have hb1 : H lo * P = ivl (AK lo) (BK lo) := by
    have := hK lo
    rwa [hH0 (lo - 1) (Or.inl (by omega)), zero_mul, add_zero] at this
  have hb2 : T c1 * (H lo * invert Q) = ivl (AL (lo - 1 + c2)) (BL (lo - 1 + c2)) := by
    have := hL (lo - 1 + c2)
    rwa [show lo - 1 + c2 - c2 + 1 = lo by ring, show lo - 1 + c2 - c2 = lo - 1 by ring,
      hH0 (lo - 1) (Or.inl (by omega)), zero_mul, zero_add] at this
  obtain ⟨N, hN⟩ : ∃ N, N = BK lo - AK lo := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = BL (lo - 1 + c2) - AL (lo - 1 + c2) := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by
    have : AK lo < BK lo := by
      refine lt_of_ivl_ne_zero (hABK lo) ?_
      rw [← hb1]; exact mul_ne_zero hHlo hP
    omega
  have hn1 : 1 ≤ n := by
    have : AL (lo - 1 + c2) < BL (lo - 1 + c2) := by
      refine lt_of_ivl_ne_zero (hABL _) ?_
      rw [← hb2]
      exact mul_ne_zero (T_ne_zero c1) (mul_ne_zero hHlo (invert_ne_zero hQ))
    omega
  have hX1 : (T 1 - 1) * (H lo * P) = T (AK lo) * (T N - 1) := by
    rw [hb1, T_one_sub_one_mul_ivl _ _ (hABK lo), T_sub_T, hN]
  have hX2 : (T 1 - 1) * (T c1 * (H lo * invert Q)) = T (AL (lo - 1 + c2)) * (T n - 1) := by
    rw [hb2, T_one_sub_one_mul_ivl _ _ (hABL _), T_sub_T, hn]
  have hstar : T (AK lo) * (T N - 1) * (T c1 * invert Q) =
      T (AL (lo - 1 + c2)) * (T n - 1) * P := by
    linear_combination (-(T c1 * invert Q)) * hX1 + P * hX2
  -- `P` divides `x^N - 1`, so it is palindromic
  obtain ⟨Nn, hNn'⟩ : ∃ Nn : ℕ, (Nn : ℤ) = N := ⟨N.toNat, by omega⟩
  obtain ⟨nn, hnn'⟩ : ∃ nn : ℕ, (nn : ℤ) = n := ⟨n.toNat, by omega⟩
  have hPdvd : P ∣ T (Nn : ℤ) - 1 := by
    refine ⟨T (-(AK lo)) * (T 1 - 1) * H lo, ?_⟩
    have hT : (T (-(AK lo)) * T (AK lo) : XPoly) = 1 := by
      rw [← T_add]; exact T_eq_one (by ring)
    rw [hNn']
    linear_combination (-(T (-(AK lo)))) * hX1 - (T N - 1) * hT
  obtain ⟨e, r, he, hPe⟩ := invert_eq_of_dvd_T_sub_one (by omega : 0 < Nn) hPdvd
  have hev : ev1 P ≠ 0 := by
    intro h0
    have := congrArg ev1 hb1
    rw [map_mul, h0, mul_zero, ev1_ivl _ _ (hABK lo)] at this
    omega
  have he1 : e = 1 := by
    have := congrArg ev1 hPe
    rw [ev1_invert, map_mul, map_mul, ev1_C, ev1_T, mul_one] at this
    rcases he with h | h
    · exact h
    · rw [h] at this
      exact absurd (by linarith : ev1 P = 0) hev
  have hPr : invert P = T r * P := by rw [hPe, he1, map_one, one_mul]
  -- the normalized `a`, `b`
  set g := Nat.gcd Nn nn with hgdef
  have hg : 1 ≤ g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hgN : (g : ℤ) * ((Nn / g : ℕ) : ℤ) = N := by
    rw [← hNn']; exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left Nn nn)
  have hgn : (g : ℤ) * ((nn / g : ℕ) : ℤ) = n := by
    rw [← hnn']; exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right Nn nn)
  obtain ⟨a, ha_def⟩ : ∃ a, a = geo g (Nn / g) := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b, b = geo g (nn / g) := ⟨_, rfl⟩
  have ha : (T (g : ℤ) - 1) * a = T N - 1 := by rw [ha_def, T_sub_one_mul_geo, hgN]
  have hb : (T (g : ℤ) - 1) * b = T n - 1 := by rw [hb_def, T_sub_one_mul_geo, hgn]
  have ha0 : a ≠ 0 := by
    rw [ha_def]
    refine geo_ne_zero _ (Nat.pos_iff_ne_zero.1 (Nat.div_pos ?_ hg))
    exact Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left Nn nn)
  have hinva : invert a = T (g - N) * a := by
    rw [ha_def, invert_geo]
    exact congrArg (· * _) (T_congr (by linear_combination -hgN))
  have hinvb : invert b = T (g - n) * b := by
    rw [hb_def, invert_geo]
    exact congrArg (· * _) (T_congr (by linear_combination -hgn))
  have hu : (T (g : ℤ) - 1 : XPoly) ≠ 0 := T_sub_one_ne_zero (by omega)
  -- `x^(a1 + c1) a Q* = x^(a2) b P`
  have hss : T (AK lo) * a * T c1 * invert Q = T (AL (lo - 1 + c2)) * b * P := by
    refine mul_left_cancel₀ hu ?_
    linear_combination hstar + (T (AK lo) * T c1 * invert Q) * ha -
      (T (AL (lo - 1 + c2)) * P) * hb
  have haQ' : a * invert Q = T (AL (lo - 1 + c2) - AK lo - c1) * b * P := by
    have hT10 : (T (-(AK lo) - c1) * T (AK lo) * T c1 : XPoly) = 1 := by
      rw [← T_add, ← T_add]; exact T_eq_one (by ring)
    have hT11 : (T (-(AK lo) - c1) * T (AL (lo - 1 + c2)) : XPoly) =
        T (AL (lo - 1 + c2) - AK lo - c1) := by
      rw [← T_add]; exact T_congr (by ring)
    linear_combination (T (-(AK lo) - c1)) * hss - (a * invert Q) * hT10 + (b * P) * hT11
  have haQ : a * Q = T (r + (N - n) - (AL (lo - 1 + c2) - AK lo - c1)) * b * P := by
    have hinv := congrArg invert haQ'
    simp only [map_mul, invert_T, invert_invert, hinva, hinvb, hPr] at hinv
    have hT12 : (T (N - g) * T (g - N) : XPoly) = 1 := by
      rw [← T_add]; exact T_eq_one (by ring)
    have hT13 : (T (N - g) * T (-(AL (lo - 1 + c2) - AK lo - c1)) * T (g - n) * T r : XPoly) =
        T (r + (N - n) - (AL (lo - 1 + c2) - AK lo - c1)) := by
      rw [← T_add, ← T_add, ← T_add]; exact T_congr (by ring)
    linear_combination (T (N - g)) * hinv - (a * Q) * hT12 + (b * P) * hT13
  exact core_factor hlohi hHlo hHhi hH0 hP hABK hABL hK hL hleft hright hmid hgap hn1
    (by omega) hg ⟨_, hgN.symm⟩ ⟨_, hgn.symm⟩ ha hb ha0 hinva hinvb hPr haQ haQ'

end HomometricPlanarLatticeConvexSets
