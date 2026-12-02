/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# The row-sequence core of Proposition W1.5

Core row-shift argument for Proposition W1.5: the left shifts `s j - s (j - 1)`
of the cofactor rows are non-decreasing, the right shifts are non-increasing
(row convexity of `K`), so with equal totals they are reverses of each other,
and the cofactor is centrally symmetric: `s t + r (lo + hi - t)` is constant
and `W` is a palindrome (`w15_core`).
-/

@[expose] public noncomputable section

namespace HomometricPlanarLatticeConvexSets

/-- A predicate on `(lo, hi]` that is closed downwards (`P (j + 1) → P j`)
is an initial segment `(lo, a]`. -/
theorem w15_threshold (P : ℤ → Prop) {lo hi : ℤ} (hlohi : lo ≤ hi)
    (hmono : ∀ j, lo < j → j < hi → P (j + 1) → P j) :
    ∃ a, lo ≤ a ∧ a ≤ hi ∧ ∀ j, lo < j → j ≤ hi → (P j ↔ j ≤ a) := by
  have key : ∀ k : ℕ, ∀ u, u = lo + k → u ≤ hi →
      ∃ a, lo ≤ a ∧ a ≤ u ∧ ∀ j, lo < j → j ≤ u → (P j ↔ j ≤ a) := by
    intro k
    induction k with
    | zero =>
      intro u hu _
      have h0 : u = lo := by simpa using hu
      exact ⟨lo, le_rfl, h0.ge, fun j hj1 hj2 => absurd hj2 (by omega)⟩
    | succ k ih =>
      intro u hu hk
      have hlo : lo < u := by push_cast at hu; omega
      obtain ⟨a, ha1, ha2, ha⟩ := ih (u - 1) (by push_cast at hu; omega)
        (by omega)
      by_cases hP : P u
      · have hak : a = u - 1 := by
          by_contra hne
          have h1 : ¬ P (u - 1) := by
            rw [ha (u - 1) (by omega) le_rfl]; omega
          have e : u - 1 + 1 = u := by ring
          exact h1 (hmono (u - 1) (by omega) (by omega) (by rw [e]; exact hP))
        refine ⟨u, by omega, le_rfl, fun j hj1 hj2 => ?_⟩
        by_cases hj : j ≤ u - 1
        · exact ⟨fun _ => hj2, fun _ => (ha j hj1 hj).mpr (by omega)⟩
        · have hju : j = u := by omega
          rw [hju]
          exact ⟨fun _ => le_rfl, fun _ => hP⟩
      · refine ⟨a, ha1, by omega, fun j hj1 hj2 => ?_⟩
        by_cases hj : j ≤ u - 1
        · exact ha j hj1 hj
        · have hju : j = u := by omega
          rw [hju]
          exact ⟨fun h => absurd h hP, fun h => by omega⟩
  obtain ⟨a, h1, h2, h3⟩ := key (hi - lo).toNat hi (by omega) le_rfl
  exact ⟨a, h1, h2, h3⟩

/-- A sequence whose increments are `x` on `(lo, a]` and `y` on `(a, hi]`
has the evident closed form. -/
theorem w15_closed (P : ℤ → Prop) (f : ℤ → ℤ) {x y lo hi a : ℤ} (ha : lo ≤ a)
    (hP : ∀ j, lo < j → j ≤ hi → (P j ↔ j ≤ a))
    (hf : ∀ j, lo < j → j ≤ hi →
      (P j → f j = f (j - 1) + x) ∧ (¬ P j → f j = f (j - 1) + y)) :
    ∀ t, lo ≤ t → t ≤ hi →
      f t = f lo + x * (min t a - lo) + y * (t - min t a) := by
  have key : ∀ k : ℕ, ∀ t, t = lo + k → t ≤ hi →
      f t = f lo + x * (min t a - lo) + y * (t - min t a) := by
    intro k
    induction k with
    | zero =>
      intro t ht _
      have h0 : t = lo := by simpa using ht
      rw [h0, min_eq_left ha]
      ring
    | succ k ih =>
      intro t ht hk
      have hlo : lo < t := by push_cast at ht; omega
      have ih' := ih (t - 1) (by push_cast at ht; omega) (by omega)
      obtain ⟨hf1, hf2⟩ := hf t hlo hk
      by_cases hj : t ≤ a
      · rw [hf1 ((hP t hlo hk).mpr hj), ih', min_eq_left hj,
          min_eq_left (by omega : t - 1 ≤ a)]
        ring
      · rw [hf2 (fun h => hj ((hP t hlo hk).mp h)), ih',
          min_eq_right (by omega : a ≤ t), min_eq_right (by omega : a ≤ t - 1)]
        ring
  intro t ht1 ht2
  exact key (t - lo).toNat t (by omega) ht2

/-- Proposition W1.5, Steps 2-4: under the four row-step cases and row
convexity of `K` on both sides, the cofactor rows are centrally symmetric. -/
theorem w15_core {N n M lo hi : ℤ} (hn : 1 ≤ n) (hδ : 2 ≤ N - n) (hM : M = N + n)
    (hlohi : lo ≤ hi) (s W A B : ℤ → ℤ)
    (hW : ∀ j, lo ≤ j → j ≤ hi → M ≤ W j)
    (hbot : W lo = M ∧ A lo = s lo ∧ B lo = s lo + N)
    (hstep : ∀ j, lo < j → j ≤ hi →
      (A j = s (j - 1) - N ∧ B j = s (j - 1) + W (j - 1) ∧
          s j = s (j - 1) - N ∧ W j = W (j - 1) + M) ∨
      (A j = s (j - 1) ∧ B j = s (j - 1) + W (j - 1) ∧
          s j = s (j - 1) + n ∧ W j = W (j - 1)) ∨
      (A j = s (j - 1) - N ∧ B j = s (j - 1) + W (j - 1) - N ∧
          s j = s (j - 1) - N ∧ W j = W (j - 1)) ∨
      (A j = s (j - 1) ∧ B j = s (j - 1) + W (j - 1) - N ∧
          s j = s (j - 1) + n ∧ W j = W (j - 1) - M))
    (htop : W hi = M)
    (hleft : ∀ j, lo < j → j < hi → 2 * A j - 1 ≤ A (j - 1) + A (j + 1))
    (hright : ∀ j, lo < j → j < hi → B (j - 1) + B (j + 1) ≤ 2 * B j + 1) :
    ∃ c : ℤ, ∀ t, lo ≤ t → t ≤ hi →
      s t + (s (lo + hi - t) + W (lo + hi - t) - M) = c ∧ W t = W (lo + hi - t) := by
  subst hM
  obtain ⟨hWlo, hAlo, hBlo⟩ := hbot
  -- Left ends never exceed the row start; right ends dominate `r + N`.
  have hA : ∀ k, lo ≤ k → k ≤ hi → A k ≤ s k := by
    intro k hk1 hk2
    rcases eq_or_lt_of_le hk1 with h | h
    · subst h; omega
    · rcases hstep k h hk2 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
        ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> omega
  have hB : ∀ k, lo ≤ k → k ≤ hi → s k + W k - (N + n) + N ≤ B k := by
    intro k hk1 hk2
    rcases eq_or_lt_of_le hk1 with h | h
    · subst h; omega
    · rcases hstep k h hk2 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
        ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> omega
  -- Step 3 (left): a left shift `+n` is never followed by `-N`.
  have monoL : ∀ j, lo < j → j < hi →
      s (j + 1) = s (j + 1 - 1) - N → s j = s (j - 1) - N := by
    intro j hj1 hj2 hL
    have e : j + 1 - 1 = j := by ring
    rw [e] at hL
    have hAj := hA (j - 1) (by omega) (by omega)
    have hl := hleft j hj1 hj2
    have hnext := hstep (j + 1) (by omega) (by omega)
    rw [e] at hnext
    rcases hstep j hj1 hj2.le with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
        ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
      rcases hnext with ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ |
        ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ <;> omega
  -- Step 3 (right): a right shift `-N` is never followed by `+n`.
  have monoR : ∀ j, lo < j → j < hi →
      s (j + 1) + W (j + 1) = s (j + 1 - 1) + W (j + 1 - 1) + n →
        s j + W j = s (j - 1) + W (j - 1) + n := by
    intro j hj1 hj2 hR
    have e : j + 1 - 1 = j := by ring
    rw [e] at hR
    have hBj := hB (j - 1) (by omega) (by omega)
    have hr := hright j hj1 hj2
    have hnext := hstep (j + 1) (by omega) (by omega)
    rw [e] at hnext
    rcases hstep j hj1 hj2.le with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
        ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
      rcases hnext with ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ |
        ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ <;> omega
  -- The increments of `s` and of `s + W` (that is, of `r`).
  have hsL : ∀ j, lo < j → j ≤ hi →
      (s j = s (j - 1) - N → s j = s (j - 1) + -N) ∧
        (¬ s j = s (j - 1) - N → s j = s (j - 1) + n) := by
    intro j h1 h2
    refine ⟨fun h => by omega, fun h => ?_⟩
    rcases hstep j h1 h2 with ⟨_, _, h3, _⟩ | ⟨_, _, h3, _⟩ | ⟨_, _, h3, _⟩ |
      ⟨_, _, h3, _⟩ <;> omega
  have hFR : ∀ j, lo < j → j ≤ hi →
      (s j + W j = s (j - 1) + W (j - 1) + n →
          s j + W j = s (j - 1) + W (j - 1) + n) ∧
        (¬ s j + W j = s (j - 1) + W (j - 1) + n →
          s j + W j = s (j - 1) + W (j - 1) + -N) := by
    intro j h1 h2
    refine ⟨fun h => h, fun h => ?_⟩
    rcases hstep j h1 h2 with ⟨_, _, h3, h4⟩ | ⟨_, _, h3, h4⟩ | ⟨_, _, h3, h4⟩ |
      ⟨_, _, h3, h4⟩ <;> omega
  obtain ⟨a, ha1, ha2, haP⟩ :=
    w15_threshold (fun j => s j = s (j - 1) - N) hlohi monoL
  obtain ⟨b, hb1, hb2, hbP⟩ :=
    w15_threshold (fun j => s j + W j = s (j - 1) + W (j - 1) + n) hlohi monoR
  have hs : ∀ t, lo ≤ t → t ≤ hi →
      s t = s lo + -N * (min t a - lo) + n * (t - min t a) :=
    w15_closed (fun j => s j = s (j - 1) - N) s ha1 haP hsL
  have hF : ∀ t, lo ≤ t → t ≤ hi →
      s t + W t = s lo + W lo + n * (min t b - lo) + -N * (t - min t b) :=
    w15_closed (fun j => s j + W j = s (j - 1) + W (j - 1) + n)
      (fun j => s j + W j) hb1 hbP hFR
  -- Step 4: equal totals force `a + b = lo + hi`.
  have hab : (N + n) * (lo + hi - a - b) = 0 := by
    have h1 := hs hi hlohi le_rfl
    have h2 := hF hi hlohi le_rfl
    rw [min_eq_right ha2] at h1
    rw [min_eq_right hb2] at h2
    linear_combination h2 - h1 - htop + hWlo
  obtain rfl : b = lo + hi - a := by
    rcases Int.mul_eq_zero.mp hab with h | h <;> omega
  have key : ∀ t, lo ≤ t → t ≤ hi →
      s t + (s (lo + hi - t) + W (lo + hi - t) - (N + n)) =
        s lo + s lo + -N * (a - lo) + n * (hi - a) := by
    intro t ht1 ht2
    have e1 := hs t ht1 ht2
    have e2 := hF (lo + hi - t) (by omega) (by omega)
    rcases le_total t a with h | h
    · rw [min_eq_left h] at e1
      rw [min_eq_right (by omega : lo + hi - a ≤ lo + hi - t)] at e2
      linear_combination e1 + e2 + hWlo
    · rw [min_eq_right h] at e1
      rw [min_eq_left (by omega : lo + hi - t ≤ lo + hi - a)] at e2
      linear_combination e1 + e2 + hWlo
  refine ⟨s lo + s lo + -N * (a - lo) + n * (hi - a), fun t ht1 ht2 => ?_⟩
  refine ⟨key t ht1 ht2, ?_⟩
  have k1 := key t ht1 ht2
  have k2 := key (lo + hi - t) (by omega) (by omega)
  have e : lo + hi - (lo + hi - t) = t := by ring
  rw [e] at k2
  linear_combination k2 - k1

end HomometricPlanarLatticeConvexSets
