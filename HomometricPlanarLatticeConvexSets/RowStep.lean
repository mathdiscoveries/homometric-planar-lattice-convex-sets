/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HomometricPlanarLatticeConvexSets.RowPoly
public import HomometricPlanarLatticeConvexSets.RowPair
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

set_option autoImplicit false

/-!
# The row step of the width-one factor theorem

`Gd g M s m = x^s [g]_x [m]_{x^M}` is a "good" cofactor row (paper W1, section 2).
`row_step` is Lemma 2 plus Lemma 3: if the cofactor row below is good and the rows
of `K` and `L` at one height are intervals, the cofactor row above is good, with one
of the listed transitions. `all_good` is the induction of section 4 from the empty
rows below the cofactor.
-/

@[expose] public noncomputable section

namespace HomometricPlanarLatticeConvexSets

open LaurentPolynomial

/-- A good cofactor row `x^s [g]_x [m]_{x^M}`. -/
def Gd (g : ℕ) (M s : ℤ) (m : ℕ) : XPoly := T s * geo 1 g * geo M m

lemma Gd_zero (g : ℕ) (M s : ℤ) : Gd g M s 0 = 0 := by simp [Gd, geo]

lemma T_congr {e f : ℤ} (h : e = f) : (T e : XPoly) = T f := by rw [h]

lemma T_eq_one {e : ℤ} (h : e = 0) : (T e : XPoly) = 1 := by rw [h, T_zero]

/-! Cleared identities `(x^M - 1)(x^B - x^A) = (x^N - 1) x^s' (x^W' - 1) + (x^n - 1) x^s (x^W - 1)`
for the transitions of Lemma 3. -/

lemma case_id_0 {N n s A B s' W W' : ℤ} (hB : B = A + N) (hs' : s' = A) (hW : W = 0)
    (hW' : W' = N + n) :
    (T (N + n) - 1 : XPoly) * (T B - T A) =
      (T N - 1) * T s' * (T W' - 1) + (T n - 1) * T s * (T W - 1) := by
  rw [hB, hs', hW, hW', T_zero]
  simp only [T_add]
  ring

lemma case_id_a {N n s A B s' W W' : ℤ} (hA : A = s - N) (hB : B = s + W) (hs' : s' = s - N)
    (hW' : W' = W + (N + n)) :
    (T (N + n) - 1 : XPoly) * (T B - T A) =
      (T N - 1) * T s' * (T W' - 1) + (T n - 1) * T s * (T W - 1) := by
  obtain ⟨σ, rfl⟩ : ∃ σ, s = σ + N := ⟨s - N, by ring⟩
  rw [hA, hB, hs', hW', show σ + N - N = σ by ring]
  simp only [T_add]
  ring

lemma case_id_b {N n s A B s' W W' : ℤ} (hA : A = s) (hB : B = s + W) (hs' : s' = s + n)
    (hW' : W' = W) :
    (T (N + n) - 1 : XPoly) * (T B - T A) =
      (T N - 1) * T s' * (T W' - 1) + (T n - 1) * T s * (T W - 1) := by
  rw [hA, hB, hs', hW']
  simp only [T_add]
  ring

lemma case_id_c {N n s A B s' W W' : ℤ} (hA : A = s - N) (hB : B = s + W - N)
    (hs' : s' = s - N) (hW' : W' = W) :
    (T (N + n) - 1 : XPoly) * (T B - T A) =
      (T N - 1) * T s' * (T W' - 1) + (T n - 1) * T s * (T W - 1) := by
  obtain ⟨σ, rfl⟩ : ∃ σ, s = σ + N := ⟨s - N, by ring⟩
  rw [hA, hB, hs', hW', show σ + N - N = σ by ring, show σ + N + W - N = σ + W by ring]
  simp only [T_add]
  ring

lemma case_id_d {N n s A B s' W W' : ℤ} (hA : A = s) (hB : B = s + W - N) (hs' : s' = s + n)
    (hW : W = W' + (N + n)) :
    (T (N + n) - 1 : XPoly) * (T B - T A) =
      (T N - 1) * T s' * (T W' - 1) + (T n - 1) * T s * (T W - 1) := by
  rw [hA, hB, hs', hW, show s + (W' + (N + n)) - N = s + W' + n by ring]
  simp only [T_add]
  ring

lemma T_one_sub_one_mul_geo_one (g : ℕ) : (T 1 - 1 : XPoly) * geo 1 g = T g - 1 := by
  rw [T_sub_one_mul_geo, one_mul]

lemma geo_one_eq_ivl (m : ℕ) : geo 1 m = ivl 0 m := by
  have h1 := T_one_sub_one_mul_geo_one m
  have h2 := T_one_sub_one_mul_ivl 0 m (by positivity)
  rw [T_zero] at h2
  exact mul_left_cancel₀ (T_sub_one_ne_zero one_ne_zero) (h1.trans h2.symm)

/-- `(x^N - 1)² - x^δ (x^n - 1)² = (x^M - 1)(x^δ - 1)` for `δ = N - n`, `M = N + n`. -/
lemma sq_identity (N n : ℤ) :
    ((T N : XPoly) - 1) ^ 2 - T (N - n) * (T n - 1) ^ 2 = (T (N + n) - 1) * (T (N - n) - 1) := by
  rw [show (T N : XPoly) = T (N - n) * T n by rw [← T_add]; exact T_congr (by ring),
    show (T (N + n) : XPoly) = T (N - n) * T n * T n by
      rw [← T_add, ← T_add]; exact T_congr (by ring)]
  ring

/-- Lemma 2 in cleared form: `(x - 1)(x^g - 1) Δ G(s, m) = x^s (x^(mM) - 1)(x^δ - 1)`. -/
lemma Delta_Gd {N n : ℤ} {g : ℕ} {a b : XPoly} (ha : (T (g : ℤ) - 1) * a = T N - 1)
    (hb : (T (g : ℤ) - 1) * b = T n - 1) (s : ℤ) (m : ℕ) :
    (T 1 - 1) * (T (g : ℤ) - 1) * ((a ^ 2 - T (N - n) * b ^ 2) * Gd g (N + n) s m) =
      T s * (T ((m : ℤ) * (N + n)) - 1) * (T (N - n) - 1) := by
  have hγ := T_one_sub_one_mul_geo_one g
  have hμ := T_sub_one_mul_geo (N + n) m
  rw [mul_comm (N + n)] at hμ
  have hI := sq_identity N n
  unfold Gd
  linear_combination
    ((T (g : ℤ) - 1) * (a ^ 2 - T (N - n) * b ^ 2) * T s * geo (N + n) m) * hγ +
    (((T (g : ℤ) - 1) * a + (T N - 1)) * T s * geo (N + n) m) * ha -
    (T (N - n) * ((T (g : ℤ) - 1) * b + (T n - 1)) * T s * geo (N + n) m) * hb +
    (T s * geo (N + n) m) * hI + ((T (N - n) - 1) * T s) * hμ

/-- Filling a row: from the cleared case identity, the new cofactor row is good. -/
lemma fill {N n : ℤ} {g : ℕ} {a b : XPoly} (hg : 1 ≤ g) (hM : 1 ≤ N + n)
    (ha : (T (g : ℤ) - 1) * a = T N - 1) (hb : (T (g : ℤ) - 1) * b = T n - 1)
    {s s' A B : ℤ} {m m' : ℕ} (hAB : A ≤ B)
    (h : (T (N + n) - 1 : XPoly) * (T B - T A) =
      (T N - 1) * T s' * (T ((m' : ℤ) * (N + n)) - 1) +
        (T n - 1) * T s * (T ((m : ℤ) * (N + n)) - 1)) :
    a * Gd g (N + n) s' m' + b * Gd g (N + n) s m = ivl A B := by
  have hγ := T_one_sub_one_mul_geo_one g
  have hμ := T_sub_one_mul_geo (N + n) m
  have hμ' := T_sub_one_mul_geo (N + n) m'
  rw [mul_comm (N + n)] at hμ hμ'
  have hX := T_one_sub_one_mul_ivl A B hAB
  have hne : (T 1 - 1 : XPoly) * (T (g : ℤ) - 1) * (T (N + n) - 1) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (T_sub_one_ne_zero one_ne_zero)
      (T_sub_one_ne_zero (by omega))) (T_sub_one_ne_zero (by omega))
  refine mul_left_cancel₀ hne ?_
  unfold Gd
  linear_combination
    ((T (g : ℤ) - 1) * (T (N + n) - 1) *
      (a * T s' * geo (N + n) m' + b * T s * geo (N + n) m)) * hγ +
    ((T (g : ℤ) - 1) * (T (N + n) - 1) * geo (N + n) m' * T s') * ha +
    ((T (g : ℤ) - 1) * (T (N + n) - 1) * geo (N + n) m * T s) * hb +
    ((T (g : ℤ) - 1) * (T N - 1) * T s') * hμ' +
    ((T (g : ℤ) - 1) * (T n - 1) * T s) * hμ -
    (T (g : ℤ) - 1) * h - ((T (g : ℤ) - 1) * (T (N + n) - 1)) * hX

/-- The transitions of Lemma 3 between consecutive good rows. -/
def Trans (N n s : ℤ) (m : ℕ) (A B C D s' : ℤ) (m' : ℕ) : Prop :=
  (m = 0 ∧ A = B ∧ C = D ∧ m' = 0) ∨
  (m = 0 ∧ B = A + N ∧ C = A + (N - n) ∧ D = A + N ∧ s' = A ∧ m' = 1) ∨
  (1 ≤ m ∧ A = s - N ∧ B = s + m * (N + n) ∧ C = s - n ∧ D = s + m * (N + n) ∧
      s' = s - N ∧ m' = m + 1) ∨
  (1 ≤ m ∧ A = s ∧ B = s + m * (N + n) ∧ C = s ∧ D = s + m * (N + n) ∧
      s' = s + n ∧ m' = m) ∨
  (1 ≤ m ∧ A = s - N ∧ B = s + m * (N + n) - N ∧ C = s - n ∧ D = s + m * (N + n) - n ∧
      s' = s - N ∧ m' = m) ∨
  (1 ≤ m ∧ A = s ∧ B = s + m * (N + n) - N ∧ C = s ∧ D = s + m * (N + n) - n ∧
      s' = s + n ∧ m' + 1 = m)

/-- **Row step** (Lemmas 2 and 3). -/
lemma row_step {N n : ℤ} {g : ℕ} {a b : XPoly} (hn : 1 ≤ n) (hδ : 1 ≤ N - n) (hg : 1 ≤ g)
    (ha : (T (g : ℤ) - 1) * a = T N - 1) (hb : (T (g : ℤ) - 1) * b = T n - 1)
    {s : ℤ} {m : ℕ} {V : XPoly} {A B C D : ℤ} (hAB : A ≤ B) (hCD : C ≤ D)
    (hK : ivl A B = V + b * Gd g (N + n) s m)
    (hL : a * ivl C D = a ^ 2 * Gd g (N + n) s m + T (N - n) * b * V) :
    ∃ (s' : ℤ) (m' : ℕ), V = a * Gd g (N + n) s' m' ∧ Trans N n s m A B C D s' m' := by
  have hβ : ((T N : XPoly) - 1) * (T D - T C) - T (N - n) * (T n - 1) * (T B - T A) =
      T s * (T ((m : ℤ) * (N + n)) - 1) * (T (N - n) - 1) := by
    rw [← Delta_Gd ha hb s m, ← T_one_sub_one_mul_ivl C D hCD,
      ← T_one_sub_one_mul_ivl A B hAB, ← ha, ← hb]
    linear_combination ((T 1 - 1) * (T (g : ℤ) - 1)) * hL -
      ((T 1 - 1) * (T (g : ℤ) - 1) * T (N - n) * b) * hK
  have hM : 1 ≤ N + n := by omega
  have hW : (m : ℤ) * (N + n) = 0 ∨ N + n ≤ (m : ℤ) * (N + n) := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · left; simp [h0]
    · right
      have h1 : (1 : ℤ) ≤ m := by exact_mod_cast h0
      have := mul_le_mul_of_nonneg_right h1 (by omega : (0 : ℤ) ≤ N + n)
      linarith
  have hVe : V = ivl A B - b * Gd g (N + n) s m := by rw [hK]; ring
  have hmM : ∀ k : ℕ, (k : ℤ) * (N + n) = 0 → k = 0 := by
    intro k hk
    rcases mul_eq_zero.1 hk with h | h
    · exact_mod_cast h
    · omega
  rcases rowPair hn rfl hδ rfl hW hAB hCD hβ with
    ⟨hW0, rfl, rfl⟩ | ⟨hW0, hB, hC, hD⟩ | ⟨hW1, hA, hB, hC, hD⟩ | ⟨hW1, hA, hB, hC, hD⟩ |
    ⟨hW1, hA, hB, hC, hD⟩ | ⟨hW1, hA, hB, hC, hD⟩
  · -- empty rows above an empty row
    have hm0 := hmM m hW0
    subst hm0
    refine ⟨0, 0, ?_, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
    rw [hVe, ivl_self]
    simp only [Gd_zero]
    ring
  · -- a fresh tile bottom above an empty row
    have hm0 := hmM m hW0
    subst hm0
    refine ⟨A, 1, ?_, Or.inr (Or.inl ⟨rfl, hB, hC, hD, rfl, rfl⟩)⟩
    rw [hVe, ← fill (s := s) (s' := A) (m := 0) (m' := 1) hg hM ha hb hAB
      (case_id_0 hB rfl (by simp) (by simp))]
    ring
  all_goals
    have h1m : 1 ≤ m := by
      by_contra hcon
      obtain rfl : m = 0 := by omega
      simp only [Nat.cast_zero, zero_mul] at hW1
      omega
  · -- (a)
    refine ⟨s - N, m + 1, ?_, Or.inr (Or.inr (Or.inl ⟨h1m, hA, hB, hC, hD, rfl, rfl⟩))⟩
    rw [hVe, ← fill (s := s) (s' := s - N) (m := m) (m' := m + 1) hg hM ha hb hAB
      (case_id_a hA hB rfl (by push_cast; ring))]
    ring
  · -- (b)
    refine ⟨s + n, m, ?_, Or.inr (Or.inr (Or.inr (Or.inl ⟨h1m, hA, hB, hC, hD, rfl, rfl⟩)))⟩
    rw [hVe, ← fill (s := s) (s' := s + n) (m := m) (m' := m) hg hM ha hb hAB
      (case_id_b hA hB rfl rfl)]
    ring
  · -- (c)
    refine ⟨s - N, m, ?_,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1m, hA, hB, hC, hD, rfl, rfl⟩))))⟩
    rw [hVe, ← fill (s := s) (s' := s - N) (m := m) (m' := m) hg hM ha hb hAB
      (case_id_c hA hB rfl rfl)]
    ring
  · -- (d)
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    refine ⟨s + n, m', ?_,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1m, hA, hB, hC, hD, rfl, rfl⟩))))⟩
    rw [hVe, ← fill (s := s) (s' := s + n) (m := m' + 1) (m' := m') hg hM ha hb hAB
      (case_id_d hA hB rfl (by push_cast; ring))]
    ring

/-- Good rows determine their parameters. -/
lemma Gd_inj {g : ℕ} {M : ℤ} (hg : 1 ≤ g) (hM : 1 ≤ M) {s s' : ℤ} {m m' : ℕ}
    (h : Gd g M s m = Gd g M s' m') : m = m' ∧ (m ≠ 0 → s = s') := by
  have hγ := T_one_sub_one_mul_geo_one g
  have hμ := T_sub_one_mul_geo M m
  have hμ' := T_sub_one_mul_geo M m'
  have hu : (T (g : ℤ) - 1 : XPoly) ≠ 0 := T_sub_one_ne_zero (by omega)
  have h2 : (T (g : ℤ) - 1 : XPoly) * (T (s + M * m) + T s') =
      (T (g : ℤ) - 1) * (T (s' + M * m') + T s) := by
    have := congrArg (fun f => (T 1 - 1) * (T M - 1) * f) h
    simp only [Gd] at this
    rw [T_add, T_add]
    linear_combination this - ((T M - 1) * T s * geo M m) * hγ +
      ((T M - 1) * T s' * geo M m') * hγ - ((T (g : ℤ) - 1) * T s) * hμ +
      ((T (g : ℤ) - 1) * T s') * hμ'
  rcases T_add_T_eq (mul_left_cancel₀ hu h2) with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · have h5 : M * (m : ℤ) = M * m' := by linarith
    have h6 := mul_left_cancel₀ (by omega : M ≠ 0) h5
    exact ⟨by exact_mod_cast h6, fun _ => h4.symm⟩
  · have hm : M * (m : ℤ) = 0 := by linarith
    have hm' : M * (m' : ℤ) = 0 := by linarith
    have e1 : (m : ℤ) = 0 := (mul_eq_zero.1 hm).resolve_left (by omega)
    have e2 : (m' : ℤ) = 0 := (mul_eq_zero.1 hm').resolve_left (by omega)
    have e1' : m = 0 := by exact_mod_cast e1
    exact ⟨by exact_mod_cast e1.trans e2.symm, fun h => absurd e1' h⟩

/-- One step of the induction of section 4, with its transition. -/
lemma good_step {N n t0 e1 : ℤ} {g : ℕ} {a b : XPoly} (hn : 1 ≤ n) (hδ : 1 ≤ N - n)
    (hg : 1 ≤ g) (ha : (T (g : ℤ) - 1) * a = T N - 1) (hb : (T (g : ℤ) - 1) * b = T n - 1)
    (ha0 : a ≠ 0) (Z : ℤ → XPoly) (AK BK AL BL : ℤ → ℤ) (hABK : ∀ j, AK j ≤ BK j)
    (hABL : ∀ j, AL j ≤ BL j)
    (hKZ : ∀ j, a * ivl (AK j) (BK j) = a * Z j + T t0 * b * Z (j - 1))
    (hLZ : ∀ j, a * ivl (AL j) (BL j) =
      T e1 * a * Z (j - 1) + T (e1 + (N - n) - t0) * b * Z j)
    (j : ℤ) {s : ℤ} {m : ℕ} (hY : T (-((j - 1) * t0)) * Z (j - 1) = a * Gd g (N + n) s m) :
    ∃ (s' : ℤ) (m' : ℕ), T (-(j * t0)) * Z j = a * Gd g (N + n) s' m' ∧
      Trans N n s m (AK j + -(j * t0)) (BK j + -(j * t0))
        (AL j + -(e1 + (j - 1) * t0)) (BL j + -(e1 + (j - 1) * t0)) s' m' := by
  have hT1 : (T (-(j * t0)) : XPoly) * T t0 * T ((j - 1) * t0) = 1 := by
    rw [← T_add, ← T_add]; exact T_eq_one (by ring)
  have hT2 : (T ((j - 1) * t0) : XPoly) * T (-((j - 1) * t0)) = 1 := by
    rw [← T_add]; exact T_eq_one (by ring)
  have hZ : Z (j - 1) = T ((j - 1) * t0) * (a * Gd g (N + n) s m) := by
    rw [← hY]; linear_combination (-(Z (j - 1))) * hT2
  have hK' : ivl (AK j + -(j * t0)) (BK j + -(j * t0)) =
      T (-(j * t0)) * Z j + b * Gd g (N + n) s m := by
    rw [← T_mul_ivl]
    refine mul_left_cancel₀ ha0 ?_
    linear_combination (T (-(j * t0))) * hKZ j +
      (T (-(j * t0)) * T t0 * b) * hZ + (a * b * Gd g (N + n) s m) * hT1
  have hT3 : (T (-(e1 + (j - 1) * t0)) : XPoly) * T e1 * T ((j - 1) * t0) = 1 := by
    rw [← T_add, ← T_add]; exact T_eq_one (by ring)
  have hT4 : (T (-(e1 + (j - 1) * t0)) : XPoly) * T (e1 + (N - n) - t0) =
      T (N - n) * T (-(j * t0)) := by
    rw [← T_add, ← T_add]; exact T_congr (by ring)
  have hL' : a * ivl (AL j + -(e1 + (j - 1) * t0)) (BL j + -(e1 + (j - 1) * t0)) =
      a ^ 2 * Gd g (N + n) s m + T (N - n) * b * (T (-(j * t0)) * Z j) := by
    rw [← T_mul_ivl]
    linear_combination (T (-(e1 + (j - 1) * t0))) * hLZ j +
      (T (-(e1 + (j - 1) * t0)) * T e1 * a) * hZ +
      (a ^ 2 * Gd g (N + n) s m) * hT3 + (b * Z j) * hT4
  exact row_step hn hδ hg ha hb (by linarith [hABK j]) (by linarith [hABL j]) hK' hL'

/-- **Induction of section 4**: every normalized cofactor row is good. -/
lemma all_good {N n t0 e1 : ℤ} {g : ℕ} {a b : XPoly} (hn : 1 ≤ n) (hδ : 1 ≤ N - n)
    (hg : 1 ≤ g) (ha : (T (g : ℤ) - 1) * a = T N - 1) (hb : (T (g : ℤ) - 1) * b = T n - 1)
    (ha0 : a ≠ 0) (Z : ℤ → XPoly) (AK BK AL BL : ℤ → ℤ) (hABK : ∀ j, AK j ≤ BK j)
    (hABL : ∀ j, AL j ≤ BL j)
    (hKZ : ∀ j, a * ivl (AK j) (BK j) = a * Z j + T t0 * b * Z (j - 1))
    (hLZ : ∀ j, a * ivl (AL j) (BL j) =
      T e1 * a * Z (j - 1) + T (e1 + (N - n) - t0) * b * Z j)
    (lo : ℤ) (hlo : ∀ j, j < lo → Z j = 0) :
    ∀ j, ∃ (s : ℤ) (m : ℕ), T (-(j * t0)) * Z j = a * Gd g (N + n) s m := by
  have base : ∀ j, j < lo → ∃ (s : ℤ) (m : ℕ), T (-(j * t0)) * Z j = a * Gd g (N + n) s m :=
    fun j hj => ⟨0, 0, by rw [hlo j hj, Gd_zero]; ring⟩
  have step : ∀ j, (∃ (s : ℤ) (m : ℕ), T (-((j - 1) * t0)) * Z (j - 1) = a * Gd g (N + n) s m) →
      ∃ (s : ℤ) (m : ℕ), T (-(j * t0)) * Z j = a * Gd g (N + n) s m := by
    rintro j ⟨s, m, hY⟩
    obtain ⟨s', m', hV, -⟩ :=
      good_step hn hδ hg ha hb ha0 Z AK BK AL BL hABK hABL hKZ hLZ j hY
    exact ⟨s', m', hV⟩
  have up : ∀ k : ℕ, ∃ (s : ℤ) (m : ℕ),
      T (-((lo - 1 + k) * t0)) * Z (lo - 1 + k) = a * Gd g (N + n) s m := by
    intro k
    induction k with
    | zero =>
      have e : lo - 1 + ((0 : ℕ) : ℤ) = lo - 1 := by simp
      rw [e]; exact base _ (by omega)
    | succ k ih =>
      apply step
      have e : lo - 1 + ((k + 1 : ℕ) : ℤ) - 1 = lo - 1 + k := by push_cast; ring
      rw [e]; exact ih
  intro j
  by_cases hj : j < lo
  · exact base j hj
  · have := up (j - lo + 1).toNat
    rwa [show lo - 1 + ((j - lo + 1).toNat : ℤ) = j by omega] at this

/-! Consequences of the transitions used in Proposition W1.5. -/

section TransFacts

variable {N n s A B C D s' : ℤ} {m m' : ℕ}

lemma Trans.empty (h : Trans N n s m A B C D s' m') (hm : m = 0) (hm' : m' = 0) : A = B := by
  unfold Trans at h; omega

lemma Trans.fresh (h : Trans N n s m A B C D s' m') (hm : m = 0) (hm' : m' ≠ 0) :
    m' = 1 ∧ B = A + N ∧ s' = A := by
  unfold Trans at h; omega

lemma Trans.last (h : Trans N n s m A B C D s' m') (hm : m ≠ 0) (hm' : m' = 0) :
    m = 1 ∧ A = s ∧ B = s + n := by
  unfold Trans at h
  subst hm'
  rcases h with h | h | h | h | h | h
  · omega
  · omega
  · omega
  · omega
  · omega
  · obtain rfl : m = 1 := by omega
    push_cast at h
    omega

lemma Trans.len_one (hn : 1 ≤ n) (h : Trans N n s m A B C D s' m') (hm' : m' = 1) :
    N ≤ B - A := by
  unfold Trans at h
  subst hm'
  rcases h with h | h | h | h | h | h
  · omega
  · omega
  · omega
  · obtain rfl : m = 1 := by omega
    push_cast at h
    omega
  · obtain rfl : m = 1 := by omega
    push_cast at h
    omega
  · obtain rfl : m = 2 := by omega
    push_cast at h
    omega

lemma Trans.nonempty (hn : 1 ≤ n) (hNn : n < N) (h : Trans N n s m A B C D s' m')
    (hm : m ≠ 0) : A < B := by
  unfold Trans at h
  have h1 : (1 : ℤ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm
  have hW : N + n ≤ (m : ℤ) * (N + n) := by
    have := mul_le_mul_of_nonneg_right h1 (by omega : (0 : ℤ) ≤ N + n)
    linarith
  rcases h with h | h | h | h | h | h <;> omega

end TransFacts

lemma Gd_eq_zero_iff {g : ℕ} {M s : ℤ} {m : ℕ} (hg : 1 ≤ g) : Gd g M s m = 0 ↔ m = 0 := by
  constructor
  · intro h
    have := congrArg ev1 h
    simp only [Gd, map_mul, ev1_T, ev1_geo, map_zero, one_mul] at this
    rcases mul_eq_zero.1 this with h1 | h1
    · omega
    · exact_mod_cast h1
  · rintro rfl; exact Gd_zero g M s

lemma T_mul_Gd (k : ℤ) (g : ℕ) (M s : ℤ) (m : ℕ) : T k * Gd g M s m = Gd g M (s + k) m := by
  simp only [Gd, T_add]; ring

lemma invert_Gd (g : ℕ) (M s : ℤ) (m : ℕ) :
    invert (Gd g M s m) = Gd g M (-s - (g - 1) - M * (m - 1)) m := by
  simp only [Gd, map_mul, invert_T, invert_geo]
  rw [show -s - ((g : ℤ) - 1) - M * ((m : ℤ) - 1) = -s + (-(1 * ((g : ℤ) - 1))) +
    (-(M * ((m : ℤ) - 1))) by ring, T_add, T_add]
  ring

end HomometricPlanarLatticeConvexSets
