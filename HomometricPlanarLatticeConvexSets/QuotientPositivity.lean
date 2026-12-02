/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HomometricPlanarLatticeConvexSets.Defs
public import HomometricPlanarLatticeConvexSets.Support

set_option autoImplicit false

/-!
# Quotient positivity for width-one trapezoids (Theorem E)

Proofs of the quotient positivity statements `corner_quotient_is_set` and
`trapezoid_quotient_is_set` (Theorem E):

* Proposition D: under `f_K = H f_{T_{k,l}}` with `K` lattice-convex, the window
  sums of every row `H_j` of lengths `d = k - l` and `l + 1` are nonnegative
  (Lemma 3 with `u = (k, 1)` and `u = (k, 0)`, via the descent lemma);
* for `T_{1,0}` the first window is a single point, so `H ≥ 0` at once
  (Theorem B, Corollary A);
* Lemma 4 (row step): if row `j - 1` of `H` is nonnegative, so is row `j`;
* Theorem E: induction on rows gives `H ≥ 0`, and then `H ≤ 1`.

Throughout, `k = d + l` with `1 ≤ d`.
-/

@[expose] public noncomputable section

namespace HomometricPlanarLatticeConvexSets

open scoped BigOperators

/-! ### The standing hypotheses in row form -/

section Rows

variable {d l : ℕ} {K : Finset Pt} {H : LPoly}

/-- `K_j(i) = G_j(i) + B_{j-1}(i)` with `G_j = [k+1]_x H_j`. -/
theorem kappa_row (hH : genFun K = H * genFun (trapezoid (d + l) l)) (i j : ℤ) :
    (genFun K).coeff (i, j) = win (d + l + 1) (rowFn H j) i + win (l + 1) (rowFn H (j - 1)) i := by
  rw [hH, coeff_mul_trapezoid]

theorem kappa_le_one (i j : ℤ) : (genFun K).coeff (i, j) ≤ 1 := by
  rw [coeff_genFun_ite]
  split_ifs <;> norm_num

/-- A nonzero coefficient of `H` at `(i, j)` puts `(i, j)` in `K` (Lemma 1 with `t = 0`). -/
theorem kappa_eq_one_of_ne_zero (hK : LatticeConvex K)
    (hH : genFun K = H * genFun (trapezoid (d + l) l)) {i j : ℤ} (h : rowFn H j i ≠ 0) :
    (genFun K).coeff (i, j) = 1 := by
  have hmem := tile_mem hK hH (s := (i, j)) h (mem_trapezoid_row0 (l := l) (Nat.zero_le (d + l)))
  have e : (i, j) + (((0 : ℕ) : ℤ), (0 : ℤ)) = (i, j) := by simp
  rw [e] at hmem
  simp [coeff_genFun_ite, hmem]

/-- Lemma 2 at `u = (k, 1)`: `L(i, j) = G_{j-1}(i) + B_j(i - d) ≤ 1`. -/
theorem flip_k1_le_one (hH : genFun K = H * genFun (trapezoid (d + l) l)) (i j : ℤ) :
    win (d + l + 1) (rowFn H (j - 1)) i + win (l + 1) (rowFn H j) (i - d) ≤ 1 := by
  have h := flip_zero_one K _ H hH (((d + l : ℕ) : ℤ), 1) (i, j)
  rw [sum_flip_trapezoid] at h
  have e1 : i - ((d + l : ℕ) : ℤ) + ((d + l : ℕ) : ℤ) = i := by ring
  have e2 : j - 1 + 1 = j := by ring
  have e3 : i - ((d + l : ℕ) : ℤ) + (l : ℤ) = i - d := by push_cast; ring
  rw [e1, e2, e3] at h
  rcases h with h | h <;> omega

/-- Lemma 2 at `u = (k, 0)`: `L(i, j) = G_j(i) + B_{j+1}(i - d) ≤ 1`. -/
theorem flip_k0_le_one (hH : genFun K = H * genFun (trapezoid (d + l) l)) (i j : ℤ) :
    win (d + l + 1) (rowFn H j) i + win (l + 1) (rowFn H (j + 1)) (i - d) ≤ 1 := by
  have h := flip_zero_one K _ H hH (((d + l : ℕ) : ℤ), 0) (i, j)
  rw [sum_flip_trapezoid] at h
  have e1 : i - ((d + l : ℕ) : ℤ) + ((d + l : ℕ) : ℤ) = i := by ring
  have e3 : i - ((d + l : ℕ) : ℤ) + (l : ℤ) = i - d := by push_cast; ring
  rw [e1, e3, sub_zero] at h
  rcases h with h | h <;> omega

/-- **Proposition D, first window.** `D_j = [d]_x H_j ≥ 0`. -/
theorem win_d_nonneg (hK : LatticeConvex K) (hH : genFun K = H * genFun (trapezoid (d + l) l))
    (i j : ℤ) : 0 ≤ win d (rowFn H j) i := by
  obtain ⟨M, hM⟩ := exists_coeff_bound H
  have step : ∀ n : ℕ, win d (rowFn H (j - n)) (i - n * (l + 1)) < 0 →
      win d (rowFn H (j - (n + 1 : ℕ))) (i - (n + 1 : ℕ) * (l + 1)) ≤
        win d (rowFn H (j - n)) (i - n * (l + 1)) := by
    intro n hn
    obtain ⟨a, ha, hne⟩ := exists_ne_zero_of_win_ne_zero hn.ne
    have hmem := tile_mem hK hH (s := (i - n * (l + 1) - a, j - n)) hne
      (mem_trapezoid_row0 (l := l) (show a ≤ d + l by omega))
    have e : (i - n * (l + 1) - a, j - n) + ((a : ℤ), (0 : ℤ)) = (i - n * (l + 1), j - n) := by
      ext <;> simp
    rw [e] at hmem
    have hκ : (genFun K).coeff (i - n * (l + 1), j - n) = 1 := by simp [coeff_genFun_ite, hmem]
    rw [kappa_row hH, show d + l + 1 = d + (l + 1) by omega, win_add] at hκ
    have hL := flip_k1_le_one hH (i - n * (l + 1)) (j - n)
    rw [show d + l + 1 = (l + 1) + d by omega, win_add] at hL
    have e1 : j - ((n + 1 : ℕ) : ℤ) = j - n - 1 := by push_cast; ring
    have e2 : i - ((n + 1 : ℕ) : ℤ) * (l + 1) = i - n * (l + 1) - ((l + 1 : ℕ) : ℤ) := by
      push_cast; ring
    rw [e1, e2]
    linarith
  have zero : ∃ n : ℕ, win d (rowFn H (j - n)) (i - n * (l + 1)) = 0 := by
    refine ⟨(j + M + 1).toNat, win_eq_zero fun p _ _ => ?_⟩
    by_contra hp
    have : -M ≤ j - ((j + M + 1).toNat : ℤ) := (hM (p, _) hp).2.2.1
    omega
  have key := nonneg_of_descent (fun n : ℕ => win d (rowFn H (j - n)) (i - n * (l + 1))) step zero
  simpa using key

/-- **Proposition D, second window.** `B_j = [l+1]_x H_j ≥ 0`. -/
theorem win_l_nonneg (hK : LatticeConvex K)
    (hH : genFun K = H * genFun (trapezoid (d + l) l)) (i j : ℤ) :
    0 ≤ win (l + 1) (rowFn H j) i := by
  obtain ⟨M, hM⟩ := exists_coeff_bound H
  have step : ∀ n : ℕ, win (l + 1) (rowFn H (j + 2 * n)) (i - n * d) < 0 →
      win (l + 1) (rowFn H (j + 2 * (n + 1 : ℕ))) (i - (n + 1 : ℕ) * d) ≤
        win (l + 1) (rowFn H (j + 2 * n)) (i - n * d) := by
    intro n hn
    obtain ⟨a, ha, hne⟩ := exists_ne_zero_of_win_ne_zero hn.ne
    have hmem := tile_mem hK hH (s := (i - n * d - a, j + 2 * n)) hne
      (mem_trapezoid_row1 (k := d + l) (show a ≤ l by omega))
    have e : (i - n * d - a, j + 2 * n) + ((a : ℤ), (1 : ℤ)) = (i - n * d, j + 2 * n + 1) := by
      ext <;> simp
    rw [e] at hmem
    have hκ : (genFun K).coeff (i - n * d, j + 2 * n + 1) = 1 := by simp [coeff_genFun_ite, hmem]
    rw [kappa_row hH] at hκ
    have hL := flip_k0_le_one hH (i - n * d) (j + 2 * n + 1)
    have e1 : j + 2 * (n : ℤ) + 1 - 1 = j + 2 * n := by ring
    rw [e1] at hκ
    have e2 : j + 2 * ((n + 1 : ℕ) : ℤ) = j + 2 * n + 1 + 1 := by push_cast; ring
    have e3 : i - ((n + 1 : ℕ) : ℤ) * d = i - n * d - d := by push_cast; ring
    rw [e2, e3]
    linarith
  have zero : ∃ n : ℕ, win (l + 1) (rowFn H (j + 2 * n)) (i - n * d) = 0 := by
    refine ⟨(M - j + 1).toNat, win_eq_zero fun p _ _ => ?_⟩
    by_contra hp
    have : j + 2 * ((M - j + 1).toNat : ℤ) ≤ M := (hM (p, _) hp).2.2.2
    omega
  have key := nonneg_of_descent (fun n : ℕ => win (l + 1) (rowFn H (j + 2 * n)) (i - n * d))
    step zero
  simpa using key

/-- Once `H ≥ 0`, every coefficient is `0` or `1`: `H_j(i) ≤ G_j(i) ≤ K_j(i) ≤ 1`. -/
theorem coeff_zero_one_of_nonneg (hH : genFun K = H * genFun (trapezoid (d + l) l))
    (hnn : ∀ p, 0 ≤ H.coeff p) (p : Pt) : H.coeff p = 0 ∨ H.coeff p = 1 := by
  obtain ⟨i, j⟩ := p
  have hκ := kappa_row hH i j
  have h1 : rowFn H j i ≤ win (d + l + 1) (rowFn H j) i :=
    le_win (fun q _ _ => hnn _) (by omega) le_rfl
  have h2 : 0 ≤ win (l + 1) (rowFn H (j - 1)) i := win_nonneg fun q _ _ => hnn _
  have h3 := kappa_le_one (K := K) i j
  have h4 : 0 ≤ rowFn H j i := hnn (i, j)
  change rowFn H j i = 0 ∨ rowFn H j i = 1
  omega

end Rows

/-! ### `T_{1,0}`: the one-point window (Theorem B, Corollary A) -/

/-- **Corner quotient positivity** (Corollary A), with exactly the statement of
`corner_quotient_is_set`. -/
theorem corner_quotient_is_set_proof (K : Finset Pt) (hK : LatticeConvex K)
    (H : LPoly) (hH : genFun K = H * genFun (trapezoid 1 0)) :
    ∃ S : Finset Pt, H = genFun S := by
  have hH' : genFun K = H * genFun (trapezoid (1 + 0) 0) := hH
  have hnn : ∀ p, 0 ≤ H.coeff p := by
    rintro ⟨i, j⟩
    have h1 := win_d_nonneg (d := 1) (l := 0) hK hH' i j
    have h2 : win 1 (rowFn H j) i = rowFn H j i := by simp [win]
    rw [h2] at h1
    exact h1
  exact ⟨_, eq_genFun_support H (coeff_zero_one_of_nonneg hH' hnn)⟩

/-! ### Lemma 4 and Theorem E -/

/-- **Lemma 4 (row step)**, in one variable. `h` is row `j` and `g` row `j - 1`
of `H`, `κ` row `j` of `K`. If `g ≥ 0`, then `h ≥ 0`. -/
theorem row_step_nonneg (d l : ℕ) (hd : 1 ≤ d) (h g κ : ℤ → ℤ)
    (hlow : ∃ N : ℤ, ∀ i, i < N → h i = 0)
    (hD : ∀ i, 0 ≤ win d h i) (hB : ∀ i, 0 ≤ win (l + 1) h i)
    (hκ : ∀ i, κ i = win (d + l + 1) h i + win (l + 1) g i)
    (hκ1 : ∀ i, κ i ≤ 1) (hsh : ∀ i, h i ≠ 0 → κ i = 1) (hg : ∀ i, 0 ≤ g i) :
    ∀ i, 0 ≤ h i := by
  by_contra hneg
  have hex : ∃ i, h i < 0 := by
    by_contra hc
    exact hneg fun i => le_of_not_gt fun hi => hc ⟨i, hi⟩
  obtain ⟨N, hN⟩ := hlow
  have hbdd : ∃ b : ℤ, ∀ z : ℤ, h z < 0 → b ≤ z := ⟨N, fun z hz => by
    by_contra hc
    have := hN z (lt_of_not_ge hc)
    omega⟩
  obtain ⟨e, he, hemin⟩ := Int.exists_least_of_bdd hbdd hex
  have hbelow : ∀ p, p < e → 0 ≤ h p := fun p hp => le_of_not_gt fun hc => by
    have := hemin p hc
    omega
  have hBg : ∀ i, 0 ≤ win (l + 1) g i := fun i => win_nonneg fun p _ _ => hg p
  have hG : ∀ i, 0 ≤ win (d + l + 1) h i := fun i => by
    rw [show d + l + 1 = d + (l + 1) by omega, win_add]
    have := hD i
    have := hB (i - d)
    linarith
  have hG1 : ∀ i, win (d + l + 1) h i ≤ 1 := fun i => by
    have := hκ i
    have := hκ1 i
    have := hBg i
    linarith
  obtain ⟨c, rfl⟩ : ∃ c, d = c + 1 := ⟨d - 1, by omega⟩
  -- (1)-(4): `h e = -1`, and `h` vanishes on `(e - c - l - 3, e - c - 1]`.
  have hDe := hD e
  rw [win_succ'] at hDe
  have hGe1 : win (c + 1 + l + 1) h (e - 1) = win c h (e - 1) + win (l + 2) h (e - 1 - c) := by
    rw [show c + 1 + l + 1 = c + (l + 2) by omega, win_add]
  have hZpos : 0 ≤ win (l + 2) h (e - 1 - c) := win_nonneg fun p _ hp2 => hbelow p (by omega)
  have hGe1' := hG1 (e - 1)
  have he1 : h e = -1 := by omega
  have hGe1v : win (c + 1 + l + 1) h (e - 1) = 1 := by omega
  have hzero : ∀ p, e - 1 - c - ((l + 2 : ℕ) : ℤ) < p → p ≤ e - 1 - c → h p = 0 := by
    intro p hp1 hp2
    have h1 : h p ≤ win (l + 2) h (e - 1 - c) :=
      le_win (fun q _ hq2 => hbelow q (by omega)) hp1 hp2
    have h2 := hbelow p (by omega)
    omega
  -- (5): `G(e) = 0`.
  have hGe : win (c + 1 + l + 1) h e = 0 := by
    have a1 := win_succ' (c + 1 + l) h e
    have a2 := win_succ (c + 1 + l) h (e - 1)
    have a3 : h (e - 1 - ((c + 1 + l : ℕ) : ℤ)) = 0 := hzero _ (by omega) (by omega)
    omega
  -- (6)-(8): the row below has `g e = 1`.
  have hκe : κ e = 1 := hsh e (by omega)
  have hBe : win (l + 1) g e = 1 := by
    have := hκ e
    omega
  have hBe1 : win (l + 1) g (e - 1) = 0 := by
    have := hκ (e - 1)
    have := hκ1 (e - 1)
    have := hBg (e - 1)
    omega
  have hge : 1 ≤ g e := by
    have b1 := win_succ' l g e
    have b2 := win_succ l g (e - 1)
    have b3 := hg (e - 1 - l)
    have b4 : 0 ≤ win l g (e - 1) := win_nonneg fun p _ _ => hg p
    omega
  -- (9): `G` vanishes on `[e, e + l]`.
  have hGz : ∀ x, e ≤ x → x ≤ e + l → win (c + 1 + l + 1) h x = 0 := by
    intro x hx1 hx2
    have c1 : g e ≤ win (l + 1) g x := le_win (fun q _ _ => hg q) (by omega) hx1
    have := hκ x
    have := hκ1 x
    have := hG x
    omega
  -- (10): `h` vanishes on `(e, e + l]`.
  have hhz : ∀ x, e < x → x ≤ e + l → h x = 0 := by
    intro x hx1 hx2
    have a1 := win_succ' (c + 1 + l) h x
    have a2 := win_succ (c + 1 + l) h (x - 1)
    have a3 : h (x - 1 - ((c + 1 + l : ℕ) : ℤ)) = 0 := hzero _ (by omega) (by omega)
    have := hGz x (by omega) hx2
    have := hGz (x - 1) (by omega) (by omega)
    omega
  -- (11): `B(e + l) = h e = -1 < 0`.
  have hBl := win_succ l h (e + l)
  have hW0 : win l h (e + l) = 0 := win_eq_zero fun p hp1 hp2 => hhz p (by omega) hp2
  have hsub : e + (l : ℤ) - (l : ℤ) = e := by ring
  rw [hsub] at hBl
  have := hB (e + l)
  omega

/-- **Theorem E**, positivity: every coefficient of `H` is nonnegative. -/
theorem coeff_nonneg_trapezoid (d l : ℕ) (hd : 1 ≤ d) (K : Finset Pt) (hK : LatticeConvex K)
    (H : LPoly) (hH : genFun K = H * genFun (trapezoid (d + l) l)) (p : Pt) :
    0 ≤ H.coeff p := by
  obtain ⟨M, hM⟩ := exists_coeff_bound H
  have hlow : ∀ j : ℤ, ∃ N : ℤ, ∀ i, i < N → rowFn H j i = 0 := fun j =>
    ⟨-M, fun i hi => by
      by_contra hc
      have : -M ≤ i := (hM (i, j) hc).1
      omega⟩
  have hrows : ∀ n : ℕ, ∀ i, 0 ≤ rowFn H (-M - 1 + n) i := by
    intro n
    induction n with
    | zero =>
      intro i
      rcases eq_or_ne (rowFn H (-M - 1 + ((0 : ℕ) : ℤ)) i) 0 with h0 | hne
      · exact le_of_eq h0.symm
      · have : -M ≤ -M - 1 + ((0 : ℕ) : ℤ) := (hM (i, _) hne).2.2.1
        omega
    | succ n ih =>
      have e : -M - 1 + ((n + 1 : ℕ) : ℤ) - 1 = -M - 1 + n := by push_cast; ring
      exact row_step_nonneg d l hd (rowFn H (-M - 1 + (n + 1 : ℕ))) (rowFn H (-M - 1 + n))
        (fun i => (genFun K).coeff (i, -M - 1 + (n + 1 : ℕ))) (hlow _)
        (fun i => win_d_nonneg hK hH i _) (fun i => win_l_nonneg hK hH i _)
        (fun i => (kappa_row hH i _).trans (by rw [e]))
        (fun i => kappa_le_one i _) (fun i hi => kappa_eq_one_of_ne_zero hK hH hi) ih
  rcases p with ⟨i, j⟩
  by_cases hj : j < -M - 1
  · rcases eq_or_ne (H.coeff (i, j)) 0 with h0 | hne
    · exact le_of_eq h0.symm
    · have : -M ≤ j := (hM (i, j) hne).2.2.1
      omega
  · have h1 := hrows (j + M + 1).toNat i
    have e : -M - 1 + (((j + M + 1).toNat : ℕ) : ℤ) = j := by omega
    rw [e] at h1
    exact h1

/-- **Width-one quotient positivity** (Theorem E), with exactly the statement
of `trapezoid_quotient_is_set`. -/
theorem trapezoid_quotient_is_set_proof (k l : ℕ) (hlk : l < k) (K : Finset Pt)
    (hK : LatticeConvex K) (H : LPoly)
    (hH : genFun K = H * genFun (trapezoid k l)) :
    ∃ S : Finset Pt, H = genFun S := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + l := ⟨k - l, by omega⟩
  exact ⟨_, eq_genFun_support H (coeff_zero_one_of_nonneg hH
    (coeff_nonneg_trapezoid d l (by omega) K hK H hH))⟩

end HomometricPlanarLatticeConvexSets
