/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HomometricPlanarLatticeConvexSets.RowCore
public import HomometricPlanarLatticeConvexSets.Rows
public import HomometricPlanarLatticeConvexSets.RowFacts

set_option autoImplicit false

/-!
# The width-one factor theorem W1

`width_one_factor_proof` proves `width_one_factor` (Spec.lean) with exactly its hypotheses:
rows of the factorization (`Rows`), the sign `ε = 1` by the augmentation, the bottom-length
trichotomy (`n = N`: a translate; `n < N`: `core_rows`; `n > N`: `core_rows` for `(L, K)`), and
the two-variable form of the conclusion.
-/

@[expose] public noncomputable section

namespace HomometricPlanarLatticeConvexSets

open LaurentPolynomial

/-- The conclusion of `width_one_factor`. -/
def W1Concl (K L : Finset Pt) : Prop :=
  (∃ v : Pt, genFun L = mono v * genFun K) ∨
  (∃ v : Pt, genFun L = mono v * refl (genFun K)) ∨
  ∃ (n : ℕ) (S : Finset Pt) (a b : ℤ) (v : Pt), 1 ≤ n ∧
    ((genFun K = genFun S * genFun (twoRow a b (n + 1) n) ∧
        genFun L = mono v * (genFun S * refl (genFun (twoRow a b (n + 1) n)))) ∨
      (genFun K = genFun S * genFun (twoRow a b n (n + 1)) ∧
        genFun L = mono v * (genFun S * refl (genFun (twoRow a b n (n + 1))))))

/-- The two-variable polynomial with row `0` equal to `E0` and row `1` equal to `E1`. -/
def twoRowPoly (E0 E1 : XPoly) : LPoly := ofRows (fun j => if j = 0 then E0 else E1) {0, 1}

lemma row_twoRowPoly (E0 E1 : XPoly) (j : ℤ) :
    row (twoRowPoly E0 E1) j = if j = 0 then E0 else if j = 1 then E1 else 0 := by
  rw [twoRowPoly, row_ofRows]
  by_cases h0 : j = 0
  · simp [h0]
  · by_cases h1 : j = 1
    · simp [h1]
    · simp [h0, h1]

lemma twoRowPoly_row0 (E0 E1 : XPoly) : row (twoRowPoly E0 E1) 0 = E0 := by
  rw [row_twoRowPoly]; simp

lemma twoRowPoly_row1 (E0 E1 : XPoly) : row (twoRowPoly E0 E1) 1 = E1 := by
  rw [row_twoRowPoly]; simp

lemma twoRowPoly_rows (E0 E1 : XPoly) : ∀ j, j ≠ 0 → j ≠ 1 → row (twoRowPoly E0 E1) j = 0 := by
  intro j h0 h1
  rw [row_twoRowPoly]
  simp [h0, h1]

lemma row_ofRows_Icc {R : ℤ → XPoly} {lo hi : ℤ} (hR0 : ∀ j, (j < lo ∨ hi < j) → R j = 0)
    (j : ℤ) : row (ofRows R (Finset.Icc lo hi)) j = R j := by
  rw [row_ofRows]
  split_ifs with h
  · rfl
  · rw [Finset.mem_Icc] at h
    exact (hR0 j (by omega)).symm

/-- The row form of the factorization gives the two-variable one. -/
lemma factor_of_rows {K L : Finset Pt} {AK BK AL BL : ℤ → ℤ}
    (hKrow : ∀ j, row (genFun K) j = ivl (AK j) (BK j))
    (hLrow : ∀ j, row (genFun L) j = ivl (AL j) (BL j))
    {R : ℤ → XPoly} {E0 E1 : XPoly} {w1 c2 lo hi : ℤ}
    (hR0 : ∀ j, (j < lo ∨ hi < j) → R j = 0)
    (hK : ∀ j, ivl (AK j) (BK j) = R j * E0 + R (j - 1) * E1)
    (hL : ∀ j, ivl (AL j) (BL j) =
      T w1 * (R (j - c2) * invert E0 + R (j - c2 + 1) * invert E1)) :
    genFun K = ofRows R (Finset.Icc lo hi) * twoRowPoly E0 E1 ∧
      genFun L = mono (w1, c2) * (ofRows R (Finset.Icc lo hi) * refl (twoRowPoly E0 E1)) := by
  constructor
  · refine ext_row fun j => ?_
    rw [hKrow, row_mul_two _ _ (twoRowPoly_rows E0 E1), row_ofRows_Icc hR0,
      row_ofRows_Icc hR0, twoRowPoly_row0, twoRowPoly_row1]
    exact hK j
  · refine ext_row fun j => ?_
    rw [hLrow, row_mono_mul, row_mul_refl_two _ _ (twoRowPoly_rows E0 E1), row_ofRows_Icc hR0,
      row_ofRows_Icc hR0, twoRowPoly_row0, twoRowPoly_row1]
    exact hL j

lemma refl_ofRows_symm {R : ℤ → XPoly} {lo hi u1 : ℤ}
    (hR0 : ∀ j, (j < lo ∨ hi < j) → R j = 0)
    (hsym : ∀ t, invert (R t) = T u1 * R (lo + hi - t)) :
    refl (ofRows R (Finset.Icc lo hi)) = mono (u1, -(lo + hi)) * ofRows R (Finset.Icc lo hi) := by
  refine ext_row fun j => ?_
  rw [row_refl, row_mono_mul, row_ofRows_Icc hR0, row_ofRows_Icc hR0, hsym]
  show T u1 * R (lo + hi - -j) = T u1 * R (j - -(lo + hi))
  rw [show lo + hi - -j = j - -(lo + hi) by ring]

lemma ofRows_eq_genFun {R : ℤ → XPoly} {lo hi : ℤ} (hR0 : ∀ j, (j < lo ∨ hi < j) → R j = 0)
    (h01 : ∀ j k, (R j).coeff k = 0 ∨ (R j).coeff k = 1) :
    ∃ S : Finset Pt, ofRows R (Finset.Icc lo hi) = genFun S := by
  refine ⟨_, eq_genFun_of_coeff _ fun p => ?_⟩
  obtain ⟨i, j⟩ := p
  rw [← coeff_row, row_ofRows_Icc hR0]
  exact h01 j i

lemma twoRowPoly_eq_genFun (n : ℕ) (t0 : ℤ) :
    twoRowPoly (ivl 0 ((n : ℤ) + 1)) (ivl t0 (t0 + (n : ℤ))) =
      genFun (twoRow 0 t0 (n + 1) n) := by
  refine ext_row fun j => ?_
  rw [row_twoRowPoly, row_genFun_twoRow]
  simp only [Nat.cast_add, Nat.cast_one, zero_add]

/-- The shape alternatives of `core_rows` in two-variable form. -/
lemma shape_2d {R : ℤ → XPoly} {E0 E1 : XPoly} {lo hi : ℤ}
    (hR0 : ∀ j, (j < lo ∨ hi < j) → R j = 0)
    (h : (∃ (n' : ℕ) (t0 : ℤ), 1 ≤ n' ∧ E0 = ivl 0 ((n' : ℤ) + 1) ∧
          E1 = ivl t0 (t0 + (n' : ℤ)) ∧ ∀ j k, (R j).coeff k = 0 ∨ (R j).coeff k = 1) ∨
        ∃ u1 : ℤ, ∀ t, invert (R t) = T u1 * R (lo + hi - t)) :
    (∃ (n : ℕ) (t0 : ℤ) (S : Finset Pt), 1 ≤ n ∧
        twoRowPoly E0 E1 = genFun (twoRow 0 t0 (n + 1) n) ∧
        ofRows R (Finset.Icc lo hi) = genFun S) ∨
      ∃ u : Pt, refl (ofRows R (Finset.Icc lo hi)) = mono u * ofRows R (Finset.Icc lo hi) := by
  rcases h with ⟨n', t0, hn', hE0, hE1, h01⟩ | ⟨u1, hsym⟩
  · obtain ⟨S, hS⟩ := ofRows_eq_genFun hR0 h01
    exact Or.inl ⟨n', t0, S, hn', by rw [hE0, hE1, twoRowPoly_eq_genFun], hS⟩
  · exact Or.inr ⟨_, refl_ofRows_symm hR0 hsym⟩

/-- The conclusion from a factorization `f_K = F E`, `f_L = x^w F E*`. -/
lemma conclude {K L : Finset Pt} {FS E : LPoly} {w : Pt}
    (hK' : genFun K = FS * E) (hL' : genFun L = mono w * (FS * refl E))
    (hshape : (∃ (n : ℕ) (t0 : ℤ) (S : Finset Pt), 1 ≤ n ∧
        E = genFun (twoRow 0 t0 (n + 1) n) ∧ FS = genFun S) ∨
      ∃ u : Pt, refl FS = mono u * FS) : W1Concl K L := by
  unfold W1Concl
  rcases hshape with ⟨n, t0, S, hn, hE, hS⟩ | ⟨u, hu⟩
  · right; right
    refine ⟨n, S, 0, t0, w, hn, Or.inl ⟨?_, ?_⟩⟩
    · rw [hK', hE, hS]
    · rw [hL', hE, hS]
  · right; left
    refine ⟨w - u, ?_⟩
    rw [hL', hK', refl_mul, hu,
      show mono (w - u) * (mono u * FS * refl E) = mono (w - u) * mono u * (FS * refl E) by ring,
      ← mono_add, sub_add_cancel]

/-- The conclusion from a factorization `f_L = F E`, `f_K = x^w F E*` (the swapped roles). -/
lemma conclude_swap {K L : Finset Pt} {FS E : LPoly} {w : Pt}
    (hL' : genFun L = FS * E) (hK' : genFun K = mono w * (FS * refl E))
    (hshape : (∃ (n : ℕ) (t0 : ℤ) (S : Finset Pt), 1 ≤ n ∧
        E = genFun (twoRow 0 t0 (n + 1) n) ∧ FS = genFun S) ∨
      ∃ u : Pt, refl FS = mono u * FS) : W1Concl K L := by
  unfold W1Concl
  rcases hshape with ⟨n, t0, S, hn, hE, hS⟩ | ⟨u, hu⟩
  · right; right
    have hT := refl_genFun_twoRow 0 t0 (n + 1) n
    have hT1 := refl_genFun_twoRow (1 - t0 - (n : ℤ)) (1 - 0 - ((n + 1 : ℕ) : ℤ)) n (n + 1)
    rw [show 1 - (1 - 0 - ((n + 1 : ℕ) : ℤ)) - ((n + 1 : ℕ) : ℤ) = 0 by push_cast; ring,
      show 1 - (1 - t0 - (n : ℤ)) - (n : ℤ) = t0 by ring] at hT1
    refine ⟨n, S.image (· + (w + (0, -1))), 1 - t0 - (n : ℤ), 1 - 0 - ((n + 1 : ℕ) : ℤ),
      -(w + (0, -1)) - (0, -1), hn, Or.inr ⟨?_, ?_⟩⟩
    · rw [hK', hS, hE, hT, ← mono_mul_genFun, mono_add]
      ring
    · rw [hL', hS, hE, hT1, ← mono_mul_genFun,
        show mono (-(w + (0, -1)) - (0, -1)) * (mono (w + (0, -1)) * genFun S *
            (mono (0, -1) * genFun (twoRow 0 t0 (n + 1) n))) =
          mono (-(w + (0, -1)) - (0, -1)) * mono (w + (0, -1)) * mono (0, -1) *
            (genFun S * genFun (twoRow 0 t0 (n + 1) n)) by ring,
        ← mono_add, ← mono_add, show -(w + (0, -1)) - (0, -1) + (w + (0, -1)) + (0, -1) = 0 by abel,
        mono_zero, one_mul]
  · right; left
    refine ⟨w - u, ?_⟩
    rw [hK', refl_mul, refl_mul, refl_mono, refl_refl, hu, hL',
      show mono (w - u) * (mono (-w) * (mono u * FS * E)) =
        mono (w - u) * mono (-w) * mono u * (FS * E) by ring,
      ← mono_add, ← mono_add, show w - u + -w + u = 0 by abel, mono_zero, one_mul]

/-- **W1, the width-one factor theorem**, with exactly the
hypotheses of `width_one_factor`. -/
theorem width_one_factor_proof (K L : Finset Pt) (hK : LatticeConvex K)
    (hL : LatticeConvex L) (h₁ h₂ : LPoly) (c : Pt) (ε : ℤ)
    (hε : ε = 1 ∨ ε = -1) (hfK : genFun K = h₁ * h₂)
    (hfL : genFun L = ε • (mono c * (h₁ * refl h₂)))
    (hrow : ∀ p ∈ h₂.coeff.support, p.2 = 0 ∨ p.2 = 1)
    (hlo : ∃ p ∈ h₂.coeff.support, p.2 = 0)
    (hhi : ∃ p ∈ h₂.coeff.support, p.2 = 1) :
    (∃ v : Pt, genFun L = mono v * genFun K) ∨
    (∃ v : Pt, genFun L = mono v * refl (genFun K)) ∨
    ∃ (n : ℕ) (S : Finset Pt) (a b : ℤ) (v : Pt), 1 ≤ n ∧
      ((genFun K = genFun S * genFun (twoRow a b (n + 1) n) ∧
          genFun L = mono v * (genFun S * refl (genFun (twoRow a b (n + 1) n)))) ∨
        (genFun K = genFun S * genFun (twoRow a b n (n + 1)) ∧
          genFun L = mono v * (genFun S * refl (genFun (twoRow a b n (n + 1)))))) := by
  show W1Concl K L
  have hG : ∀ j, j ≠ 0 → j ≠ 1 → row h₂ j = 0 := row_eq_zero_of_rows h₂ hrow
  have hP : row h₂ 0 ≠ 0 := by
    obtain ⟨p, hp, hp2⟩ := hlo
    have := row_ne_zero_of_mem h₂ p hp
    rwa [hp2] at this
  have hQ : row h₂ 1 ≠ 0 := by
    obtain ⟨p, hp, hp2⟩ := hhi
    have := row_ne_zero_of_mem h₂ p hp
    rwa [hp2] at this
  have hh₂ : h₂ ≠ 0 := by
    rintro rfl
    exact hP (row_zero 0)
  by_cases hh₁ : h₁ = 0
  · exact Or.inl ⟨0, by rw [hfL, hfK, hh₁]; simp⟩
  have hK0 : genFun K ≠ 0 := by rw [hfK]; exact mul_ne_zero hh₁ hh₂
  -- the sign is `+1`, by the augmentation
  have hε1 : ε = 1 := by
    rcases hε with h | h
    · exact h
    · exfalso
      have hKc : 0 < K.card := by
        rw [Finset.card_pos, Finset.nonempty_iff_ne_empty]
        rintro rfl
        exact hK0 (by simp [genFun])
      have hfL' : genFun L = -(mono c * (h₁ * refl h₂)) := by rw [hfL, h]; simp
      have h1 := congrArg aug hfL'
      have h2 := congrArg aug hfK
      rw [aug_genFun, map_mul] at h2
      rw [aug_genFun, map_neg, map_mul, map_mul, aug_mono, aug_refl, one_mul, ← h2] at h1
      omega
  have hfL1 : genFun L = mono c * (h₁ * refl h₂) := by rw [hfL, hε1]; simp
  -- the rows
  obtain ⟨lo, hi, hlohi, hHlo, hHhi, hH0⟩ := exists_row_bounds h₁ hh₁
  obtain ⟨AK, BK, hABK, hKr⟩ := exists_row_fns K hK
  obtain ⟨AL, BL, hABL, hLr⟩ := exists_row_fns L hL
  have hKrow : ∀ j, row (genFun K) j = ivl (AK j) (BK j) :=
    fun j => row_genFun_ivl K _ _ j (hKr j)
  have hLrow : ∀ j, row (genFun L) j = ivl (AL j) (BL j) :=
    fun j => row_genFun_ivl L _ _ j (hLr j)
  have hK1 : ∀ j, row h₁ j * row h₂ 0 + row h₁ (j - 1) * row h₂ 1 = ivl (AK j) (BK j) := by
    intro j
    rw [← hKrow, hfK, row_mul_two _ _ hG]
  have hL1 : ∀ j, T c.1 * (row h₁ (j - c.2) * invert (row h₂ 0) +
      row h₁ (j - c.2 + 1) * invert (row h₂ 1)) = ivl (AL j) (BL j) := by
    intro j
    rw [← hLrow, hfL1, row_mono_mul, row_mul_refl_two _ _ hG]
  rcases lt_trichotomy (BL (lo - 1 + c.2) - AL (lo - 1 + c.2)) (BK lo - AK lo) with
    hlt | heq | hgt
  · -- `n < N`
    obtain ⟨R, E0, E1, w1, hR0, hKR, hLR, hsh⟩ := core_rows hlohi hHlo hHhi hH0 hP hQ hABK hABL
      hK1 hL1 hlt (fun j => left_convex K hK AK BK hKr j)
      (fun j => right_convex K hK AK BK hKr j) (fun j k => mid_long K hK AK BK hKr j k)
      (fun j j1 k => gap_row K hK AK BK hKr j j1 k)
    obtain ⟨hK', hL'⟩ := factor_of_rows hKrow hLrow hR0 hKR hLR
    exact conclude hK' hL' (shape_2d hR0 hsh)
  · -- `n = N`: `L` is a translate of `K`
    obtain ⟨v1, hv⟩ := core_rows_eq hHlo (fun j hj => hH0 j (Or.inl hj)) hP hQ hABK hABL hK1
      hL1 heq
    refine Or.inl ⟨(v1, c.2 - 1), ext_row fun j => ?_⟩
    rw [hLrow, row_mono_mul, hKrow]
    exact hv j
  · -- `n > N`: apply the core to `(L, K)`
    obtain ⟨H', hH'⟩ : ∃ H' : ℤ → XPoly, H' = fun j => T c.1 * row h₁ (j - c.2 + 1) :=
      ⟨_, rfl⟩
    have hH'' : ∀ j k, k = j - c.2 + 1 → H' j = T c.1 * row h₁ k := by
      intro j k hk
      rw [hH', hk]
    have hK2 : ∀ j, H' j * invert (row h₂ 1) + H' (j - 1) * invert (row h₂ 0) =
        ivl (AL j) (BL j) := by
      intro j
      rw [← hL1 j, hH'' j (j - c.2 + 1) rfl, hH'' (j - 1) (j - c.2) (by ring)]
      ring
    have hL2 : ∀ j, T (-c.1) * (H' (j - (2 - c.2)) * invert (invert (row h₂ 1)) +
        H' (j - (2 - c.2) + 1) * invert (invert (row h₂ 0))) = ivl (AK j) (BK j) := by
      intro j
      rw [← hK1 j, hH'' (j - (2 - c.2)) (j - 1) (by ring),
        hH'' (j - (2 - c.2) + 1) j (by ring), invert_invert, invert_invert]
      have hT : (T (-c.1) * T c.1 : XPoly) = 1 := by
        rw [← T_add]; exact T_eq_one (by ring)
      linear_combination (row h₁ (j - 1) * row h₂ 1 + row h₁ j * row h₂ 0) * hT
    have hH'0 : ∀ j, (j < lo + c.2 - 1 ∨ hi + c.2 - 1 < j) → H' j = 0 := by
      intro j hj
      rw [hH'' j _ rfl, hH0 (j - c.2 + 1) (by omega), mul_zero]
    have hH'lo : H' (lo + c.2 - 1) ≠ 0 := by
      rw [hH'' (lo + c.2 - 1) lo (by ring)]
      exact mul_ne_zero (T_ne_zero _) hHlo
    have hH'hi : H' (hi + c.2 - 1) ≠ 0 := by
      rw [hH'' (hi + c.2 - 1) hi (by ring)]
      exact mul_ne_zero (T_ne_zero _) hHhi
    obtain ⟨R, E0, E1, w1, hR0, hLR, hKR, hsh⟩ := core_rows (H := H')
      (P := invert (row h₂ 1)) (Q := invert (row h₂ 0)) (c1 := -c.1) (c2 := 2 - c.2)
      (lo := lo + c.2 - 1) (hi := hi + c.2 - 1) (by omega) hH'lo hH'hi hH'0
      (invert_ne_zero hQ) (invert_ne_zero hP) hABL hABK hK2 hL2
      (by
        rw [show lo + c.2 - 1 - 1 + (2 - c.2) = lo by ring,
          show lo + c.2 - 1 = lo - 1 + c.2 by ring]
        exact hgt)
      (fun j => left_convex L hL AL BL hLr j) (fun j => right_convex L hL AL BL hLr j)
      (fun j k => mid_long L hL AL BL hLr j k) (fun j j1 k => gap_row L hL AL BL hLr j j1 k)
    obtain ⟨hL', hK'⟩ := factor_of_rows hLrow hKrow hR0 hLR hKR
    exact conclude_swap hL' hK' (shape_2d hR0 hsh)

end HomometricPlanarLatticeConvexSets
