/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HomometricPlanarLatticeConvexSets.Defs
public import HomometricPlanarLatticeConvexSets.Cor26Seq
public import HomometricPlanarLatticeConvexSets.Cor26Geom
public import HomometricPlanarLatticeConvexSets.Cor26Rows
public import HomometricPlanarLatticeConvexSets.Rows
public import Mathlib.Tactic.Linarith

set_option autoImplicit false

/-!
# AL12 Corollary 2.6, (i) ⇒ (ii)

Proves `cor26_shape_proof` with the exact hypotheses of `cor26_shape`:
for `k > l ≥ 0`, `T = T_{k,l}`, `0 ∈ S`, lattice-convex
`K = S ⊕ T` and `L = S ⊕ (-T)` with `L ∉ [K]`, we conclude `k = l + 1`,
`LatticeConvexWrt (tileLattice k l) S`, `EdgesParallelTo [w1 k, w2 l, w1 k + w2 l] S`,
and `¬ CentrallySymmetric S`.
-/

@[expose] public noncomputable section

namespace HomometricPlanarLatticeConvexSets

open Classical

/-- **AL12 Corollary 2.6, (i) ⇒ (ii)**, with exact hypotheses of `cor26_shape`. -/
theorem cor26_shape_proof (k l : ℕ) (hlk : l < k) (S K L : Finset Pt)
    (hS0 : (0 : Pt) ∈ S) (hK : LatticeConvex K) (hL : LatticeConvex L)
    (hKS : genFun K = genFun S * genFun (trapezoid k l))
    (hLS : genFun L = genFun S * refl (genFun (trapezoid k l)))
    (hnt : (¬ ∃ v : Pt, genFun L = mono v * genFun K) ∧
      ¬ ∃ v : Pt, genFun L = mono v * refl (genFun K)) :
    k = l + 1 ∧ LatticeConvexWrt (tileLattice k l) S ∧
      EdgesParallelTo [w1 k, w2 l, w1 k + w2 l] S ∧ ¬ CentrallySymmetric S := by
  obtain ⟨R⟩ := rows_lc hlk hS0 hK hL hKS hLS
  -- Dual sequence `c h = h - a h` satisfies the same `{0, 1}` step law as `b`, driven by `eR`.
  let c : ℤ → ℤ := fun h => h - R.a h
  have hc_step : ∀ h, R.H1 < h → h ≤ R.H2 → c h = c (h - 1) + if R.eR h then 0 else 1 := by
    intro h hh1 hh2
    have ha := R.ha_step h hh1 hh2
    simp only [c]
    split_ifs at ha ⊢ <;> omega
  -- Global bounds on `i` and `j` across `S`.
  have hS_bounds : ∀ i j : ℤ, lcPt k l i j ∈ S →
      R.a R.H1 ≤ i ∧ i ≤ R.b R.H2 ∧ R.H1 - R.b R.H1 ≤ j ∧ j ≤ R.H2 - R.a R.H2 := by
    intro i j hij
    obtain ⟨hh1, hh2, hai, hib⟩ := (R.hS_iff i j).mp hij
    have hmb1 := seq_mono R.hb_step le_rfl hh1 hh2
    have hmb2 := seq_mono R.hb_step hh1 hh2 le_rfl
    have hmc1 := seq_mono hc_step le_rfl hh1 hh2
    have hmc2 := seq_mono hc_step hh1 hh2 le_rfl
    simp only [c] at hmc1 hmc2
    omega
  -- Hexagon closure of `S` in lattice coordinates.
  have hhex : HexClosed k l S := by
    intro i0 j0 hi_lo hi_hi hj_lo hj_hi hd_lo hd_hi
    obtain ⟨i1, j1, hs1, h1⟩ := hi_lo
    obtain ⟨i2, j2, hs2, h2⟩ := hi_hi
    obtain ⟨i3, j3, hs3, h3⟩ := hj_lo
    obtain ⟨i4, j4, hs4, h4⟩ := hj_hi
    obtain ⟨i5, j5, hs5, h5⟩ := hd_lo
    obtain ⟨i6, j6, hs6, h6⟩ := hd_hi
    have hb1 := (hS_bounds i1 j1 hs1).1
    have hb2 := (hS_bounds i2 j2 hs2).2.1
    have hb3 := (hS_bounds i3 j3 hs3).2.2.1
    have hb4 := (hS_bounds i4 j4 hs4).2.2.2
    have ha1 := R.ha_H1
    have ha2 := R.ha_H2
    set h0 : ℤ := i0 + j0
    have hh01 : R.H1 ≤ h0 := by omega
    have hh02 : h0 ≤ R.H2 := by omega
    have hi0_le : i0 ≤ R.b h0 := by
      rcases seq_tri R.hb_step R.heL_110 R.heL_100 hh01 hh02 with htr | htr | htr
      · have hcon := seq_const R.hb_step hh01 hh02 le_rfl htr
        omega
      · have hlin := seq_lin R.hb_step le_rfl hh01 hh02 htr
        omega
      · obtain ⟨hh61, hh62, _, hi6b⟩ := (R.hS_iff i6 j6).mp hs6
        have hbd := htr (i6 + j6) hh61 hh62
        omega
    have ha0_le : R.a h0 ≤ i0 := by
      rcases seq_tri hc_step R.heR_110 R.heR_100 hh01 hh02 with htr | htr | htr
      · have hcon := seq_const hc_step hh01 hh02 le_rfl htr
        simp only [c] at hcon
        omega
      · have hlin := seq_lin hc_step le_rfl hh01 hh02 htr
        simp only [c] at hlin
        omega
      · obtain ⟨hh51, hh52, ha5i, _⟩ := (R.hS_iff i5 j5).mp hs5
        have hbd := htr (i5 + j5) hh51 hh52
        simp only [c] at hbd
        omega
    exact (R.hS_iff i0 j0).mpr ⟨hh01, hh02, ha0_le, hi0_le⟩
  -- `S` is not centrally symmetric (else `f_L = x^c f_K*`, contradicting `hnt.2`).
  have hnotCS : ¬ CentrallySymmetric S := by
    rintro ⟨c0, hc0⟩
    have hSrefl : genFun S = mono c0 * refl (genFun S) :=
      refl_genFun_of_centrallySymmetric hc0
    apply hnt.2
    refine ⟨c0, ?_⟩
    calc genFun L = genFun S * refl (genFun (trapezoid k l)) := hLS
      _ = (mono c0 * refl (genFun S)) * refl (genFun (trapezoid k l)) :=
            congrArg (· * refl (genFun (trapezoid k l))) hSrefl
      _ = mono c0 * (refl (genFun S) * refl (genFun (trapezoid k l))) := mul_assoc _ _ _
      _ = mono c0 * refl (genFun S * genFun (trapezoid k l)) :=
            congrArg (mono c0 * ·) (refl_mul _ _).symm
      _ = mono c0 * refl (genFun K) := congrArg (fun F => mono c0 * refl F) hKS.symm
  -- If `k ≥ l + 2`, then `S` is a full lattice box, hence centrally symmetric, contradiction.
  have hkl : k = l + 1 := by
    by_contra hne
    have hge : l + 2 ≤ k := by omega
    apply hnotCS
    set α1 : ℤ := R.a R.H1
    set α2 : ℤ := R.b R.H2
    set β1 : ℤ := R.H1 - R.b R.H1
    set β2 : ℤ := R.H2 - R.a R.H2
    have hbox : ∀ i j : ℤ, lcPt k l i j ∈ S ↔ α1 ≤ i ∧ i ≤ α2 ∧ β1 ≤ j ∧ j ≤ β2 := by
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
    refine ⟨lcPt k l (α1 + α2) (β1 + β2), fun p => ?_⟩
    have hfwd : ∀ q : Pt, q ∈ S → lcPt k l (α1 + α2) (β1 + β2) - q ∈ S := by
      intro q hq
      obtain ⟨i, j, rfl⟩ := (mem_tileLattice_iff k l q).mp (R.hS_sub (Finset.mem_coe.mpr hq))
      obtain ⟨hi1, hi2, hj1, hj2⟩ := (hbox i j).mp hq
      rw [lcPt_sub]
      exact (hbox _ _).mpr ⟨by omega, by omega, by omega, by omega⟩
    refine ⟨hfwd p, fun hcp => ?_⟩
    have hback := hfwd _ hcp
    rwa [sub_sub_cancel] at hback
  exact ⟨hkl, latticeConvexWrt_of_hexClosed R.hS_sub hhex,
    edgesParallelTo_of_hexClosed R.hS_sub hhex, hnotCS⟩

end HomometricPlanarLatticeConvexSets
