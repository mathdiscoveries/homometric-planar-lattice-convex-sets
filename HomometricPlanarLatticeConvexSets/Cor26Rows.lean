/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HomometricPlanarLatticeConvexSets.Defs
public import HomometricPlanarLatticeConvexSets.RowConvex
public import HomometricPlanarLatticeConvexSets.RowFacts
public import HomometricPlanarLatticeConvexSets.Cor26Tiles
public import HomometricPlanarLatticeConvexSets.Cor26Geom
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Row structure and lattice coordinates for AL12 Corollary 2.6

From `f_K = f_S f_{T_{k,l}}`, `f_L = f_S f_{T_{k,l}}*`, `0 ∈ S`, `l < k`, and
lattice convexity of `K` and `L`:

* Non-empty rows of `K` form the interval `[H1, H2 + 1]` (AL12 Lemma 4.4);
* Every row `S_h` of `S` is an arithmetic progression with step `D = k + l + 2`
  between `U h` and `V h` (`R0`);
* Consecutive row endpoints of `K` obey `R1` (including the empty-row jump
  AL12 Lemma 4.3);
* Row endpoints of `L` match `K` shifted by `k` and `d = k - l`;
* Discrete convexity of `K` and `L` forbids the `eL`/`eR` patterns `(1, 1, 0)`
  and `(1, 0, 0)` (and `(0, 1, 0)` when `k ≥ l + 2`);
* `rows_lc` packages `S ⊆ 𝕃` and the lattice-coordinate description `RowsLC`.
-/

@[expose] public noncomputable section

namespace HomometricPlanarLatticeConvexSets

open Classical

/-- Interface packaging the row-sequence description of `S` in lattice coordinates. -/
structure RowsLC (k l : ℕ) (S : Finset Pt) where
  H1 : ℤ
  H2 : ℤ
  hH : H1 ≤ H2
  a : ℤ → ℤ
  b : ℤ → ℤ
  eL : ℤ → Prop
  eR : ℤ → Prop
  hS_sub : (S : Set Pt) ⊆ tileLattice k l
  hS_iff : ∀ i j : ℤ,
    lcPt k l i j ∈ S ↔ H1 ≤ i + j ∧ i + j ≤ H2 ∧ a (i + j) ≤ i ∧ i ≤ b (i + j)
  ha_H1 : a H1 = b H1
  ha_H2 : a H2 = b H2
  hb_step : ∀ h, H1 < h → h ≤ H2 → b h = b (h - 1) + if eL h then 0 else 1
  ha_step : ∀ h, H1 < h → h ≤ H2 → a h = a (h - 1) + if eR h then 1 else 0
  heL_110 : ∀ h, H1 + 1 < h → h < H2 → ¬ (eL (h - 1) ∧ eL h ∧ ¬ eL (h + 1))
  heL_100 : ∀ h, H1 + 1 < h → h < H2 → ¬ (eL (h - 1) ∧ ¬ eL h ∧ ¬ eL (h + 1))
  heR_110 : ∀ h, H1 + 1 < h → h < H2 → ¬ (eR (h - 1) ∧ eR h ∧ ¬ eR (h + 1))
  heR_100 : ∀ h, H1 + 1 < h → h < H2 → ¬ (eR (h - 1) ∧ ¬ eR h ∧ ¬ eR (h + 1))
  heL_10 : l + 2 ≤ k → ∀ h, H1 < h → h < H2 → ¬ (eL h ∧ ¬ eL (h + 1))
  heR_10 : l + 2 ≤ k → ∀ h, H1 < h → h < H2 → ¬ (eR h ∧ ¬ eR (h + 1))

/-! ### Row predicates and tile-derived endpoints -/

private def rowEL (S : Finset Pt) (AK : ℤ → ℤ) (h : ℤ) : Prop :=
  (AK h, h - 1) ∈ S

private def rowER (l : ℕ) (S : Finset Pt) (BK : ℤ → ℤ) (h : ℤ) : Prop :=
  (BK h - 1 - (l : ℤ), h - 1) ∈ S

private def rowU (l : ℕ) (S : Finset Pt) (AK : ℤ → ℤ) (h : ℤ) : ℤ :=
  AK h + if rowEL S AK h then (l : ℤ) + 1 else 0

private def rowV (k l : ℕ) (S : Finset Pt) (BK : ℤ → ℤ) (h : ℤ) : ℤ :=
  BK h - (k : ℤ) - 1 - if rowER l S BK h then (l : ℤ) + 1 else 0

private lemma row_bounds_S {S : Finset Pt} (hS0 : (0 : Pt) ∈ S) :
    ∃ H1 H2 : ℤ, H1 ≤ 0 ∧ 0 ≤ H2 ∧ (∃ x, (x, H1) ∈ S) ∧ (∃ x, (x, H2) ∈ S) ∧
      ∀ x h, (x, h) ∈ S → H1 ≤ h ∧ h ≤ H2 := by
  have hne : (S.image Prod.snd).Nonempty := ⟨0, Finset.mem_image.mpr ⟨(0 : Pt), hS0, rfl⟩⟩
  let H1 := (S.image Prod.snd).min' hne
  let H2 := (S.image Prod.snd).max' hne
  have h0mem : (0 : ℤ) ∈ S.image Prod.snd := Finset.mem_image.mpr ⟨(0 : Pt), hS0, rfl⟩
  obtain ⟨⟨x1, y1⟩, h1mem, hy1⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne)
  obtain ⟨⟨x2, y2⟩, h2mem, hy2⟩ := Finset.mem_image.mp (Finset.max'_mem _ hne)
  dsimp at hy1 hy2
  subst hy1; subst hy2
  refine ⟨H1, H2, Finset.min'_le _ 0 h0mem, Finset.le_max' _ 0 h0mem,
    ⟨x1, h1mem⟩, ⟨x2, h2mem⟩, fun x h hx => ?_⟩
  have hm : h ∈ S.image Prod.snd := Finset.mem_image.mpr ⟨(x, h), hx, rfl⟩
  exact ⟨Finset.min'_le _ h hm, Finset.le_max' _ h hm⟩

private lemma K_nonempty_iff {k l : ℕ} (hlk : l < k) {S K : Finset Pt}
    (hK : LatticeConvex K) (hKS : genFun K = genFun S * genFun (trapezoid k l))
    {AK BK : ℤ → ℤ} (hKr : ∀ h x, (x, h) ∈ K ↔ AK h ≤ x ∧ x < BK h)
    {H1 H2 : ℤ} (hH1 : ∃ x, (x, H1) ∈ S) (hH2 : ∃ x, (x, H2) ∈ S)
    (hSbnd : ∀ x h, (x, h) ∈ S → H1 ≤ h ∧ h ≤ H2) :
    ∀ h, AK h < BK h ↔ H1 ≤ h ∧ h ≤ H2 + 1 := by
  intro h
  constructor
  · intro hne
    have hm : (AK h, h) ∈ K := (hKr h _).mpr ⟨le_rfl, hne⟩
    rcases tile_cover hKS hm with ⟨x, hx, _, _⟩ | ⟨x, hx, _, _⟩
    · have := hSbnd x h hx; omega
    · have := hSbnd x (h - 1) hx; omega
  · rintro ⟨h1, h2⟩
    obtain ⟨x1, hx1⟩ := hH1
    obtain ⟨x2, hx2⟩ := hH2
    by_cases heq1 : h = H1
    · subst heq1
      have hm := (hKr h x1).mp (by simpa using tile_mem0 hKS hx1 le_rfl (by omega))
      omega
    · by_cases heq2 : h = H2
      · subst heq2
        have hm := (hKr h x2).mp (by simpa using tile_mem0 hKS hx2 le_rfl (by omega))
        omega
      · by_cases heq3 : h = H2 + 1
        · subst heq3
          have hm := (hKr (H2 + 1) x2).mp (by simpa using tile_mem1 hKS hx2 le_rfl (by omega))
          omega
        · have hx1_0 : (x1, H1) ∈ K := by simpa using tile_mem0 hKS hx1 le_rfl (by omega)
          have hx1_1 : (x1 + 1, H1) ∈ K := tile_mem0 hKS hx1 (by omega) (by omega)
          have hx2_0 : (x2, H2) ∈ K := by simpa using tile_mem0 hKS hx2 le_rfl (by omega)
          have hx2_1 : (x2 + 1, H2) ∈ K := tile_mem0 hKS hx2 (by omega) (by omega)
          obtain ⟨z, hz⟩ := exists_mem_row_between hK (t := h) hx1_0 hx1_1 hx2_0 hx2_1
            (by omega) (by omega)
          have hm := (hKr h z).mp hz
          omega

private lemma R_owner_left {k l : ℕ} {S K : Finset Pt}
    (hKS : genFun K = genFun S * genFun (trapezoid k l))
    {AK BK : ℤ → ℤ} (hKr : ∀ h x, (x, h) ∈ K ↔ AK h ≤ x ∧ x < BK h)
    {h : ℤ} (hne : AK h < BK h) :
    (rowEL S AK h ∨ (AK h, h) ∈ S) ∧ ¬ (rowEL S AK h ∧ (AK h, h) ∈ S) := by
  constructor
  · have hm : (AK h, h) ∈ K := (hKr h _).mpr ⟨le_rfl, hne⟩
    rcases tile_cover hKS hm with ⟨x, hx, hx1, _⟩ | ⟨y, hy, hy1, _⟩
    · have hge := ((hKr h x).mp (by simpa using tile_mem0 hKS hx le_rfl (by omega))).1
      have : x = AK h := by omega
      right; rwa [← this]
    · have hge := ((hKr h y).mp (by simpa using tile_mem1 hKS hy le_rfl (by omega))).1
      have : y = AK h := by omega
      left; unfold rowEL; rwa [← this]
  · rintro ⟨h1, h2⟩
    have := tile_db hKS h2 h1
    omega

private lemma R_owner_right {k l : ℕ} {S K : Finset Pt}
    (hKS : genFun K = genFun S * genFun (trapezoid k l))
    {AK BK : ℤ → ℤ} (hKr : ∀ h x, (x, h) ∈ K ↔ AK h ≤ x ∧ x < BK h)
    {h : ℤ} (hne : AK h < BK h) :
    (rowER l S BK h ∨ (BK h - 1 - k, h) ∈ S) ∧ ¬ (rowER l S BK h ∧ (BK h - 1 - k, h) ∈ S) := by
  constructor
  · have hm : (BK h - 1, h) ∈ K := (hKr h _).mpr ⟨by omega, by omega⟩
    rcases tile_cover hKS hm with ⟨x, hx, _, hx2⟩ | ⟨y, hy, _, hy2⟩
    · have hlt := ((hKr h (x + k)).mp (tile_mem0 hKS hx (by omega) le_rfl)).2
      have : x = BK h - 1 - k := by omega
      right; rwa [← this]
    · have hlt := ((hKr h (y + l)).mp (by simpa using tile_mem1 hKS hy (by omega) le_rfl)).2
      have : y = BK h - 1 - l := by omega
      left; unfold rowER; rwa [← this]
  · rintro ⟨h1, h2⟩
    have := tile_db hKS h2 h1
    omega

private lemma R_min {k l : ℕ} (hlk : l < k) {S K : Finset Pt}
    (hKS : genFun K = genFun S * genFun (trapezoid k l))
    {AK BK : ℤ → ℤ} (hKr : ∀ h x, (x, h) ∈ K ↔ AK h ≤ x ∧ x < BK h)
    {h : ℤ} (hne : AK h < BK h) (hSn : ∃ x, (x, h) ∈ S) :
    (rowU l S AK h, h) ∈ S ∧ ∀ x, (x, h) ∈ S → rowU l S AK h ≤ x := by
  by_cases he : rowEL S AK h
  · have hU : rowU l S AK h = AK h + l + 1 := by unfold rowU; rw [ite_eq_left he]; ring
    rw [hU]
    have hle : ∀ x, (x, h) ∈ S → AK h + l + 1 ≤ x := by
      intro x hx
      have hge := ((hKr h x).mp (by simpa using tile_mem0 hKS hx le_rfl (by omega))).1
      have hdb := tile_db hKS hx he
      omega
    obtain ⟨x0, hx0⟩ := hSn
    have hx0ge := hle x0 hx0
    have hx0lt := ((hKr h x0).mp (by simpa using tile_mem0 hKS hx0 le_rfl (by omega))).2
    have hmem : (AK h + l + 1, h) ∈ K := (hKr h _).mpr ⟨by omega, by omega⟩
    exact ⟨alt_b hlk hKS he hmem, hle⟩
  · have hU : rowU l S AK h = AK h := by unfold rowU; rw [ite_eq_right he]; ring
    rw [hU]
    have hmemS : (AK h, h) ∈ S := (R_owner_left hKS hKr hne).1.resolve_left he
    refine ⟨hmemS, fun x hx => ?_⟩
    exact ((hKr h x).mp (by simpa using tile_mem0 hKS hx le_rfl (by omega))).1

private lemma R_max {k l : ℕ} (hlk : l < k) {S K : Finset Pt}
    (hKS : genFun K = genFun S * genFun (trapezoid k l))
    {AK BK : ℤ → ℤ} (hKr : ∀ h x, (x, h) ∈ K ↔ AK h ≤ x ∧ x < BK h)
    {h : ℤ} (hne : AK h < BK h) (hSn : ∃ x, (x, h) ∈ S) :
    (rowV k l S BK h, h) ∈ S ∧ ∀ x, (x, h) ∈ S → x ≤ rowV k l S BK h := by
  by_cases he : rowER l S BK h
  · have hV : rowV k l S BK h = (BK h - 1 - l) - k - 1 := by
      unfold rowV; rw [ite_eq_left he]; ring
    rw [hV]
    have hle : ∀ x, (x, h) ∈ S → x ≤ (BK h - 1 - l) - k - 1 := by
      intro x hx
      have hlt := ((hKr h x).mp (by simpa using tile_mem0 hKS hx le_rfl (by omega))).2
      have hdb := tile_db hKS hx he
      omega
    obtain ⟨x0, hx0⟩ := hSn
    have hx0le := hle x0 hx0
    have hx0ge := ((hKr h x0).mp (by simpa using tile_mem0 hKS hx0 le_rfl (by omega))).1
    have hmem : ((BK h - 1 - l) - 1, h) ∈ K := (hKr h _).mpr ⟨by omega, by omega⟩
    exact ⟨alt_d hlk hKS he hmem, hle⟩
  · have hV : rowV k l S BK h = BK h - 1 - k := by unfold rowV; rw [ite_eq_right he]; ring
    rw [hV]
    have hmemS : (BK h - 1 - k, h) ∈ S := (R_owner_right hKS hKr hne).1.resolve_left he
    refine ⟨hmemS, fun x hx => ?_⟩
    have hlt := ((hKr h (x + k)).mp (tile_mem0 hKS hx (by omega) le_rfl)).2
    omega

private lemma R_empty {k l : ℕ} (hlk : l < k) {S K : Finset Pt}
    (hKS : genFun K = genFun S * genFun (trapezoid k l))
    {AK BK : ℤ → ℤ} (hKr : ∀ h x, (x, h) ∈ K ↔ AK h ≤ x ∧ x < BK h)
    {h : ℤ} (hne : AK h < BK h) (hem : ∀ x, (x, h) ∉ S) :
    rowEL S AK h ∧ rowER l S BK h ∧ BK h = AK h + l + 1 := by
  have heL : rowEL S AK h := (R_owner_left hKS hKr hne).1.resolve_right (hem _)
  have heR : rowER l S BK h := (R_owner_right hKS hKr hne).1.resolve_right (hem _)
  have hge : AK h + l < BK h :=
    ((hKr h (AK h + l)).mp (by simpa using tile_mem1 hKS heL (by omega) le_rfl)).2
  have hle : BK h ≤ AK h + l + 1 := by
    by_contra hgt
    have hmem : (AK h + l + 1, h) ∈ K := (hKr h _).mpr ⟨by omega, by omega⟩
    exact hem _ (alt_b hlk hKS heL hmem)
  exact ⟨heL, heR, by omega⟩

private lemma R_next {k l : ℕ} (hlk : l < k) {S K : Finset Pt} (hK : LatticeConvex K)
    (hKS : genFun K = genFun S * genFun (trapezoid k l))
    {x x' h : ℤ} (hx : (x, h) ∈ S) (hx' : (x', h) ∈ S) (hlt : x < x') :
    (x + ((k : ℤ) + (l : ℤ) + 2), h) ∈ S ∧ x + ((k : ℤ) + (l : ℤ) + 2) ≤ x' := by
  have hdd := tile_dd hKS hx hx' hlt
  have h1 : (x, h) ∈ K := by simpa using tile_mem0 hKS hx le_rfl (by omega)
  have h2 : (x', h) ∈ K := by simpa using tile_mem0 hKS hx' le_rfl (by omega)
  have hm1 : (x + k + 1, h) ∈ K := mem_row_between hK h1 h2 (by omega) (by omega)
  have htop : (x + k + 1, h - 1) ∈ S := alt_a hlk hK hKS hx hm1
  have hdb := tile_db hKS hx' htop
  have hle : x + ((k : ℤ) + (l : ℤ) + 2) ≤ x' := by omega
  have hm2 : ((x + k + 1) + l + 1, h) ∈ K := mem_row_between hK h1 h2 (by omega) (by omega)
  have hbot : ((x + k + 1) + l + 1, h) ∈ S := alt_b hlk hKS htop hm2
  have heq : (x + k + 1) + l + 1 = x + ((k : ℤ) + (l : ℤ) + 2) := by ring
  rw [heq] at hbot
  exact ⟨hbot, hle⟩

private lemma R0 {k l : ℕ} (hlk : l < k) {S K : Finset Pt} (hK : LatticeConvex K)
    (hKS : genFun K = genFun S * genFun (trapezoid k l))
    {AK BK : ℤ → ℤ} (hKr : ∀ h x, (x, h) ∈ K ↔ AK h ≤ x ∧ x < BK h)
    {h : ℤ} (hne : AK h < BK h) :
    ∀ x, (x, h) ∈ S ↔
      rowU l S AK h ≤ x ∧ x ≤ rowV k l S BK h ∧
        ((k : ℤ) + (l : ℤ) + 2) ∣ (x - rowU l S AK h) := by
  set D : ℤ := (k : ℤ) + (l : ℤ) + 2
  by_cases hSn : ∃ x, (x, h) ∈ S
  · obtain ⟨hUmem, hUle⟩ := R_min hlk hKS hKr hne hSn
    obtain ⟨hVmem, hVge⟩ := R_max hlk hKS hKr hne hSn
    intro x
    constructor
    · intro hx
      refine ⟨hUle x hx, hVge x hx, ?_⟩
      -- Strong induction on `(x - y).toNat` for `(y, h) ∈ S`, `y ≤ x`.
      suffices ∀ n : ℕ, ∀ y : ℤ, (y, h) ∈ S → y ≤ x → (x - y).toNat ≤ n → D ∣ (x - y) by
        exact this (x - rowU l S AK h).toNat (rowU l S AK h) hUmem (hUle x hx) le_rfl
      intro n
      induction n with
      | zero =>
        intro y _ hle hto
        have : x - y = 0 := by omega
        rw [this]
        exact dvd_zero D
      | succ n ih =>
        intro y hy hle hto
        rcases eq_or_lt_of_le hle with rfl | hlt
        · rw [sub_self]; exact dvd_zero D
        · obtain ⟨hyD, hyDle⟩ := R_next hlk hK hKS hy hx hlt
          have hdvd := ih (y + D) hyD hyDle (by omega)
          have hdecomp : x - y = (x - (y + D)) + D := by ring
          rw [hdecomp]
          exact dvd_add hdvd (dvd_refl D)
    · rintro ⟨h1, h2, m, hm⟩
      have hm0 : 0 ≤ m := by nlinarith
      have hreach : ∀ n : ℕ, rowU l S AK h + D * n ≤ rowV k l S BK h →
          (rowU l S AK h + D * n, h) ∈ S := by
        intro n
        induction n with
        | zero => intro _; simpa using hUmem
        | succ n ih =>
          intro hle
          have hDpos : 0 < D := by omega
          have hDstep : D * ((n + 1 : ℕ) : ℤ) = D * (n : ℤ) + D := by push_cast; ring
          have hprev := ih (by omega)
          have hlt : rowU l S AK h + D * n < rowV k l S BK h := by omega
          have hnxt := (R_next hlk hK hKS hprev hVmem hlt).1
          have heq : rowU l S AK h + D * (n : ℤ) + ((k : ℤ) + (l : ℤ) + 2) =
              rowU l S AK h + D * ((n + 1 : ℕ) : ℤ) := by
            simp only [D]; push_cast; ring
          rwa [heq] at hnxt
      have hm_eq : (m.toNat : ℤ) = m := by omega
      have hx_eq : x = rowU l S AK h + D * (m.toNat : ℤ) := by rw [hm_eq]; omega
      rw [hx_eq]
      exact hreach m.toNat (by rw [hm_eq]; omega)
  · have hem : ∀ x, (x, h) ∉ S := fun x hx => hSn ⟨x, hx⟩
    obtain ⟨heL, heR, hBK⟩ := R_empty hlk hKS hKr hne hem
    have hU : rowU l S AK h = AK h + l + 1 := by unfold rowU; rw [ite_eq_left heL]; ring
    have hV : rowV k l S BK h = AK h - k - 1 := by unfold rowV; rw [ite_eq_left heR, hBK]; ring
    intro x
    constructor
    · intro hx; exact absurd hx (hem x)
    · rintro ⟨h1, h2, _⟩; omega

private lemma R1_step {k l : ℕ} (hlk : l < k) {S K : Finset Pt} (hK : LatticeConvex K)
    (hKS : genFun K = genFun S * genFun (trapezoid k l))
    {AK BK : ℤ → ℤ} (hKr : ∀ h x, (x, h) ∈ K ↔ AK h ≤ x ∧ x < BK h)
    {H1 H2 : ℤ} (hH1 : ∃ x, (x, H1) ∈ S) (hH2 : ∃ x, (x, H2) ∈ S)
    (hK_ne : ∀ h, AK h < BK h ↔ H1 ≤ h ∧ h ≤ H2 + 1)
    {h : ℤ} (hh1 : H1 ≤ h) (hh2 : h ≤ H2) :
    AK (h + 1) = AK h + (if rowEL S AK h then (l : ℤ) + 1 else 0) -
        (if rowEL S AK (h + 1) then 0 else (k : ℤ) + 1) ∧
      BK (h + 1) = BK h + (if rowER l S BK h then 0 else (l : ℤ) + 1) -
        (if rowER l S BK (h + 1) then (k : ℤ) + 1 else 0) := by
  have hneh : AK h < BK h := (hK_ne h).mpr ⟨hh1, by omega⟩
  have hneh1 : AK (h + 1) < BK (h + 1) := (hK_ne (h + 1)).mpr ⟨by omega, by omega⟩
  by_cases hSn : ∃ x, (x, h) ∈ S
  · obtain ⟨hUmem, hUle⟩ := R_min hlk hKS hKr hneh hSn
    obtain ⟨hVmem, hVge⟩ := R_max hlk hKS hKr hneh hSn
    have hAK_eq : AK (h + 1) = rowU l S AK h - if rowEL S AK (h + 1) then 0 else (k : ℤ) + 1 := by
      have hUinK : (rowU l S AK h, h + 1) ∈ K := by
        simpa using tile_mem1 hKS hUmem le_rfl (by omega)
      have hAKleU : AK (h + 1) ≤ rowU l S AK h := ((hKr (h + 1) _).mp hUinK).1
      have hUltBK : rowU l S AK h < BK (h + 1) := ((hKr (h + 1) _).mp hUinK).2
      by_cases he1 : rowEL S AK (h + 1)
      · rw [ite_eq_left he1, sub_zero]
        have hmemS : (AK (h + 1), h) ∈ S := by
          unfold rowEL at he1; simpa using he1
        have := hUle _ hmemS
        omega
      · rw [ite_eq_right he1]
        have hmemS : (AK (h + 1), h + 1) ∈ S := (R_owner_left hKS hKr hneh1).1.resolve_left he1
        have hdb := tile_db hKS hmemS (by simpa using hUmem)
        have hAKle : AK (h + 1) ≤ rowU l S AK h - k - 1 := by omega
        have hm1 : (rowU l S AK h - 1, h + 1) ∈ K := (hKr (h + 1) _).mpr ⟨by omega, by omega⟩
        have hbot : (rowU l S AK h - k - 1, h + 1) ∈ S :=
          alt_d hlk hKS (by simpa using hUmem) hm1
        have hge : rowU l S AK h - k - 1 ≤ AK (h + 1) := by
          by_contra hlt
          have hm2 : ((rowU l S AK h - k - 1) - 1, h + 1) ∈ K :=
            (hKr (h + 1) _).mpr ⟨by omega, by omega⟩
          have htop := alt_c hlk hK hKS hbot hm2
          have htop' : ((rowU l S AK h - k - 1) - l - 1, h) ∈ S := by simpa using htop
          have := hUle _ htop'
          omega
        omega
    have hBK_eq : BK (h + 1) =
        rowV k l S BK h + l + 1 + if rowER l S BK (h + 1) then 0 else (k : ℤ) + 1 := by
      have hVinK : (rowV k l S BK h + l, h + 1) ∈ K := tile_mem1 hKS hVmem (by omega) le_rfl
      have hVleBK : rowV k l S BK h + l + 1 ≤ BK (h + 1) := by
        have := ((hKr (h + 1) _).mp hVinK).2; omega
      have hAKleV : AK (h + 1) ≤ rowV k l S BK h + l := ((hKr (h + 1) _).mp hVinK).1
      by_cases he1 : rowER l S BK (h + 1)
      · rw [ite_eq_left he1, add_zero]
        have hmemS : (BK (h + 1) - 1 - l, h) ∈ S := by
          unfold rowER at he1; simpa using he1
        have := hVge _ hmemS
        omega
      · rw [ite_eq_right he1]
        have hmemS : (BK (h + 1) - 1 - k, h + 1) ∈ S :=
          (R_owner_right hKS hKr hneh1).1.resolve_left he1
        have hdb := tile_db hKS hmemS (by simpa using hVmem)
        have hge : rowV k l S BK h + l + 1 + (k + 1) ≤ BK (h + 1) := by omega
        have hm1 : (rowV k l S BK h + l + 1, h + 1) ∈ K :=
          (hKr (h + 1) _).mpr ⟨by omega, by omega⟩
        have hbot : (rowV k l S BK h + l + 1, h + 1) ∈ S :=
          alt_b hlk hKS (by simpa using hVmem) hm1
        have hle : BK (h + 1) ≤ rowV k l S BK h + l + 1 + (k + 1) := by
          by_contra hgt
          have hm2 : ((rowV k l S BK h + l + 1) + k + 1, h + 1) ∈ K :=
            (hKr (h + 1) _).mpr ⟨by omega, by omega⟩
          have htop := alt_a hlk hK hKS hbot hm2
          have htop' : ((rowV k l S BK h + l + 1) + k + 1, h) ∈ S := by simpa using htop
          have := hVge _ htop'
          omega
        omega
    constructor
    · unfold rowU at hAK_eq; omega
    · unfold rowV at hBK_eq
      split_ifs at hBK_eq ⊢ <;> omega
  · -- Empty row `S_h = ∅` (AL12 Lemma 4.3).
    have hem : ∀ x, (x, h) ∉ S := fun x hx => hSn ⟨x, hx⟩
    have hh1_lt : H1 < h := by
      by_contra hle
      have heq : h = H1 := by omega
      subst heq
      obtain ⟨x, hx⟩ := hH1
      exact hem x hx
    have hh2_lt : h < H2 := by
      by_contra hle
      have heq : h = H2 := by omega
      subst heq
      obtain ⟨x, hx⟩ := hH2
      exact hem x hx
    have hneh_prev : AK (h - 1) < BK (h - 1) := (hK_ne (h - 1)).mpr ⟨by omega, by omega⟩
    obtain ⟨heL, heR, hBKh⟩ := R_empty hlk hKS hKr hneh hem
    have hy : (AK h, h - 1) ∈ S := heL
    have hy_lo : AK (h - 1) ≤ AK h :=
      ((hKr (h - 1) (AK h)).mp (by simpa using tile_mem0 hKS hy le_rfl (by omega))).1
    have hy_hi : AK h + k < BK (h - 1) :=
      ((hKr (h - 1) (AK h + k)).mp (tile_mem0 hKS hy (by omega) le_rfl)).2
    have hneL1 : ¬ rowEL S AK (h + 1) := by
      intro h'; unfold rowEL at h'; exact hem _ (by simpa using h')
    have hneR1 : ¬ rowER l S BK (h + 1) := by
      intro h'; unfold rowER at h'; exact hem _ (by simpa using h')
    have hz : (AK (h + 1), h + 1) ∈ S := (R_owner_left hKS hKr hneh1).1.resolve_left hneL1
    have hz_hi : AK (h + 1) + k < BK (h + 1) :=
      ((hKr (h + 1) (AK (h + 1) + k)).mp (tile_mem0 hKS hz (by omega) le_rfl)).2
    have hBKh1 : BK (h + 1) = AK (h + 1) + k + 1 := by
      by_contra hne
      have hgt : AK (h + 1) + k + 1 < BK (h + 1) := by omega
      have hmem : (AK (h + 1) + k + 1, h + 1) ∈ K := (hKr (h + 1) _).mpr ⟨by omega, hgt⟩
      have htop := alt_a hlk hK hKS hz hmem
      exact hem _ (by simpa using htop)
    have hmid := mid_long K hK AK BK hKr h ((k : ℤ) + 1) (by omega) (by omega) (by omega)
    have hkl : (k : ℤ) = (l : ℤ) + 1 := by omega
    have hlc := left_convex K hK AK BK hKr h hneh_prev hneh hneh1
    have hrc := right_convex K hK AK BK hKr h hneh_prev hneh hneh1
    rw [ite_eq_left heL, ite_eq_right hneL1, ite_eq_left heR, ite_eq_right hneR1]
    constructor <;> omega

private lemma L_row_eq {k l : ℕ} (hlk : l < k) {S K L : Finset Pt}
    (hKS : genFun K = genFun S * genFun (trapezoid k l))
    (hLS : genFun L = genFun S * refl (genFun (trapezoid k l)))
    {AK BK AL BL : ℤ → ℤ}
    (hKr : ∀ h x, (x, h) ∈ K ↔ AK h ≤ x ∧ x < BK h)
    (hLr : ∀ h x, (x, h) ∈ L ↔ AL h ≤ x ∧ x < BL h)
    {h : ℤ} (hne : AK (h + 1) < BK (h + 1)) :
    AL h < BL h ∧
      AL h = AK (h + 1) - (k : ℤ) + (if rowEL S AK (h + 1) then 0 else (k : ℤ) - (l : ℤ)) ∧
      BL h = BK (h + 1) - (k : ℤ) + (if rowER l S BK (h + 1) then (k : ℤ) - (l : ℤ) else 0) := by
  have hLne : AL h < BL h := by
    have hm : (AK (h + 1), h + 1) ∈ K := (hKr (h + 1) _).mpr ⟨le_rfl, hne⟩
    rcases tile_cover hKS hm with ⟨x, hx, _, _⟩ | ⟨x, hx, _, _⟩
    · have hL : (x, h) ∈ L := by
        have := tileL_mem1 hLS hx le_rfl (by omega)
        simpa using this
      have := (hLr h x).mp hL; omega
    · have hx' : (x, h) ∈ S := by simpa using hx
      have hL : (x, h) ∈ L := by simpa using tileL_mem0 hLS hx' le_rfl (by omega)
      have := (hLr h x).mp hL; omega
  have hALin : (AL h, h) ∈ L := (hLr h _).mpr ⟨le_rfl, hLne⟩
  have hBLin : (BL h - 1, h) ∈ L := (hLr h _).mpr ⟨by omega, by omega⟩
  have hAL_eq :
      AL h = AK (h + 1) - (k : ℤ) + if rowEL S AK (h + 1) then 0 else (k : ℤ) - (l : ℤ) := by
    by_cases he : rowEL S AK (h + 1)
    · rw [ite_eq_left he, add_zero]
      have hs : (AK (h + 1), h) ∈ S := by unfold rowEL at he; simpa using he
      have hle : AL h ≤ AK (h + 1) - k :=
        ((hLr h _).mp (tileL_mem0 hLS hs (by omega) le_rfl)).1
      have hge : AK (h + 1) - k ≤ AL h := by
        rcases tileL_cover hLS hALin with ⟨x, hx, hx1, _⟩ | ⟨y, hy, hy1, _⟩
        · have hxK := ((hKr (h + 1) x).mp (by simpa using tile_mem1 hKS hx le_rfl (by omega))).1
          omega
        · have hyK := ((hKr (h + 1) y).mp (by simpa using tile_mem0 hKS hy le_rfl (by omega))).1
          have hdb := tile_db hKS hy (by simpa using hs)
          omega
      omega
    · rw [ite_eq_right he]
      have hs : (AK (h + 1), h + 1) ∈ S := (R_owner_left hKS hKr hne).1.resolve_left he
      have hle : AL h ≤ AK (h + 1) - l := by
        have hm := tileL_mem1 hLS hs (by omega) le_rfl
        have hm' : (AK (h + 1) - l, h) ∈ L := by simpa using hm
        exact ((hLr h _).mp hm').1
      have hge : AK (h + 1) - l ≤ AL h := by
        rcases tileL_cover hLS hALin with ⟨x, hx, hx1, _⟩ | ⟨y, hy, hy1, _⟩
        · have hxK := ((hKr (h + 1) x).mp (by simpa using tile_mem1 hKS hx le_rfl (by omega))).1
          have hdb := tile_db hKS hs (by simpa using hx)
          omega
        · have hyK := ((hKr (h + 1) y).mp (by simpa using tile_mem0 hKS hy le_rfl (by omega))).1
          omega
      omega
  have hBL_eq :
      BL h = BK (h + 1) - (k : ℤ) + if rowER l S BK (h + 1) then (k : ℤ) - (l : ℤ) else 0 := by
    by_cases he : rowER l S BK (h + 1)
    · rw [ite_eq_left he]
      have hs : (BK (h + 1) - 1 - l, h) ∈ S := by unfold rowER at he; simpa using he
      have hge : BK (h + 1) - 1 - l < BL h :=
        ((hLr h _).mp (by simpa using tileL_mem0 hLS hs le_rfl (by omega))).2
      have hle : BL h - 1 ≤ BK (h + 1) - 1 - l := by
        rcases tileL_cover hLS hBLin with ⟨x, hx, _, hx2⟩ | ⟨y, hy, _, hy2⟩
        · have hxK := ((hKr (h + 1) (x + l)).mp (tile_mem1 hKS hx (by omega) le_rfl)).2
          omega
        · have hyK := ((hKr (h + 1) (y + k)).mp (tile_mem0 hKS hy (by omega) le_rfl)).2
          omega
      omega
    · rw [ite_eq_right he, add_zero]
      have hs : (BK (h + 1) - 1 - k, h + 1) ∈ S := (R_owner_right hKS hKr hne).1.resolve_left he
      have hge : BK (h + 1) - 1 - k < BL h := by
        have hm := tileL_mem1 hLS hs le_rfl (by omega)
        have hm' : (BK (h + 1) - 1 - k, h) ∈ L := by simpa using hm
        exact ((hLr h _).mp hm').2
      have hle : BL h - 1 ≤ BK (h + 1) - 1 - k := by
        rcases tileL_cover hLS hBLin with ⟨x, hx, _, hx2⟩ | ⟨y, hy, _, hy2⟩
        · have hxK := ((hKr (h + 1) x).mp (by simpa using tile_mem1 hKS hx le_rfl (by omega))).2
          have hdb := tile_db hKS hs (by simpa using hx)
          omega
        · have hyK := ((hKr (h + 1) (y + k)).mp (tile_mem0 hKS hy (by omega) le_rfl)).2
          omega
      omega
  exact ⟨hLne, hAL_eq, hBL_eq⟩

/-- Main row-extraction theorem: packages `S ⊆ 𝕃` and the row-sequence invariants in `RowsLC`. -/
theorem rows_lc {k l : ℕ} (hlk : l < k) {S K L : Finset Pt}
    (hS0 : (0 : Pt) ∈ S) (hK : LatticeConvex K) (hL : LatticeConvex L)
    (hKS : genFun K = genFun S * genFun (trapezoid k l))
    (hLS : genFun L = genFun S * refl (genFun (trapezoid k l))) :
    Nonempty (RowsLC k l S) := by
  obtain ⟨AK, BK, _, hKr⟩ := exists_row_fns K hK
  obtain ⟨AL, BL, _, hLr⟩ := exists_row_fns L hL
  obtain ⟨H1, H2, hH10, h0H2, hH1, hH2, hSbnd⟩ := row_bounds_S hS0
  have hK_ne := K_nonempty_iff hlk hK hKS hKr hH1 hH2 hSbnd
  set D : ℤ := (k : ℤ) + (l : ℤ) + 2
  have hDpos : 0 < D := by omega
  -- Step recurrences for `U` and `V` from `R1_step`.
  have hUV_step : ∀ h, H1 ≤ h → h ≤ H2 →
      ((l : ℤ) + 1) * (h + 1) - rowU l S AK (h + 1) =
        (((l : ℤ) + 1) * h - rowU l S AK h) + (if rowEL S AK (h + 1) then 0 else D) ∧
      ((l : ℤ) + 1) * (h + 1) - rowV k l S BK (h + 1) =
        (((l : ℤ) + 1) * h - rowV k l S BK h) + (if rowER l S BK (h + 1) then D else 0) := by
    intro h hh1 hh2
    obtain ⟨hA, hB⟩ := R1_step hlk hK hKS hKr hH1 hH2 hK_ne hh1 hh2
    have hlh : ((l : ℤ) + 1) * (h + 1) = ((l : ℤ) + 1) * h + ((l : ℤ) + 1) := by ring
    have hD_def : D = (k : ℤ) + (l : ℤ) + 2 := rfl
    unfold rowU rowV
    split_ifs at hA hB ⊢ <;> constructor <;> omega
  -- Base divisibility at `h = 0` from `(0, 0) ∈ S`.
  have hne0 : AK 0 < BK 0 := (hK_ne 0).mpr ⟨hH10, by omega⟩
  have h0U : D ∣ (((l : ℤ) + 1) * 0 - rowU l S AK 0) := by
    have h := (R0 hlk hK hKS hKr hne0 0).mp hS0
    simpa [D] using h.2.2
  have h0V : D ∣ (((l : ℤ) + 1) * 0 - rowV k l S BK 0) := by
    have hVmem := (R_max hlk hKS hKr hne0 ⟨0, hS0⟩).1
    have h := (R0 hlk hK hKS hKr hne0 (rowV k l S BK 0)).mp hVmem
    have hsub : ((l : ℤ) + 1) * 0 - rowV k l S BK 0 =
        (((l : ℤ) + 1) * 0 - rowU l S AK 0) - (rowV k l S BK 0 - rowU l S AK 0) := by ring
    rw [hsub]
    exact dvd_sub h0U h.2.2
  -- Propagate divisibility up and down from `0` across `[H1, H2]`.
  have hdvd_up : ∀ n : ℕ, (n : ℤ) ≤ H2 →
      D ∣ (((l : ℤ) + 1) * n - rowU l S AK n) ∧ D ∣ (((l : ℤ) + 1) * n - rowV k l S BK n) := by
    intro n
    induction n with
    | zero => intro _; exact ⟨by simpa using h0U, by simpa using h0V⟩
    | succ n ih =>
      intro hle
      obtain ⟨hu, hv⟩ := ih (by omega)
      obtain ⟨hsu, hsv⟩ := hUV_step n (by omega) (by omega)
      have hcast : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
      rw [hcast, hsu, hsv]
      constructor
      · refine dvd_add hu ?_; split_ifs <;> simp
      · refine dvd_add hv ?_; split_ifs <;> simp
  have hdvd_dn : ∀ n : ℕ, H1 ≤ -(n : ℤ) →
      D ∣ (((l : ℤ) + 1) * (-(n : ℤ)) - rowU l S AK (-(n : ℤ))) ∧
      D ∣ (((l : ℤ) + 1) * (-(n : ℤ)) - rowV k l S BK (-(n : ℤ))) := by
    intro n
    induction n with
    | zero => intro _; exact ⟨by simpa using h0U, by simpa using h0V⟩
    | succ n ih =>
      intro hle
      obtain ⟨hu, hv⟩ := ih (by omega)
      obtain ⟨hsu, hsv⟩ := hUV_step (-((n + 1 : ℕ) : ℤ)) hle (by omega)
      have hcast : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by omega
      rw [hcast] at hsu hsv
      constructor
      · have heq : ((l : ℤ) + 1) * (-((n + 1 : ℕ) : ℤ)) - rowU l S AK (-((n + 1 : ℕ) : ℤ)) =
            (((l : ℤ) + 1) * (-(n : ℤ)) - rowU l S AK (-(n : ℤ))) -
              (if rowEL S AK (-(n : ℤ)) then 0 else D) := by omega
        rw [heq]; refine dvd_sub hu ?_; split_ifs <;> simp
      · have heq : ((l : ℤ) + 1) * (-((n + 1 : ℕ) : ℤ)) - rowV k l S BK (-((n + 1 : ℕ) : ℤ)) =
            (((l : ℤ) + 1) * (-(n : ℤ)) - rowV k l S BK (-(n : ℤ))) -
              (if rowER l S BK (-(n : ℤ)) then D else 0) := by omega
        rw [heq]; refine dvd_sub hv ?_; split_ifs <;> simp
  have hdvd_all : ∀ h, H1 ≤ h → h ≤ H2 →
      D ∣ (((l : ℤ) + 1) * h - rowU l S AK h) ∧ D ∣ (((l : ℤ) + 1) * h - rowV k l S BK h) := by
    intro h hh1 hh2
    rcases le_total 0 h with h0 | h0
    · have := hdvd_up h.toNat (by omega)
      have heq : (h.toNat : ℤ) = h := by omega
      rwa [heq] at this
    · have := hdvd_dn (-h).toNat (by omega)
      have heq : -((-h).toNat : ℤ) = h := by omega
      rwa [heq] at this
  let b : ℤ → ℤ := fun h => (((l : ℤ) + 1) * h - rowU l S AK h) / D
  let a : ℤ → ℤ := fun h => (((l : ℤ) + 1) * h - rowV k l S BK h) / D
  have hDb : ∀ h, H1 ≤ h → h ≤ H2 → D * b h = ((l : ℤ) + 1) * h - rowU l S AK h :=
    fun h hh1 hh2 => Int.mul_ediv_cancel' (hdvd_all h hh1 hh2).1
  have hDa : ∀ h, H1 ≤ h → h ≤ H2 → D * a h = ((l : ℤ) + 1) * h - rowV k l S BK h :=
    fun h hh1 hh2 => Int.mul_ediv_cancel' (hdvd_all h hh1 hh2).2
  -- Boundary rows `H1` and `H2` are single points of `S`.
  have hUV_H1 : rowU l S AK H1 = rowV k l S BK H1 := by
    have hne1 : AK H1 < BK H1 := (hK_ne H1).mpr ⟨le_rfl, by omega⟩
    obtain ⟨hUmem, hUle⟩ := R_min hlk hKS hKr hne1 hH1
    obtain ⟨hVmem, _⟩ := R_max hlk hKS hKr hne1 hH1
    have hle : rowU l S AK H1 ≤ rowV k l S BK H1 := hUle _ hVmem
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact heq
    · have hdd := tile_dd hKS hUmem hVmem hlt
      have hm1 : (rowU l S AK H1, H1) ∈ K := by simpa using tile_mem0 hKS hUmem le_rfl (by omega)
      have hm2 : (rowV k l S BK H1, H1) ∈ K := by simpa using tile_mem0 hKS hVmem le_rfl (by omega)
      have hmid : (rowU l S AK H1 + k + 1, H1) ∈ K := mem_row_between hK hm1 hm2 (by omega) (by omega)
      have htop := alt_a hlk hK hKS hUmem hmid
      have := hSbnd _ _ htop
      omega
  have hUV_H2 : rowU l S AK H2 = rowV k l S BK H2 := by
    have hne2 : AK H2 < BK H2 := (hK_ne H2).mpr ⟨by omega, by omega⟩
    obtain ⟨hUmem, hUle⟩ := R_min hlk hKS hKr hne2 hH2
    obtain ⟨hVmem, _⟩ := R_max hlk hKS hKr hne2 hH2
    have hle : rowU l S AK H2 ≤ rowV k l S BK H2 := hUle _ hVmem
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact heq
    · have hdd := tile_dd hKS hUmem hVmem hlt
      have hm1 : (rowU l S AK H2, H2 + 1) ∈ K := by
        simpa using tile_mem1 hKS hUmem le_rfl (by omega)
      have hm2 : (rowV k l S BK H2, H2 + 1) ∈ K := by
        simpa using tile_mem1 hKS hVmem le_rfl (by omega)
      have hmid : (rowU l S AK H2 + l + 1, H2 + 1) ∈ K :=
        mem_row_between hK hm1 hm2 (by omega) (by omega)
      have hbot := alt_b hlk hKS (by simpa using hUmem) hmid
      have := hSbnd _ _ hbot
      omega
  -- Forbidden patterns from discrete convexity of `K` at `r` and `L` at `r - 1` (`H1 < r ≤ H2`).
  have hconv_K : ∀ r, H1 < r → r ≤ H2 →
      ((l : ℤ) + 1) * ((if rowEL S AK r then 1 else 0) - (if rowEL S AK (r - 1) then 1 else 0)) +
        ((k : ℤ) + 1) * ((if rowEL S AK (r + 1) then 1 else 0) - (if rowEL S AK r then 1 else 0)) ≥ -1 ∧
      ((l : ℤ) + 1) * ((if rowER l S BK r then 1 else 0) - (if rowER l S BK (r - 1) then 1 else 0)) +
        ((k : ℤ) + 1) * ((if rowER l S BK (r + 1) then 1 else 0) - (if rowER l S BK r then 1 else 0)) ≥ -1 := by
    intro r hr1 hr2
    have h1 := (hK_ne (r - 1)).mpr ⟨by omega, by omega⟩
    have h2 := (hK_ne r).mpr ⟨by omega, by omega⟩
    have h3 := (hK_ne (r + 1)).mpr ⟨by omega, by omega⟩
    have hlc := left_convex K hK AK BK hKr r h1 h2 h3
    have hrc := right_convex K hK AK BK hKr r h1 h2 h3
    obtain ⟨hA1, hB1⟩ := R1_step hlk hK hKS hKr hH1 hH2 hK_ne (h := r - 1) (by omega) (by omega)
    obtain ⟨hA2, hB2⟩ := R1_step hlk hK hKS hKr hH1 hH2 hK_ne (h := r) (by omega) hr2
    have hsub : r - 1 + 1 = r := by ring
    rw [hsub] at hA1 hB1
    constructor
    · split_ifs at hA1 hA2 ⊢ <;> omega
    · split_ifs at hB1 hB2 ⊢ <;> omega
  have hconv_L : ∀ r, H1 < r → r ≤ H2 →
      ((k : ℤ) + 1) * ((if rowEL S AK r then 1 else 0) - (if rowEL S AK (r - 1) then 1 else 0)) +
        ((l : ℤ) + 1) * ((if rowEL S AK (r + 1) then 1 else 0) - (if rowEL S AK r then 1 else 0)) ≥ -1 ∧
      ((k : ℤ) + 1) * ((if rowER l S BK r then 1 else 0) - (if rowER l S BK (r - 1) then 1 else 0)) +
        ((l : ℤ) + 1) * ((if rowER l S BK (r + 1) then 1 else 0) - (if rowER l S BK r then 1 else 0)) ≥ -1 := by
    intro r hr1 hr2
    obtain ⟨hL1, hAL1, hBL1⟩ := L_row_eq hlk hKS hLS hKr hLr (h := r - 2)
      ((hK_ne (r - 2 + 1)).mpr ⟨by omega, by omega⟩)
    obtain ⟨hL2, hAL2, hBL2⟩ := L_row_eq hlk hKS hLS hKr hLr (h := r - 1)
      ((hK_ne (r - 1 + 1)).mpr ⟨by omega, by omega⟩)
    obtain ⟨hL3, hAL3, hBL3⟩ := L_row_eq hlk hKS hLS hKr hLr (h := r)
      ((hK_ne (r + 1)).mpr ⟨by omega, by omega⟩)
    have he1 : r - 1 - 1 = r - 2 := by ring
    have he2 : r - 1 + 1 = r := by ring
    have he3 : r - 2 + 1 = r - 1 := by ring
    have hlc := left_convex L hL AL BL hLr (r - 1)
      (by rwa [he1]) hL2 (by rwa [he2])
    have hrc := right_convex L hL AL BL hLr (r - 1)
      (by rwa [he1]) hL2 (by rwa [he2])
    rw [he1, he2] at hlc hrc
    rw [he3] at hAL1 hBL1
    rw [he2] at hAL2 hBL2
    obtain ⟨hA1, hB1⟩ := R1_step hlk hK hKS hKr hH1 hH2 hK_ne (h := r - 1) (by omega) (by omega)
    obtain ⟨hA2, hB2⟩ := R1_step hlk hK hKS hKr hH1 hH2 hK_ne (h := r) (by omega) hr2
    rw [he2] at hA1 hB1
    constructor
    · split_ifs at hA1 hA2 hAL1 hAL2 hAL3 ⊢ <;> omega
    · split_ifs at hB1 hB2 hBL1 hBL2 hBL3 ⊢ <;> omega
  refine ⟨{
    H1 := H1
    H2 := H2
    hH := by omega
    a := a
    b := b
    eL := rowEL S AK
    eR := rowER l S BK
    hS_sub := ?_
    hS_iff := ?_
    ha_H1 := by simp only [a, b, hUV_H1]
    ha_H2 := by simp only [a, b, hUV_H2]
    hb_step := ?_
    ha_step := ?_
    heL_110 := ?_
    heL_100 := ?_
    heR_110 := ?_
    heR_100 := ?_
    heL_10 := ?_
    heR_10 := ?_
  }⟩
  · -- `S ⊆ tileLattice k l`
    rintro ⟨x, h⟩ hx
    have hx' : (x, h) ∈ S := Finset.mem_coe.mp hx
    obtain ⟨hh1, hh2⟩ := hSbnd x h hx'
    have hneh : AK h < BK h := (hK_ne h).mpr ⟨hh1, by omega⟩
    have hd1 : D ∣ (x - rowU l S AK h) := ((R0 hlk hK hKS hKr hneh x).mp hx').2.2
    have hd2 : D ∣ (((l : ℤ) + 1) * h - rowU l S AK h) := (hdvd_all h hh1 hh2).1
    have hd3 : D ∣ (((l : ℤ) + 1) * h - x) := by
      have heq : ((l : ℤ) + 1) * h - x = (((l : ℤ) + 1) * h - rowU l S AK h) - (x - rowU l S AK h) := by
        ring
      rw [heq]
      exact dvd_sub hd2 hd1
    obtain ⟨i, hi⟩ := hd3
    refine ⟨i, h - i, ?_⟩
    change (x, h) = lcPt k l i (h - i)
    rw [lcPt_eq]
    ext
    · dsimp
      have : x = ((l : ℤ) + 1) * h - D * i := by omega
      rw [this]
      simp only [D]
      ring
    · dsimp; ring
  · -- `lcPt k l i j ∈ S ↔ H1 ≤ i + j ∧ i + j ≤ H2 ∧ a (i + j) ≤ i ∧ i ≤ b (i + j)`
    intro i j
    set h := i + j
    have hpt : lcPt k l i j = (((l : ℤ) + 1) * h - D * i, h) := by
      rw [lcPt_eq]
      ext <;> dsimp [h, D] <;> ring
    rw [hpt]
    constructor
    · intro hmem
      obtain ⟨hh1, hh2⟩ := hSbnd _ _ hmem
      have hneh : AK h < BK h := (hK_ne h).mpr ⟨hh1, by omega⟩
      have hR := (R0 hlk hK hKS hKr hneh _).mp hmem
      have h1 := hDb h hh1 hh2
      have h2 := hDa h hh1 hh2
      refine ⟨hh1, hh2, ?_, ?_⟩
      · by_contra hlt; have : i < a h := by omega
        nlinarith
      · by_contra hlt; have : b h < i := by omega
        nlinarith
    · rintro ⟨hh1, hh2, hai, hib⟩
      have hneh : AK h < BK h := (hK_ne h).mpr ⟨hh1, by omega⟩
      have h1 := hDb h hh1 hh2
      have h2 := hDa h hh1 hh2
      rw [R0 hlk hK hKS hKr hneh]
      refine ⟨by nlinarith, by nlinarith, ⟨b h - i, ?_⟩⟩
      have hD_def : D = (k : ℤ) + (l : ℤ) + 2 := rfl
      linear_combination -h1 + (b h - i) * hD_def
  · -- `hb_step`
    intro h hh1 hh2
    have h1 := hDb (h - 1) (by omega) (by omega)
    have h2 := hDb h (by omega) hh2
    have hs := (hUV_step (h - 1) (by omega) (by omega)).1
    have hsub : h - 1 + 1 = h := by ring
    rw [hsub] at hs
    apply mul_left_cancel₀ hDpos.ne'
    split_ifs at hs ⊢ <;> linear_combination h2 + hs - h1
  · -- `ha_step`
    intro h hh1 hh2
    have h1 := hDa (h - 1) (by omega) (by omega)
    have h2 := hDa h (by omega) hh2
    have hs := (hUV_step (h - 1) (by omega) (by omega)).2
    have hsub : h - 1 + 1 = h := by ring
    rw [hsub] at hs
    apply mul_left_cancel₀ hDpos.ne'
    split_ifs at hs ⊢ <;> linear_combination h2 + hs - h1
  · -- `heL_110`
    intro h hh1 hh2 ⟨h1, h2, h3⟩
    have hc := (hconv_K h (by omega) (by omega)).1
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right h3] at hc
    omega
  · -- `heL_100`
    intro h hh1 hh2 ⟨h1, h2, h3⟩
    have hc := (hconv_L h (by omega) (by omega)).1
    rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3] at hc
    omega
  · -- `heR_110`
    intro h hh1 hh2 ⟨h1, h2, h3⟩
    have hc := (hconv_K h (by omega) (by omega)).2
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right h3] at hc
    omega
  · -- `heR_100`
    intro h hh1 hh2 ⟨h1, h2, h3⟩
    have hc := (hconv_L h (by omega) (by omega)).2
    rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3] at hc
    omega
  · -- `heL_10`
    intro hd h hh1 hh2 ⟨h1, h2⟩
    have hc := (hconv_K h hh1 (by omega)).1
    rw [ite_eq_left h1, ite_eq_right h2] at hc
    split_ifs at hc <;> omega
  · -- `heR_10`
    intro hd h hh1 hh2 ⟨h1, h2⟩
    have hc := (hconv_K h hh1 (by omega)).2
    rw [ite_eq_left h1, ite_eq_right h2] at hc
    split_ifs at hc <;> omega

end HomometricPlanarLatticeConvexSets
