/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HomometricPlanarLatticeConvexSets.Defs
public import HomometricPlanarLatticeConvexSets.RowConvex
public import HomometricPlanarLatticeConvexSets.Rows
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Geometry helpers for AL12 Corollary 2.6

* Lattice coordinates `lcPt k l i j = i • w1 k + j • w2 l` and real linear
  coordinates `coordI`, `coordJ` expressing `perpForm` along `w1`, `w2`,
  `w1 + w2`;
* `HexClosed k l S`: every lattice point lying between `S` in the three
  directions `i`, `j`, `i - j` belongs to `S`;
* `latticeConvexWrt_of_hexClosed`: `HexClosed` implies `LatticeConvexWrt`;
* `edgesParallelTo_of_hexClosed`: `HexClosed` implies `EdgesParallelTo`
  via the two-triangle decomposition of each unit lattice square;
* `exists_mem_row_between`: two horizontal unit segments in a lattice-convex
  set force a lattice point in every intermediate row (for AL12 Lemma 4.4);
* `refl_genFun_of_centrallySymmetric`: central symmetry of `S` gives
  `genFun S = mono c * refl (genFun S)`.
-/

@[expose] public noncomputable section

namespace HomometricPlanarLatticeConvexSets

/-! ### Lattice coordinates -/

/-- The lattice point `i • w1 k + j • w2 l ∈ 𝕃`. -/
def lcPt (k l : ℕ) (i j : ℤ) : Pt := i • w1 k + j • w2 l

theorem lcPt_eq (k l : ℕ) (i j : ℤ) :
    lcPt k l i j = (-((k : ℤ) + 1) * i + ((l : ℤ) + 1) * j, i + j) := by
  simp only [lcPt, w1, w2, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
  constructor <;> ring

theorem lcPt_add (k l : ℕ) (i₁ j₁ i₂ j₂ : ℤ) :
    lcPt k l i₁ j₁ + lcPt k l i₂ j₂ = lcPt k l (i₁ + i₂) (j₁ + j₂) := by
  simp only [lcPt_eq, Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> ring

theorem lcPt_sub (k l : ℕ) (i₁ j₁ i₂ j₂ : ℤ) :
    lcPt k l i₁ j₁ - lcPt k l i₂ j₂ = lcPt k l (i₁ - i₂) (j₁ - j₂) := by
  simp only [lcPt_eq, Prod.mk_sub_mk, Prod.mk.injEq]
  constructor <;> ring

theorem mem_tileLattice_iff (k l : ℕ) (p : Pt) :
    p ∈ tileLattice k l ↔ ∃ i j : ℤ, p = lcPt k l i j := Iff.rfl

theorem lcPt_injective (k l : ℕ) {i₁ j₁ i₂ j₂ : ℤ}
    (h : lcPt k l i₁ j₁ = lcPt k l i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  simp only [lcPt_eq, Prod.mk.injEq] at h
  have hD : (0 : ℤ) < (k : ℤ) + (l : ℤ) + 2 := by omega
  have hi : ((k : ℤ) + (l : ℤ) + 2) * (i₁ - i₂) = 0 := by
    linear_combination ((l : ℤ) + 1) * h.2 - h.1
  have hi0 : i₁ - i₂ = 0 := by nlinarith
  exact ⟨by omega, by omega⟩

theorem toReal_lcPt (k l : ℕ) (i j : ℤ) :
    toReal (lcPt k l i j) = (i : ℝ) • toReal (w1 k) + (j : ℝ) • toReal (w2 l) := by
  simp only [lcPt_eq, w1, w2, toReal_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
  push_cast
  constructor <;> ring

/-! ### Real lattice coordinates -/

/-- Determinant `D = k + l + 2` as a real number. -/
def DReal (k l : ℕ) : ℝ := (k : ℝ) + (l : ℝ) + 2

theorem DReal_pos (k l : ℕ) : 0 < DReal k l := by
  unfold DReal
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hl : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
  linarith

/-- The real `w1`-coordinate `I(x, y) = ((l + 1) y - x) / (k + l + 2)`. -/
def coordI (k l : ℕ) (p : ℝ × ℝ) : ℝ := (((l : ℝ) + 1) * p.2 - p.1) / DReal k l

/-- The real `w2`-coordinate `J(x, y) = (x + (k + 1) y) / (k + l + 2)`. -/
def coordJ (k l : ℕ) (p : ℝ × ℝ) : ℝ := (p.1 + ((k : ℝ) + 1) * p.2) / DReal k l

theorem coordI_lcPt (k l : ℕ) (i j : ℤ) : coordI k l (toReal (lcPt k l i j)) = (i : ℝ) := by
  have hD : DReal k l ≠ 0 := (DReal_pos k l).ne'
  simp only [coordI, lcPt_eq, toReal_mk]
  rw [div_eq_iff hD]
  unfold DReal
  push_cast
  ring

theorem coordJ_lcPt (k l : ℕ) (i j : ℤ) : coordJ k l (toReal (lcPt k l i j)) = (j : ℝ) := by
  have hD : DReal k l ≠ 0 := (DReal_pos k l).ne'
  simp only [coordJ, lcPt_eq, toReal_mk]
  rw [div_eq_iff hD]
  unfold DReal
  push_cast
  ring

theorem eq_coordI_coordJ (k l : ℕ) (p : ℝ × ℝ) :
    p = (coordI k l p) • toReal (w1 k) + (coordJ k l p) • toReal (w2 l) := by
  have hD : DReal k l ≠ 0 := (DReal_pos k l).ne'
  rcases p with ⟨x, y⟩
  simp only [coordI, coordJ, w1, w2, toReal_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
    Prod.mk.injEq]
  push_cast
  constructor
  · apply mul_left_cancel₀ hD
    calc DReal k l * x = DReal k l * x := rfl
      _ = (((l : ℝ) + 1) * y - x) * (-((k : ℝ) + 1)) + (x + ((k : ℝ) + 1) * y) * ((l : ℝ) + 1) := by
            unfold DReal; ring
      _ = DReal k l * (((((l : ℝ) + 1) * y - x) / DReal k l) * (-(k : ℝ) - 1) +
            ((x + ((k : ℝ) + 1) * y) / DReal k l) * ((l : ℝ) + 1)) := by
            symm
            rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hD, ← mul_assoc, mul_div_cancel₀ _ hD]
            ring
  · apply mul_left_cancel₀ hD
    calc DReal k l * y = (((l : ℝ) + 1) * y - x) + (x + ((k : ℝ) + 1) * y) := by
            unfold DReal; ring
      _ = DReal k l * (((((l : ℝ) + 1) * y - x) / DReal k l) * 1 +
            ((x + ((k : ℝ) + 1) * y) / DReal k l) * 1) := by
            rw [mul_one, mul_one, mul_add, mul_div_cancel₀ _ hD, mul_div_cancel₀ _ hD]

theorem perpForm_w1 (k l : ℕ) (p : ℝ × ℝ) :
    perpForm (w1 k) p = DReal k l * coordJ k l p := by
  have hD : DReal k l ≠ 0 := (DReal_pos k l).ne'
  simp only [perpForm, w1, coordJ]
  rw [mul_div_cancel₀ _ hD]
  push_cast
  ring

theorem perpForm_w2 (k l : ℕ) (p : ℝ × ℝ) :
    perpForm (w2 l) p = -(DReal k l * coordI k l p) := by
  have hD : DReal k l ≠ 0 := (DReal_pos k l).ne'
  simp only [perpForm, w2, coordI]
  rw [mul_div_cancel₀ _ hD]
  push_cast
  ring

theorem perpForm_w1_add_w2 (k l : ℕ) (p : ℝ × ℝ) :
    perpForm (w1 k + w2 l) p = DReal k l * (coordJ k l p - coordI k l p) := by
  have hD : DReal k l ≠ 0 := (DReal_pos k l).ne'
  simp only [perpForm, w1, w2, Prod.mk_add_mk, coordI, coordJ]
  rw [mul_sub, mul_div_cancel₀ _ hD, mul_div_cancel₀ _ hD]
  push_cast
  ring

/-! ### Hexagon closure (`HexClosed`) -/

/-- A lattice subset `S ⊆ 𝕃` is hexagon-closed if every lattice point lying
between `S` in the three coordinate forms `i`, `j`, and `i - j` belongs to `S`. -/
def HexClosed (k l : ℕ) (S : Finset Pt) : Prop :=
  ∀ i0 j0 : ℤ,
    (∃ i j : ℤ, lcPt k l i j ∈ S ∧ i ≤ i0) →
    (∃ i j : ℤ, lcPt k l i j ∈ S ∧ i0 ≤ i) →
    (∃ i j : ℤ, lcPt k l i j ∈ S ∧ j ≤ j0) →
    (∃ i j : ℤ, lcPt k l i j ∈ S ∧ j0 ≤ j) →
    (∃ i j : ℤ, lcPt k l i j ∈ S ∧ i - j ≤ i0 - j0) →
    (∃ i j : ℤ, lcPt k l i j ∈ S ∧ i0 - j0 ≤ i - j) →
    lcPt k l i0 j0 ∈ S

/-- Any linear functional is bounded above on `conv S` by its maximum on `S`. -/
private lemma hull_le_of_linear (φ : ℝ × ℝ → ℝ)
    (hlin : ∀ (a b : ℝ) (x y : ℝ × ℝ), φ (a • x + b • y) = a * φ x + b * φ y)
    {S : Finset Pt} {q : ℝ × ℝ} (hq : q ∈ convexHull ℝ (toReal '' (S : Set Pt)))
    {M : ℝ} (hM : ∀ s ∈ S, φ (toReal s) ≤ M) : φ q ≤ M := by
  have hconv : Convex ℝ {x : ℝ × ℝ | φ x ≤ M} := by
    intro x hx y hy a b ha hb hab
    change φ (a • x + b • y) ≤ M
    change φ x ≤ M at hx
    change φ y ≤ M at hy
    rw [hlin]
    have h1 : a * φ x ≤ a * M := mul_le_mul_of_nonneg_left hx ha
    have h2 : b * φ y ≤ b * M := mul_le_mul_of_nonneg_left hy hb
    calc a * φ x + b * φ y ≤ a * M + b * M := add_le_add h1 h2
      _ = (a + b) * M := by ring
      _ = M := by rw [hab, one_mul]
  have hsub : toReal '' (S : Set Pt) ⊆ {x : ℝ × ℝ | φ x ≤ M} := by
    rintro _ ⟨s, hs, rfl⟩
    exact hM s (Finset.mem_coe.mp hs)
  exact convexHull_min hsub hconv hq

/-- Any linear functional is bounded below on `conv S` by its minimum on `S`. -/
private lemma le_hull_of_linear (φ : ℝ × ℝ → ℝ)
    (hlin : ∀ (a b : ℝ) (x y : ℝ × ℝ), φ (a • x + b • y) = a * φ x + b * φ y)
    {S : Finset Pt} {q : ℝ × ℝ} (hq : q ∈ convexHull ℝ (toReal '' (S : Set Pt)))
    {m : ℝ} (hm : ∀ s ∈ S, m ≤ φ (toReal s)) : m ≤ φ q := by
  have hconv : Convex ℝ {x : ℝ × ℝ | m ≤ φ x} := by
    intro x hx y hy a b ha hb hab
    change m ≤ φ (a • x + b • y)
    change m ≤ φ x at hx
    change m ≤ φ y at hy
    rw [hlin]
    have h1 : a * m ≤ a * φ x := mul_le_mul_of_nonneg_left hx ha
    have h2 : b * m ≤ b * φ y := mul_le_mul_of_nonneg_left hy hb
    calc m = (a + b) * m := by rw [hab, one_mul]
      _ = a * m + b * m := by ring
      _ ≤ a * φ x + b * φ y := add_le_add h1 h2
  have hsub : toReal '' (S : Set Pt) ⊆ {x : ℝ × ℝ | m ≤ φ x} := by
    rintro _ ⟨s, hs, rfl⟩
    exact hm s (Finset.mem_coe.mp hs)
  exact convexHull_min hsub hconv hq

private lemma betweenOn_of_mem_hull (φ : ℝ × ℝ → ℝ)
    (hlin : ∀ (a b : ℝ) (x y : ℝ × ℝ), φ (a • x + b • y) = a * φ x + b * φ y)
    {S : Finset Pt} {q : ℝ × ℝ} (hq : q ∈ convexHull ℝ (toReal '' (S : Set Pt))) :
    BetweenOn φ S q := by
  have hne : S.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    subst hem
    simp at hq
  obtain ⟨s_min, hs_min, hmin⟩ := S.exists_min_image (fun s => φ (toReal s)) hne
  obtain ⟨s_max, hs_max, hmax⟩ := S.exists_max_image (fun s => φ (toReal s)) hne
  exact ⟨⟨s_min, hs_min, le_hull_of_linear φ hlin hq hmin⟩,
    ⟨s_max, hs_max, hull_le_of_linear φ hlin hq hmax⟩⟩

private lemma coordI_lin (k l : ℕ) (a b : ℝ) (x y : ℝ × ℝ) :
    coordI k l (a • x + b • y) = a * coordI k l x + b * coordI k l y := by
  simp only [coordI, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  ring

private lemma coordJ_lin (k l : ℕ) (a b : ℝ) (x y : ℝ × ℝ) :
    coordJ k l (a • x + b • y) = a * coordJ k l x + b * coordJ k l y := by
  simp only [coordJ, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  ring

private lemma coordIJ_lin (k l : ℕ) (a b : ℝ) (x y : ℝ × ℝ) :
    (coordI k l (a • x + b • y) - coordJ k l (a • x + b • y)) =
      a * (coordI k l x - coordJ k l x) + b * (coordI k l y - coordJ k l y) := by
  rw [coordI_lin, coordJ_lin]
  ring

/-- `HexClosed` implies `LatticeConvexWrt (tileLattice k l) S`. -/
theorem latticeConvexWrt_of_hexClosed {k l : ℕ} {S : Finset Pt}
    (hsub : (S : Set Pt) ⊆ tileLattice k l) (hhex : HexClosed k l S) :
    LatticeConvexWrt (tileLattice k l) S := by
  refine ⟨hsub, fun p hp hq => ?_⟩
  obtain ⟨i0, j0, rfl⟩ := (mem_tileLattice_iff k l p).mp hp
  have hI := betweenOn_of_mem_hull (coordI k l) (coordI_lin k l) hq
  have hJ := betweenOn_of_mem_hull (coordJ k l) (coordJ_lin k l) hq
  have hIJ := betweenOn_of_mem_hull (fun r => coordI k l r - coordJ k l r) (coordIJ_lin k l) hq
  apply hhex i0 j0
  · obtain ⟨s, hs, hle⟩ := hI.1
    obtain ⟨i, j, rfl⟩ := (mem_tileLattice_iff k l s).mp (hsub (Finset.mem_coe.mpr hs))
    rw [coordI_lcPt, coordI_lcPt] at hle
    exact ⟨i, j, hs, by exact_mod_cast hle⟩
  · obtain ⟨s, hs, hle⟩ := hI.2
    obtain ⟨i, j, rfl⟩ := (mem_tileLattice_iff k l s).mp (hsub (Finset.mem_coe.mpr hs))
    rw [coordI_lcPt, coordI_lcPt] at hle
    exact ⟨i, j, hs, by exact_mod_cast hle⟩
  · obtain ⟨s, hs, hle⟩ := hJ.1
    obtain ⟨i, j, rfl⟩ := (mem_tileLattice_iff k l s).mp (hsub (Finset.mem_coe.mpr hs))
    rw [coordJ_lcPt, coordJ_lcPt] at hle
    exact ⟨i, j, hs, by exact_mod_cast hle⟩
  · obtain ⟨s, hs, hle⟩ := hJ.2
    obtain ⟨i, j, rfl⟩ := (mem_tileLattice_iff k l s).mp (hsub (Finset.mem_coe.mpr hs))
    rw [coordJ_lcPt, coordJ_lcPt] at hle
    exact ⟨i, j, hs, by exact_mod_cast hle⟩
  · obtain ⟨s, hs, hle⟩ := hIJ.1
    obtain ⟨i, j, rfl⟩ := (mem_tileLattice_iff k l s).mp (hsub (Finset.mem_coe.mpr hs))
    dsimp only at hle
    rw [coordI_lcPt, coordJ_lcPt, coordI_lcPt, coordJ_lcPt] at hle
    exact ⟨i, j, hs, by exact_mod_cast hle⟩
  · obtain ⟨s, hs, hle⟩ := hIJ.2
    obtain ⟨i, j, rfl⟩ := (mem_tileLattice_iff k l s).mp (hsub (Finset.mem_coe.mpr hs))
    dsimp only at hle
    rw [coordI_lcPt, coordJ_lcPt, coordI_lcPt, coordJ_lcPt] at hle
    exact ⟨i, j, hs, by exact_mod_cast hle⟩

/-- A 3-point convex combination where every positively weighted vertex lies in a convex hull. -/
private lemma mem_hull_three {A : Set (ℝ × ℝ)} {X₀ X₁ X₂ : ℝ × ℝ} {w₀ w₁ w₂ : ℝ}
    (hw₀ : 0 < w₀) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hsum : w₀ + w₁ + w₂ = 1)
    (h₀ : X₀ ∈ convexHull ℝ A) (h₁ : 0 < w₁ → X₁ ∈ convexHull ℝ A)
    (h₂ : 0 < w₂ → X₂ ∈ convexHull ℝ A) :
    w₀ • X₀ + w₁ • X₁ + w₂ • X₂ ∈ convexHull ℝ A := by
  rcases eq_or_lt_of_le hw₁ with rfl | hw₁'
  · rcases eq_or_lt_of_le hw₂ with rfl | hw₂'
    · have hw01 : w₀ = 1 := by linarith
      simpa [hw01] using h₀
    · rw [zero_smul, add_zero]
      exact convex_convexHull ℝ A h₀ (h₂ hw₂') hw₀.le hw₂'.le (by linarith)
  · rcases eq_or_lt_of_le hw₂ with rfl | hw₂'
    · rw [zero_smul, add_zero]
      exact convex_convexHull ℝ A h₀ (h₁ hw₁') hw₀.le hw₁'.le (by linarith)
    · have h01 : 0 < w₀ + w₁ := by linarith
      have hQ : (w₀ / (w₀ + w₁)) • X₀ + (w₁ / (w₀ + w₁)) • X₁ ∈ convexHull ℝ A :=
        convex_convexHull ℝ A h₀ (h₁ hw₁') (div_nonneg hw₀.le h01.le)
          (div_nonneg hw₁'.le h01.le) (by rw [← add_div, div_self h01.ne'])
      have heq : w₀ • X₀ + w₁ • X₁ + w₂ • X₂ =
          (w₀ + w₁) • ((w₀ / (w₀ + w₁)) • X₀ + (w₁ / (w₀ + w₁)) • X₁) + w₂ • X₂ := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h01.ne',
          mul_div_cancel₀ _ h01.ne']
      rw [heq]
      exact convex_convexHull ℝ A hQ (h₂ hw₂') h01.le hw₂'.le (by linarith)

/-- `HexClosed` implies `EdgesParallelTo [w1 k, w2 l, w1 k + w2 l] S`. -/
theorem edgesParallelTo_of_hexClosed {k l : ℕ} {S : Finset Pt}
    (hsub : (S : Set Pt) ⊆ tileLattice k l) (hhex : HexClosed k l S) :
    EdgesParallelTo [w1 k, w2 l, w1 k + w2 l] S := by
  intro p hp
  have hD : 0 < DReal k l := DReal_pos k l
  -- Extract lattice witnesses for the six supporting bounds of `p`.
  have hw1 := hp (w1 k) (by simp)
  have hw2 := hp (w2 l) (by simp)
  have hw12 := hp (w1 k + w2 l) (by simp)
  obtain ⟨s_jlo, hs_jlo, hjlo⟩ := hw1.1
  obtain ⟨i_jlo, j_jlo, rfl⟩ := (mem_tileLattice_iff k l s_jlo).mp (hsub (Finset.mem_coe.mpr hs_jlo))
  rw [perpForm_w1 k l, perpForm_w1 k l, coordJ_lcPt] at hjlo
  have hjlo' : (j_jlo : ℝ) ≤ coordJ k l p := by nlinarith
  obtain ⟨s_jhi, hs_jhi, hjhi⟩ := hw1.2
  obtain ⟨i_jhi, j_jhi, rfl⟩ := (mem_tileLattice_iff k l s_jhi).mp (hsub (Finset.mem_coe.mpr hs_jhi))
  rw [perpForm_w1 k l, perpForm_w1 k l, coordJ_lcPt] at hjhi
  have hjhi' : coordJ k l p ≤ (j_jhi : ℝ) := by nlinarith
  obtain ⟨s_ihi, hs_ihi, hihi⟩ := hw2.1
  obtain ⟨i_ihi, j_ihi, rfl⟩ := (mem_tileLattice_iff k l s_ihi).mp (hsub (Finset.mem_coe.mpr hs_ihi))
  rw [perpForm_w2 k l, perpForm_w2 k l, coordI_lcPt] at hihi
  have hihi' : coordI k l p ≤ (i_ihi : ℝ) := by nlinarith
  obtain ⟨s_ilo, hs_ilo, hilo⟩ := hw2.2
  obtain ⟨i_ilo, j_ilo, rfl⟩ := (mem_tileLattice_iff k l s_ilo).mp (hsub (Finset.mem_coe.mpr hs_ilo))
  rw [perpForm_w2 k l, perpForm_w2 k l, coordI_lcPt] at hilo
  have hilo' : (i_ilo : ℝ) ≤ coordI k l p := by nlinarith
  obtain ⟨s_dhi, hs_dhi, hdhi⟩ := hw12.1
  obtain ⟨i_dhi, j_dhi, rfl⟩ := (mem_tileLattice_iff k l s_dhi).mp (hsub (Finset.mem_coe.mpr hs_dhi))
  rw [perpForm_w1_add_w2 k l, perpForm_w1_add_w2 k l, coordI_lcPt, coordJ_lcPt] at hdhi
  have hdhi' : coordI k l p - coordJ k l p ≤ (i_dhi : ℝ) - (j_dhi : ℝ) := by nlinarith
  obtain ⟨s_dlo, hs_dlo, hdlo⟩ := hw12.2
  obtain ⟨i_dlo, j_dlo, rfl⟩ := (mem_tileLattice_iff k l s_dlo).mp (hsub (Finset.mem_coe.mpr hs_dlo))
  rw [perpForm_w1_add_w2 k l, perpForm_w1_add_w2 k l, coordI_lcPt, coordJ_lcPt] at hdlo
  have hdlo' : (i_dlo : ℝ) - (j_dlo : ℝ) ≤ coordI k l p - coordJ k l p := by nlinarith
  -- Decompose `(x, y) = (coordI p, coordJ p)` into integer floor + fractional part.
  set x : ℝ := coordI k l p
  set y : ℝ := coordJ k l p
  set i : ℤ := ⌊x⌋
  set j : ℤ := ⌊y⌋
  set u : ℝ := x - (i : ℝ)
  set v : ℝ := y - (j : ℝ)
  have hu_def : u = x - (i : ℝ) := rfl
  have hv_def : v = y - (j : ℝ) := rfl
  have hu0 : 0 ≤ u := sub_nonneg.mpr (Int.floor_le x)
  have hu1 : u < 1 := by linarith [Int.lt_floor_add_one x]
  have hv0 : 0 ≤ v := sub_nonneg.mpr (Int.floor_le y)
  have hv1 : v < 1 := by linarith [Int.lt_floor_add_one y]
  have hi_lo : i_ilo ≤ i := Int.le_floor.mpr hilo'
  have hi_hi : i ≤ i_ihi := by
    have : (i : ℝ) ≤ (i_ihi : ℝ) := by linarith
    exact_mod_cast this
  have hj_lo : j_jlo ≤ j := Int.le_floor.mpr hjlo'
  have hj_hi : j ≤ j_jhi := by
    have : (j : ℝ) ≤ (j_jhi : ℝ) := by linarith
    exact_mod_cast this
  rcases le_total v u with hvu | huv
  · -- Lower triangle: `(i, j)`, `(i + 1, j)`, `(i + 1, j + 1)`.
    have hP0_dlo : i_dlo - j_dlo ≤ i - j := by
      have : ((i_dlo - j_dlo : ℤ) : ℝ) < ((i - j + 1 : ℤ) : ℝ) := by
        push_cast; linarith
      have : i_dlo - j_dlo < i - j + 1 := by exact_mod_cast this
      omega
    have hP0_dhi : i - j ≤ i_dhi - j_dhi := by
      have : ((i - j : ℤ) : ℝ) ≤ ((i_dhi - j_dhi : ℤ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    have hP0 : lcPt k l i j ∈ S := hhex i j
      ⟨i_ilo, j_ilo, hs_ilo, hi_lo⟩ ⟨i_ihi, j_ihi, hs_ihi, hi_hi⟩
      ⟨i_jlo, j_jlo, hs_jlo, hj_lo⟩ ⟨i_jhi, j_jhi, hs_jhi, hj_hi⟩
      ⟨i_dlo, j_dlo, hs_dlo, hP0_dlo⟩ ⟨i_dhi, j_dhi, hs_dhi, hP0_dhi⟩
    have hP1 : 0 < u - v → lcPt k l (i + 1) j ∈ S := by
      intro hpos
      have hi1_hi : i + 1 ≤ i_ihi := by
        have : (i : ℝ) < (i_ihi : ℝ) := by linarith
        have : i < i_ihi := by exact_mod_cast this
        omega
      have hd1_hi : (i + 1) - j ≤ i_dhi - j_dhi := by
        have : ((i - j : ℤ) : ℝ) < ((i_dhi - j_dhi : ℤ) : ℝ) := by
          push_cast; linarith
        have : i - j < i_dhi - j_dhi := by exact_mod_cast this
        omega
      exact hhex (i + 1) j
        ⟨i_ilo, j_ilo, hs_ilo, by omega⟩ ⟨i_ihi, j_ihi, hs_ihi, hi1_hi⟩
        ⟨i_jlo, j_jlo, hs_jlo, hj_lo⟩ ⟨i_jhi, j_jhi, hs_jhi, hj_hi⟩
        ⟨i_dlo, j_dlo, hs_dlo, by omega⟩ ⟨i_dhi, j_dhi, hs_dhi, hd1_hi⟩
    have hP2 : 0 < v → lcPt k l (i + 1) (j + 1) ∈ S := by
      intro hpos
      have hi1_hi : i + 1 ≤ i_ihi := by
        have : (i : ℝ) < (i_ihi : ℝ) := by linarith
        have : i < i_ihi := by exact_mod_cast this
        omega
      have hj1_hi : j + 1 ≤ j_jhi := by
        have : (j : ℝ) < (j_jhi : ℝ) := by linarith
        have : j < j_jhi := by exact_mod_cast this
        omega
      exact hhex (i + 1) (j + 1)
        ⟨i_ilo, j_ilo, hs_ilo, by omega⟩ ⟨i_ihi, j_ihi, hs_ihi, hi1_hi⟩
        ⟨i_jlo, j_jlo, hs_jlo, by omega⟩ ⟨i_jhi, j_jhi, hs_jhi, hj1_hi⟩
        ⟨i_dlo, j_dlo, hs_dlo, by omega⟩ ⟨i_dhi, j_dhi, hs_dhi, by omega⟩
    have hp_eq : p = (1 - u) • toReal (lcPt k l i j) +
        (u - v) • toReal (lcPt k l (i + 1) j) +
        v • toReal (lcPt k l (i + 1) (j + 1)) := by
      rw [eq_coordI_coordJ k l p, toReal_lcPt, toReal_lcPt, toReal_lcPt]
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq, toReal_mk, w1, w2]
      push_cast
      constructor
      · linear_combination -((k : ℝ) + 1) * hu_def + ((l : ℝ) + 1) * hv_def
      · linear_combination hu_def + hv_def
    rw [hp_eq]
    exact mem_hull_three (by linarith) (by linarith) hv0 (by ring)
      (toReal_mem_hull hP0) (fun h => toReal_mem_hull (hP1 h)) (fun h => toReal_mem_hull (hP2 h))
  · -- Upper triangle: `(i, j)`, `(i, j + 1)`, `(i + 1, j + 1)`.
    have hP0_dlo : i_dlo - j_dlo ≤ i - j := by
      have : ((i_dlo - j_dlo : ℤ) : ℝ) ≤ ((i - j : ℤ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    have hP0_dhi : i - j ≤ i_dhi - j_dhi := by
      have : ((i - j - 1 : ℤ) : ℝ) < ((i_dhi - j_dhi : ℤ) : ℝ) := by
        push_cast; linarith
      have : i - j - 1 < i_dhi - j_dhi := by exact_mod_cast this
      omega
    have hP0 : lcPt k l i j ∈ S := hhex i j
      ⟨i_ilo, j_ilo, hs_ilo, hi_lo⟩ ⟨i_ihi, j_ihi, hs_ihi, hi_hi⟩
      ⟨i_jlo, j_jlo, hs_jlo, hj_lo⟩ ⟨i_jhi, j_jhi, hs_jhi, hj_hi⟩
      ⟨i_dlo, j_dlo, hs_dlo, hP0_dlo⟩ ⟨i_dhi, j_dhi, hs_dhi, hP0_dhi⟩
    have hP1 : 0 < v - u → lcPt k l i (j + 1) ∈ S := by
      intro hpos
      have hj1_hi : j + 1 ≤ j_jhi := by
        have : (j : ℝ) < (j_jhi : ℝ) := by linarith
        have : j < j_jhi := by exact_mod_cast this
        omega
      have hd1_lo : i_dlo - j_dlo ≤ i - (j + 1) := by
        have : ((i_dlo - j_dlo : ℤ) : ℝ) < ((i - j : ℤ) : ℝ) := by
          push_cast; linarith
        have : i_dlo - j_dlo < i - j := by exact_mod_cast this
        omega
      exact hhex i (j + 1)
        ⟨i_ilo, j_ilo, hs_ilo, hi_lo⟩ ⟨i_ihi, j_ihi, hs_ihi, hi_hi⟩
        ⟨i_jlo, j_jlo, hs_jlo, by omega⟩ ⟨i_jhi, j_jhi, hs_jhi, hj1_hi⟩
        ⟨i_dlo, j_dlo, hs_dlo, hd1_lo⟩ ⟨i_dhi, j_dhi, hs_dhi, by omega⟩
    have hP2 : 0 < u → lcPt k l (i + 1) (j + 1) ∈ S := by
      intro hpos
      have hi1_hi : i + 1 ≤ i_ihi := by
        have : (i : ℝ) < (i_ihi : ℝ) := by linarith
        have : i < i_ihi := by exact_mod_cast this
        omega
      have hj1_hi : j + 1 ≤ j_jhi := by
        have : (j : ℝ) < (j_jhi : ℝ) := by linarith
        have : j < j_jhi := by exact_mod_cast this
        omega
      exact hhex (i + 1) (j + 1)
        ⟨i_ilo, j_ilo, hs_ilo, by omega⟩ ⟨i_ihi, j_ihi, hs_ihi, hi1_hi⟩
        ⟨i_jlo, j_jlo, hs_jlo, by omega⟩ ⟨i_jhi, j_jhi, hs_jhi, hj1_hi⟩
        ⟨i_dlo, j_dlo, hs_dlo, by omega⟩ ⟨i_dhi, j_dhi, hs_dhi, by omega⟩
    have hp_eq : p = (1 - v) • toReal (lcPt k l i j) +
        (v - u) • toReal (lcPt k l i (j + 1)) +
        u • toReal (lcPt k l (i + 1) (j + 1)) := by
      rw [eq_coordI_coordJ k l p, toReal_lcPt, toReal_lcPt, toReal_lcPt]
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq, toReal_mk, w1, w2]
      push_cast
      constructor
      · linear_combination -((k : ℝ) + 1) * hu_def + ((l : ℝ) + 1) * hv_def
      · linear_combination hu_def + hv_def
    rw [hp_eq]
    exact mem_hull_three (by linarith) (by linarith) hu0 (by ring)
      (toReal_mem_hull hP0) (fun h => toReal_mem_hull (hP1 h)) (fun h => toReal_mem_hull (hP2 h))

/-! ### Intermediate-row lemma and central symmetry -/

/-- Two horizontal unit segments in rows `j1 < j2` of a lattice-convex set `K`
force a point of `K` in every row `t` with `j1 < t < j2` (for AL12 Lemma 4.4). -/
theorem exists_mem_row_between {K : Finset Pt} (hK : LatticeConvex K)
    {j1 j2 t x y : ℤ}
    (hx0 : (x, j1) ∈ K) (hx1 : (x + 1, j1) ∈ K)
    (hy0 : (y, j2) ∈ K) (hy1 : (y + 1, j2) ∈ K)
    (h1 : j1 < t) (h2 : t < j2) : ∃ z : ℤ, (z, t) ∈ K := by
  set s : ℝ := (j2 : ℝ) - (t : ℝ)
  set r : ℝ := (t : ℝ) - (j1 : ℝ)
  have hs : 0 < s := by
    have : (t : ℝ) < (j2 : ℝ) := by exact_mod_cast h2
    linarith
  have hr : 0 < r := by
    have : (j1 : ℝ) < (t : ℝ) := by exact_mod_cast h1
    linarith
  have hsr : 0 < s + r := by linarith
  set α : ℝ := (s * (x : ℝ) + r * (y : ℝ)) / (s + r)
  have hP0 : (α, (t : ℝ)) ∈ convexHull ℝ (toReal '' (K : Set Pt)) := by
    refine mem_hull_of_weights (toReal_mem_hull hx0) (toReal_mem_hull hy0) hs.le hr.le hsr ?_
    simp only [toReal_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq, α]
    constructor
    · rw [mul_div_cancel₀ _ hsr.ne']
    · simp only [s, r]; ring
  have hP1 : (α + 1, (t : ℝ)) ∈ convexHull ℝ (toReal '' (K : Set Pt)) := by
    refine mem_hull_of_weights (toReal_mem_hull hx1) (toReal_mem_hull hy1) hs.le hr.le hsr ?_
    simp only [toReal_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq, α]
    push_cast
    constructor
    · rw [mul_add, mul_div_cancel₀ _ hsr.ne', mul_one]; ring
    · simp only [s, r]; ring
  refine ⟨⌈α⌉, mem_of_weights hK hP0 hP1 (s := α + 1 - (⌈α⌉ : ℝ)) (r := (⌈α⌉ : ℝ) - α)
    (by linarith [Int.ceil_lt_add_one α]) (by linarith [Int.le_ceil α]) (by linarith) ?_⟩
  simp only [toReal_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
  constructor <;> ring

/-- If `S = c - S`, then `genFun S = mono c * refl (genFun S)`. -/
theorem refl_genFun_of_centrallySymmetric {S : Finset Pt} {c : Pt}
    (hc : ∀ p : Pt, p ∈ S ↔ c - p ∈ S) :
    genFun S = mono c * refl (genFun S) := by
  ext q
  rw [coeff_genFun, coeff_mono_mul, coeff_refl, coeff_genFun]
  have hneg : -(q - c) = c - q := neg_sub q c
  rw [hneg]
  by_cases hq : q ∈ S
  · rw [ite_eq_left hq, ite_eq_left ((hc q).mp hq)]
  · rw [ite_eq_right hq, ite_eq_right (fun h => hq ((hc q).mpr h))]

end HomometricPlanarLatticeConvexSets
