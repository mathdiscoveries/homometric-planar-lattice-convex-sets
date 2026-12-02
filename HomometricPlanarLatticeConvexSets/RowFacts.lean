/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HomometricPlanarLatticeConvexSets.Defs
public import HomometricPlanarLatticeConvexSets.RowConvex
public import Mathlib.Tactic.Linarith

set_option autoImplicit false

/-!
# Row-endpoint consequences of lattice convexity

For a lattice-convex `K ⊆ ℤ²` whose row `j` is the integer interval `[AK j, BK j)`:
such row functions exist (`exists_row_fns`); the left and right endpoints are discretely
convex across three nonempty rows (`left_convex`, `right_convex`); a row between two rows of
length at least `N` has length at least `N - 1` (`mid_long`); and a nonempty row cannot be
followed by two or more empty rows and then a row of length at least `3` (`gap_row`).
-/

@[expose] public noncomputable section

namespace HomometricPlanarLatticeConvexSets

/-- Every lattice-convex set has row functions: row `j` is `[AK j, BK j)`. -/
theorem exists_row_fns (K : Finset Pt) (hK : LatticeConvex K) :
    ∃ AK BK : ℤ → ℤ, (∀ j, AK j ≤ BK j) ∧ ∀ j i, (i, j) ∈ K ↔ AK j ≤ i ∧ i < BK j :=
  ⟨fun j => (row_interval K hK j).choose,
    fun j => (row_interval K hK j).choose_spec.choose,
    fun j => (row_interval K hK j).choose_spec.choose_spec.1,
    fun j i => (row_interval K hK j).choose_spec.choose_spec.2 i⟩

/-- Left endpoints of three consecutive nonempty rows are discretely convex. -/
theorem left_convex (K : Finset Pt) (hK : LatticeConvex K) (AK BK : ℤ → ℤ)
    (hKr : ∀ j i, (i, j) ∈ K ↔ AK j ≤ i ∧ i < BK j) (j : ℤ)
    (h1 : AK (j - 1) < BK (j - 1)) (h2 : AK j < BK j) (h3 : AK (j + 1) < BK (j + 1)) :
    2 * AK j - 1 ≤ AK (j - 1) + AK (j + 1) := by
  by_contra hc
  have hu : (AK (j - 1), j - 1) ∈ K := (hKr (j - 1) _).mpr ⟨le_rfl, h1⟩
  have hv : (AK (j + 1), j + 1) ∈ K := (hKr (j + 1) _).mpr ⟨le_rfl, h3⟩
  have hw : (AK j, j) ∈ K := (hKr j _).mpr ⟨le_rfl, h2⟩
  have hz := mem_of_between_midpoint K hK (z := (AK (j - 1) + AK (j + 1) + 1) / 2)
    hu hv hw (Or.inl ⟨by omega, by omega⟩)
  have hz' := ((hKr j _).mp hz).1
  omega

/-- Right endpoints of three consecutive nonempty rows are discretely concave. -/
theorem right_convex (K : Finset Pt) (hK : LatticeConvex K) (AK BK : ℤ → ℤ)
    (hKr : ∀ j i, (i, j) ∈ K ↔ AK j ≤ i ∧ i < BK j) (j : ℤ)
    (h1 : AK (j - 1) < BK (j - 1)) (h2 : AK j < BK j) (h3 : AK (j + 1) < BK (j + 1)) :
    BK (j - 1) + BK (j + 1) ≤ 2 * BK j + 1 := by
  by_contra hc
  have hu : (BK (j - 1) - 1, j - 1) ∈ K := (hKr (j - 1) _).mpr ⟨by omega, by omega⟩
  have hv : (BK (j + 1) - 1, j + 1) ∈ K := (hKr (j + 1) _).mpr ⟨by omega, by omega⟩
  have hw : (BK j - 1, j) ∈ K := (hKr j _).mpr ⟨by omega, by omega⟩
  have hz := mem_of_between_midpoint K hK
    (z := (BK (j - 1) - 1 + (BK (j + 1) - 1)) / 2) hu hv hw (Or.inr ⟨by omega, by omega⟩)
  have hz' := ((hKr j _).mp hz).2
  omega

/-- If `[u1, u2]` lies in row `j - 1`, `[v1, v2]` in row `j + 1`, and
`u1 + v1 ≤ 2 z ≤ u2 + v2`, then `(z, j) ∈ K`. -/
theorem mem_mid_row (K : Finset Pt) (hK : LatticeConvex K) {j u1 u2 v1 v2 z : ℤ}
    (hu : ∀ i, u1 ≤ i → i ≤ u2 → (i, j - 1) ∈ K)
    (hv : ∀ i, v1 ≤ i → i ≤ v2 → (i, j + 1) ∈ K) (hu12 : u1 ≤ u2) (hv12 : v1 ≤ v2)
    (hz1 : u1 + v1 ≤ 2 * z) (hz2 : 2 * z ≤ u2 + v2) : (z, j) ∈ K := by
  rcases le_total u2 (2 * z - v1) with h | h
  · exact mem_of_midpoint K hK (hu u2 hu12 le_rfl) (hv (2 * z - u2) (by omega) (by omega))
      (by omega)
  · exact mem_of_midpoint K hK (hu (2 * z - v1) (by omega) h) (hv v1 le_rfl (by omega))
      (by omega)

/-- A row between two rows of length at least `N ≥ 2` has length at least `N - 1`. -/
theorem mid_long (K : Finset Pt) (hK : LatticeConvex K) (AK BK : ℤ → ℤ)
    (hKr : ∀ j i, (i, j) ∈ K ↔ AK j ≤ i ∧ i < BK j) (j N : ℤ) (hN : 2 ≤ N)
    (h1 : N ≤ BK (j - 1) - AK (j - 1)) (h3 : N ≤ BK (j + 1) - AK (j + 1)) :
    N - 1 ≤ BK j - AK j := by
  have hu : ∀ i, AK (j - 1) ≤ i → i ≤ BK (j - 1) - 1 → (i, j - 1) ∈ K :=
    fun i ha hb => (hKr (j - 1) i).mpr ⟨ha, by omega⟩
  have hv : ∀ i, AK (j + 1) ≤ i → i ≤ BK (j + 1) - 1 → (i, j + 1) ∈ K :=
    fun i ha hb => (hKr (j + 1) i).mpr ⟨ha, by omega⟩
  have hz1 := mem_mid_row K hK (z := (AK (j - 1) + AK (j + 1) + 1) / 2) hu hv
    (by omega) (by omega) (by omega) (by omega)
  have hz2 := mem_mid_row K hK (z := (AK (j - 1) + AK (j + 1) + 2 * N - 2) / 2) hu hv
    (by omega) (by omega) (by omega) (by omega)
  have e1 := ((hKr j _).mp hz1).1
  have e2 := ((hKr j _).mp hz2).2
  omega

/-- A nonempty row, then at least one empty row, then a row of length at least `3`, is
impossible. -/
theorem gap_row (K : Finset Pt) (hK : LatticeConvex K) (AK BK : ℤ → ℤ)
    (hKr : ∀ j i, (i, j) ∈ K ↔ AK j ≤ i ∧ i < BK j) (j j1 N : ℤ) (hN : 3 ≤ N)
    (hj : j + 2 ≤ j1) (hne : AK j < BK j) (hlen : N ≤ BK j1 - AK j1)
    (hempty : ∀ t, j < t → t < j1 → BK t ≤ AK t) : False := by
  have hp : (AK j, j) ∈ K := (hKr j _).mpr ⟨le_rfl, hne⟩
  have hq : (AK j1, j1) ∈ K := (hKr j1 _).mpr ⟨le_rfl, by omega⟩
  have hql : (AK j1 + (N - 1), j1) ∈ K := (hKr j1 _).mpr ⟨by omega, by omega⟩
  have hl : j1 - j ≤ (j1 - 1 - j) * (N - 1) := by
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ j1 - 2 - j by omega)
      (show (0 : ℤ) ≤ N - 3 by omega)]
  obtain ⟨z, hz⟩ := exists_mem_row_of_triangle K hK hp hq hql (t := j1 - 1)
    (by omega) (by omega) hl
  have he := hempty (j1 - 1) (by omega) (by omega)
  have hz' := (hKr (j1 - 1) z).mp hz
  omega

end HomometricPlanarLatticeConvexSets
