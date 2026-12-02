/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HomometricPlanarLatticeConvexSets.Defs
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

set_option autoImplicit false

/-!
# Row convexity of lattice-convex sets

For a lattice-convex `K ⊆ ℤ²`: each row is a half-open integer interval
(`row_interval`); lattice midpoints of points in rows `j ∓ 1` lie in row `j`
(`mem_of_midpoint`, `mem_of_between_midpoint`); and a triangle whose
cross-section at an intermediate height has length at least one forces a point
of `K` in that row (`exists_mem_row_of_triangle`).
-/

@[expose] public noncomputable section

namespace HomometricPlanarLatticeConvexSets

/-- `toReal` on an explicit pair. -/
@[simp] theorem toReal_mk (a b : ℤ) : toReal (a, b) = ((a : ℝ), (b : ℝ)) := rfl

/-- Points of `K` lie in the real convex hull of `K`. -/
theorem toReal_mem_hull {K : Finset Pt} {a : Pt} (ha : a ∈ K) :
    toReal a ∈ convexHull ℝ (toReal '' (K : Set Pt)) :=
  subset_convexHull ℝ _ ⟨a, Finset.mem_coe.mpr ha, rfl⟩

/-- A point `P` with `(s + r) P = s X + r Y`, `s, r ≥ 0`, `s + r > 0`, lies in
every convex hull containing `X` and `Y`. -/
theorem mem_hull_of_weights {S : Set (ℝ × ℝ)} {X Y P : ℝ × ℝ}
    (hX : X ∈ convexHull ℝ S) (hY : Y ∈ convexHull ℝ S) {s r : ℝ} (hs : 0 ≤ s)
    (hr : 0 ≤ r) (hsr : 0 < s + r) (h : (s + r) • P = s • X + r • Y) :
    P ∈ convexHull ℝ S := by
  have hne : s + r ≠ 0 := ne_of_gt hsr
  have key : P = (s / (s + r)) • X + (r / (s + r)) • Y := by
    rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, ← h,
      smul_smul, inv_mul_cancel₀ hne, one_smul]
  rw [key]
  exact convex_convexHull ℝ S hX hY (div_nonneg hs hsr.le) (div_nonneg hr hsr.le)
    (by rw [← add_div, div_self hne])

/-- A lattice point that is a weighted average of two hull points lies in a
lattice-convex `K`. -/
theorem mem_of_weights {K : Finset Pt} (hK : LatticeConvex K) {X Y : ℝ × ℝ}
    (hX : X ∈ convexHull ℝ (toReal '' (K : Set Pt)))
    (hY : Y ∈ convexHull ℝ (toReal '' (K : Set Pt))) {P : Pt} {s r : ℝ}
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hsr : 0 < s + r)
    (h : (s + r) • toReal P = s • X + r • Y) : P ∈ K :=
  hK P (mem_hull_of_weights hX hY hs hr hsr h)

/-- A lattice point of row `j` between two points of row `j` of `K` lies in
`K`. -/
theorem mem_row_between {K : Finset Pt} (hK : LatticeConvex K) {j a b i : ℤ}
    (ha : (a, j) ∈ K) (hb : (b, j) ∈ K) (hai : a ≤ i) (hib : i ≤ b) :
    (i, j) ∈ K := by
  rcases eq_or_lt_of_le (hai.trans hib) with hab | hab
  · have hia : i = a := by omega
    rw [hia]
    exact ha
  · refine mem_of_weights hK (toReal_mem_hull ha) (toReal_mem_hull hb)
      (s := (b : ℝ) - i) (r := (i : ℝ) - a) (sub_nonneg.mpr (by exact_mod_cast hib))
      (sub_nonneg.mpr (by exact_mod_cast hai)) ?_ ?_
    · have hab' : (a : ℝ) < b := by exact_mod_cast hab
      linarith
    · simp only [toReal_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
      constructor <;> ring

/-- Rows of a lattice-convex set are half-open integer intervals (possibly empty). -/
theorem row_interval (K : Finset Pt) (hK : LatticeConvex K) (j : ℤ) :
    ∃ A B : ℤ, A ≤ B ∧ ∀ i : ℤ, (i, j) ∈ K ↔ A ≤ i ∧ i < B := by
  classical
  obtain ⟨R, hR⟩ : ∃ R : Finset ℤ, R = (K.filter (fun x => x.2 = j)).image Prod.fst :=
    ⟨_, rfl⟩
  have memR : ∀ i : ℤ, i ∈ R ↔ (i, j) ∈ K := by
    intro i
    rw [hR, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, y⟩, hxy, rfl⟩
      simp only [Finset.mem_filter] at hxy
      obtain ⟨hxy, rfl⟩ := hxy
      exact hxy
    · intro h
      exact ⟨(i, j), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩
  rcases R.eq_empty_or_nonempty with hE | hne
  · refine ⟨0, 0, le_rfl, fun i => ?_⟩
    rw [← memR, hE]
    constructor
    · intro h
      simp at h
    · intro h
      omega
  · refine ⟨R.min' hne, R.max' hne + 1, ?_, fun i => ?_⟩
    · have h1 : R.min' hne ≤ R.max' hne := R.min'_le_max' hne
      omega
    · constructor
      · intro h
        have hi := (memR i).mpr h
        have h1 : R.min' hne ≤ i := R.min'_le i hi
        have h2 : i ≤ R.max' hne := R.le_max' i hi
        omega
      · rintro ⟨h1, h2⟩
        exact mem_row_between hK ((memR _).mp (R.min'_mem hne))
          ((memR _).mp (R.max'_mem hne)) h1 (by omega)

/-- The midpoint of a point of row `j - 1` and a point of row `j + 1`, when it is a lattice
point, lies in `K`. -/
theorem mem_of_midpoint (K : Finset Pt) (hK : LatticeConvex K) {j u v z : ℤ}
    (hu : (u, j - 1) ∈ K) (hv : (v, j + 1) ∈ K) (h : u + v = 2 * z) : (z, j) ∈ K := by
  refine mem_of_weights hK (toReal_mem_hull hu) (toReal_mem_hull hv) (s := 1) (r := 1)
    zero_le_one zero_le_one (by norm_num) ?_
  have hR : (u : ℝ) + v = 2 * z := by exact_mod_cast h
  simp only [toReal_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
  push_cast
  constructor
  · linarith
  · ring

/-- A lattice point of row `j` between the midpoint of a point of row `j - 1` and a point of
row `j + 1`, and a point `(w, j)` of `K`, lies in `K`. -/
theorem mem_of_between_midpoint (K : Finset Pt) (hK : LatticeConvex K) {j u v w z : ℤ}
    (hu : (u, j - 1) ∈ K) (hv : (v, j + 1) ∈ K) (hw : (w, j) ∈ K)
    (hz : (u + v ≤ 2 * z ∧ z ≤ w) ∨ (w ≤ z ∧ 2 * z ≤ u + v)) : (z, j) ∈ K := by
  have hM : (((u : ℝ) + v) / 2, (j : ℝ)) ∈ convexHull ℝ (toReal '' (K : Set Pt)) := by
    refine mem_hull_of_weights (toReal_mem_hull hu) (toReal_mem_hull hv) (s := 1) (r := 1)
      zero_le_one zero_le_one (by norm_num) ?_
    simp only [toReal_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
    push_cast
    constructor <;> ring
  rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases eq_or_lt_of_le (show u + v ≤ 2 * w by omega) with he | he
    · have hzw : z = w := by omega
      rw [hzw]
      exact hw
    · have h1' : (u : ℝ) + v ≤ 2 * z := by exact_mod_cast h1
      have h2' : (z : ℝ) ≤ w := by exact_mod_cast h2
      have he' : (u : ℝ) + v < 2 * w := by exact_mod_cast he
      refine mem_of_weights hK hM (toReal_mem_hull hw) (s := 2 * (w : ℝ) - 2 * z)
        (r := 2 * (z : ℝ) - (u + v)) (by linarith) (by linarith) (by linarith) ?_
      simp only [toReal_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
      constructor <;> ring
  · rcases eq_or_lt_of_le (show 2 * w ≤ u + v by omega) with he | he
    · have hzw : z = w := by omega
      rw [hzw]
      exact hw
    · have h1' : (w : ℝ) ≤ z := by exact_mod_cast h1
      have h2' : 2 * (z : ℝ) ≤ u + v := by exact_mod_cast h2
      have he' : 2 * (w : ℝ) < u + v := by exact_mod_cast he
      refine mem_of_weights hK hM (toReal_mem_hull hw) (s := 2 * (z : ℝ) - 2 * w)
        (r := (u : ℝ) + v - 2 * z) (by linarith) (by linarith) (by linarith) ?_
      simp only [toReal_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
      constructor <;> ring

/-- A point of row `j` and two points at horizontal distance `l` in row `j'` force a point of
`K` in row `t`, `j < t < j'`, once the cross-section of their triangle at height `t` has length
at least one. -/
theorem exists_mem_row_of_triangle (K : Finset Pt) (hK : LatticeConvex K) {j j' t p q l : ℤ}
    (hp : (p, j) ∈ K) (hq : (q, j') ∈ K) (hql : (q + l, j') ∈ K) (hjt : j < t) (htj' : t < j')
    (hl : j' - j ≤ (t - j) * l) : ∃ z : ℤ, (z, t) ∈ K := by
  have hd : 0 < j' - j := by omega
  have he : 0 < t - j := by omega
  have hl0 : 0 < l := by nlinarith
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = (j' - t) * p + (t - j) * q := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = (-M) % (j' - j) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℤ, z = -((-M) / (j' - j)) := ⟨_, rfl⟩
  have hdz : (j' - j) * z = M + c := by
    have hdiv := Int.mul_ediv_add_emod (-M) (j' - j)
    rw [hz, hc]
    linear_combination -hdiv
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact Int.emod_nonneg (-M) hd.ne'
  have hcd : c < j' - j := by
    rw [hc]
    exact Int.emod_lt_of_pos (-M) hd
  have hcl : c ≤ (t - j) * l := by omega
  -- Real versions of the integer facts.
  have hE : ((t : ℝ) - j) * ((t : ℝ) - j)⁻¹ = 1 := by
    have hER : (0 : ℝ) < (t : ℝ) - j := by
      have : (j : ℝ) < t := by exact_mod_cast hjt
      linarith
    exact mul_inv_cancel₀ hER.ne'
  have hc0R : (0 : ℝ) ≤ c := by exact_mod_cast hc0
  have hclR : (c : ℝ) ≤ ((t : ℝ) - j) * l := by exact_mod_cast hcl
  have hElR : (0 : ℝ) < ((t : ℝ) - j) * l := by exact_mod_cast mul_pos he hl0
  have hdzR : ((j' : ℝ) - j) * z = ((j' : ℝ) - t) * p + ((t : ℝ) - j) * q + c := by
    rw [hM] at hdz
    exact_mod_cast hdz
  have hjtR : (j : ℝ) < t := by exact_mod_cast hjt
  have htjR : (t : ℝ) < j' := by exact_mod_cast htj'
  -- The point of the top edge at the right horizontal offset.
  have hY : ((q : ℝ) + c * ((t : ℝ) - j)⁻¹, (j' : ℝ)) ∈
      convexHull ℝ (toReal '' (K : Set Pt)) := by
    refine mem_hull_of_weights (toReal_mem_hull hq) (toReal_mem_hull hql)
      (s := ((t : ℝ) - j) * l - c) (r := (c : ℝ)) (by linarith) hc0R (by linarith) ?_
    simp only [toReal_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
    push_cast
    constructor
    · linear_combination ((l : ℝ) * c) * hE
    · ring
  refine ⟨z, mem_of_weights hK (toReal_mem_hull hp) hY (s := (j' : ℝ) - t)
    (r := (t : ℝ) - j) (by linarith) (by linarith) (by linarith) ?_⟩
  simp only [toReal_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
  constructor
  · linear_combination hdzR - (c : ℝ) * hE
  · ring

end HomometricPlanarLatticeConvexSets
