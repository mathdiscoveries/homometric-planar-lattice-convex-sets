/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HomometricPlanarLatticeConvexSets.Defs
public import HomometricPlanarLatticeConvexSets.Support
public import HomometricPlanarLatticeConvexSets.RowConvex

set_option autoImplicit false

/-!
# Tile packing and alternation facts for AL12 Corollary 2.6

From `f_K = f_S f_{T_{k,l}}` and `f_L = f_S f_{T_{k,l}}*` with `l < k` and `K`
lattice-convex:

* Membership, covering, and disjointness of `T_{k,l}` tiles in `K`
  (`tile_mem0`, `tile_mem1`, `tile_cover`, `tile_dd`, `tile_db`);
* Membership and covering of `-T_{k,l}` tiles in `L`
  (`tileL_mem0`, `tileL_mem1`, `tileL_cover`);
* Alternation of bottom and top tiles along each row of `K` (AL12 Lemma 4.2:
  `no_adj_bottom`, `alt_a`, `alt_b`, `alt_c`, `alt_d`).
-/

@[expose] public noncomputable section

namespace HomometricPlanarLatticeConvexSets

open scoped BigOperators

theorem mem_trapezoid_iff {k l : ℕ} {t : Pt} :
    t ∈ trapezoid k l ↔
      (t.2 = 0 ∧ 0 ≤ t.1 ∧ t.1 ≤ (k : ℤ)) ∨ (t.2 = 1 ∧ 0 ≤ t.1 ∧ t.1 ≤ (l : ℤ)) := by
  rcases t with ⟨a, b⟩
  unfold trapezoid
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro (⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩)
    · exact Or.inl ⟨rfl, by omega, by omega⟩
    · exact Or.inr ⟨rfl, by omega, by omega⟩
  · rintro (⟨rfl, h0, hk⟩ | ⟨rfl, h0, hl⟩)
    · exact Or.inl ⟨a.toNat, by omega, by omega, rfl⟩
    · exact Or.inr ⟨a.toNat, by omega, by omega, rfl⟩

theorem coeff_K_eq {k l : ℕ} {S K : Finset Pt}
    (hKS : genFun K = genFun S * genFun (trapezoid k l)) (q : Pt) :
    (if q ∈ K then (1 : ℤ) else 0) =
      ∑ t ∈ trapezoid k l, if q - t ∈ S then (1 : ℤ) else 0 := by
  have h := congrArg (fun F : LPoly => F.coeff q) hKS
  rw [coeff_genFun_ite, coeff_mul_genFun] at h
  simpa only [coeff_genFun_ite] using h

theorem set_tile_mem {k l : ℕ} {S K : Finset Pt}
    (hKS : genFun K = genFun S * genFun (trapezoid k l))
    {s t : Pt} (hs : s ∈ S) (ht : t ∈ trapezoid k l) : s + t ∈ K := by
  have h := coeff_K_eq hKS (s + t)
  have hge : (1 : ℤ) ≤ ∑ u ∈ trapezoid k l, if s + t - u ∈ S then (1 : ℤ) else 0 := by
    have hnn : ∀ u ∈ trapezoid k l, (0 : ℤ) ≤ if s + t - u ∈ S then 1 else 0 := by
      intro u _; split_ifs <;> omega
    have h1 := Finset.single_le_sum hnn ht
    rw [add_sub_cancel_right, ite_eq_left hs] at h1
    exact h1
  rw [← h] at hge
  by_contra hnot
  rw [ite_eq_right hnot] at hge
  omega

theorem tile_unique {k l : ℕ} {S K : Finset Pt}
    (hKS : genFun K = genFun S * genFun (trapezoid k l))
    {s s' t t' : Pt} (hs : s ∈ S) (hs' : s' ∈ S)
    (ht : t ∈ trapezoid k l) (ht' : t' ∈ trapezoid k l)
    (heq : s + t = s' + t') : s = s' ∧ t = t' := by
  have htt : t = t' := by
    by_contra hne
    have hsub : ({t, t'} : Finset Pt) ⊆ trapezoid k l := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
    have hnn : ∀ u ∈ trapezoid k l, (0 : ℤ) ≤ if s + t - u ∈ S then 1 else 0 := by
      intro u _; split_ifs <;> omega
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u hu _ => hnn u hu)
    have hsub' : s + t - t' = s' := by rw [heq, add_sub_cancel_right]
    rw [Finset.sum_pair hne, add_sub_cancel_right, ite_eq_left hs, hsub', ite_eq_left hs'] at hle
    have hK := coeff_K_eq hKS (s + t)
    rw [← hK] at hle
    split_ifs at hle <;> omega
  subst htt
  exact ⟨add_right_cancel heq, rfl⟩

theorem tile_mem0 {k l : ℕ} {S K : Finset Pt}
    (hKS : genFun K = genFun S * genFun (trapezoid k l))
    {x h t : ℤ} (hs : (x, h) ∈ S) (ht0 : 0 ≤ t) (htk : t ≤ (k : ℤ)) :
    (x + t, h) ∈ K := by
  have hm := set_tile_mem hKS hs (mem_trapezoid_iff (t := (t, 0)).mpr (Or.inl ⟨rfl, ht0, htk⟩))
  simpa only [Prod.mk_add_mk, add_zero] using hm

theorem tile_mem1 {k l : ℕ} {S K : Finset Pt}
    (hKS : genFun K = genFun S * genFun (trapezoid k l))
    {x h t : ℤ} (hs : (x, h) ∈ S) (ht0 : 0 ≤ t) (htl : t ≤ (l : ℤ)) :
    (x + t, h + 1) ∈ K := by
  have hm := set_tile_mem hKS hs (mem_trapezoid_iff (t := (t, 1)).mpr (Or.inr ⟨rfl, ht0, htl⟩))
  simpa only [Prod.mk_add_mk] using hm

theorem tile_cover {k l : ℕ} {S K : Finset Pt}
    (hKS : genFun K = genFun S * genFun (trapezoid k l))
    {z h : ℤ} (hK : (z, h) ∈ K) :
    (∃ x : ℤ, (x, h) ∈ S ∧ x ≤ z ∧ z ≤ x + k) ∨
      (∃ x : ℤ, (x, h - 1) ∈ S ∧ x ≤ z ∧ z ≤ x + l) := by
  have heq := coeff_K_eq hKS (z, h)
  rw [ite_eq_left hK] at heq
  have hne : (∑ t ∈ trapezoid k l, if (z, h) - t ∈ S then (1 : ℤ) else 0) ≠ 0 := by omega
  obtain ⟨t, ht, htnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hs : (z, h) - t ∈ S := by
    by_contra hnot
    rw [ite_eq_right hnot] at htnz
    exact htnz rfl
  rcases mem_trapezoid_iff.mp ht with ⟨ht2, h0, hk⟩ | ⟨ht2, h0, hl⟩
  · left
    refine ⟨z - t.1, ?_, by omega, by omega⟩
    have hp : (z - t.1, h) = (z, h) - t := Prod.ext rfl (by simp [ht2])
    rwa [hp]
  · right
    refine ⟨z - t.1, ?_, by omega, by omega⟩
    have hp : (z - t.1, h - 1) = (z, h) - t := Prod.ext rfl (by simp [ht2])
    rwa [hp]

theorem tile_dd {k l : ℕ} {S K : Finset Pt}
    (hKS : genFun K = genFun S * genFun (trapezoid k l))
    {x x' h : ℤ} (hx : (x, h) ∈ S) (hx' : (x', h) ∈ S) (hlt : x < x') :
    x + k < x' := by
  by_contra hle
  have ht1 : (x' - x, (0 : ℤ)) ∈ trapezoid k l :=
    mem_trapezoid_iff.mpr (Or.inl ⟨rfl, by omega, by omega⟩)
  have ht2 : ((0 : ℤ), (0 : ℤ)) ∈ trapezoid k l :=
    mem_trapezoid_iff.mpr (Or.inl ⟨rfl, le_rfl, by omega⟩)
  have heq : (x, h) + (x' - x, (0 : ℤ)) = (x', h) + ((0 : ℤ), (0 : ℤ)) :=
    Prod.ext (by dsimp; omega) rfl
  have hu := (tile_unique hKS hx hx' ht1 ht2 heq).1
  simp only [Prod.mk.injEq] at hu
  omega

theorem tile_db {k l : ℕ} {S K : Finset Pt}
    (hKS : genFun K = genFun S * genFun (trapezoid k l))
    {x y h : ℤ} (hx : (x, h) ∈ S) (hy : (y, h - 1) ∈ S) :
    x + k < y ∨ y + l < x := by
  by_contra hnot
  rw [not_or] at hnot
  obtain ⟨h1, h2⟩ := hnot
  have h1' : y ≤ x + k := by omega
  have h2' : x ≤ y + l := by omega
  let z := max x y
  have ht1 : (z - x, (0 : ℤ)) ∈ trapezoid k l :=
    mem_trapezoid_iff.mpr (Or.inl ⟨rfl, by omega, by omega⟩)
  have ht2 : (z - y, (1 : ℤ)) ∈ trapezoid k l :=
    mem_trapezoid_iff.mpr (Or.inr ⟨rfl, by omega, by omega⟩)
  have heq : (x, h) + (z - x, (0 : ℤ)) = (y, h - 1) + (z - y, (1 : ℤ)) := by
    simp only [Prod.mk_add_mk, Prod.mk.injEq]; constructor <;> omega
  have hu := (tile_unique hKS hx hy ht1 ht2 heq).2
  simp only [Prod.mk.injEq] at hu
  omega

/-! ### Tile facts for `L = S ⊕ (-T)` -/

theorem coeff_L_eq {k l : ℕ} {S L : Finset Pt}
    (hLS : genFun L = genFun S * refl (genFun (trapezoid k l))) (q : Pt) :
    (if q ∈ L then (1 : ℤ) else 0) =
      ∑ t ∈ trapezoid k l, if q + t ∈ S then (1 : ℤ) else 0 := by
  have hrefl : refl (genFun (trapezoid k l)) =
      ∑ t ∈ trapezoid k l, AddMonoidAlgebra.single (-t) (1 : ℤ) := by
    rw [refl_eq_reflRingHom, genFun, map_sum]
    refine Finset.sum_congr rfl fun t _ => reflRingHom_single t 1
  have h := congrArg (fun F : LPoly => F.coeff q) hLS
  rw [coeff_genFun_ite, hrefl, coeff_mul_sum_single] at h
  simpa only [sub_neg_eq_add, coeff_genFun_ite] using h

theorem tileL_mem {k l : ℕ} {S L : Finset Pt}
    (hLS : genFun L = genFun S * refl (genFun (trapezoid k l)))
    {s t : Pt} (hs : s ∈ S) (ht : t ∈ trapezoid k l) : s - t ∈ L := by
  have h := coeff_L_eq hLS (s - t)
  have hge : (1 : ℤ) ≤ ∑ u ∈ trapezoid k l, if s - t + u ∈ S then (1 : ℤ) else 0 := by
    have hnn : ∀ u ∈ trapezoid k l, (0 : ℤ) ≤ if s - t + u ∈ S then 1 else 0 := by
      intro u _; split_ifs <;> omega
    have h1 := Finset.single_le_sum hnn ht
    rw [sub_add_cancel, ite_eq_left hs] at h1
    exact h1
  rw [← h] at hge
  by_contra hnot
  rw [ite_eq_right hnot] at hge
  omega

theorem tileL_mem0 {k l : ℕ} {S L : Finset Pt}
    (hLS : genFun L = genFun S * refl (genFun (trapezoid k l)))
    {x h t : ℤ} (hs : (x, h) ∈ S) (ht0 : 0 ≤ t) (htk : t ≤ (k : ℤ)) :
    (x - t, h) ∈ L := by
  have hm := tileL_mem hLS hs (mem_trapezoid_iff (t := (t, 0)).mpr (Or.inl ⟨rfl, ht0, htk⟩))
  simpa only [Prod.mk_sub_mk, sub_zero] using hm

theorem tileL_mem1 {k l : ℕ} {S L : Finset Pt}
    (hLS : genFun L = genFun S * refl (genFun (trapezoid k l)))
    {x h t : ℤ} (hs : (x, h) ∈ S) (ht0 : 0 ≤ t) (htl : t ≤ (l : ℤ)) :
    (x - t, h - 1) ∈ L := by
  have hm := tileL_mem hLS hs (mem_trapezoid_iff (t := (t, 1)).mpr (Or.inr ⟨rfl, ht0, htl⟩))
  simpa only [Prod.mk_sub_mk] using hm

theorem tileL_cover {k l : ℕ} {S L : Finset Pt}
    (hLS : genFun L = genFun S * refl (genFun (trapezoid k l)))
    {z h : ℤ} (hL : (z, h) ∈ L) :
    (∃ x : ℤ, (x, h) ∈ S ∧ x - k ≤ z ∧ z ≤ x) ∨
      (∃ x : ℤ, (x, h + 1) ∈ S ∧ x - l ≤ z ∧ z ≤ x) := by
  have heq := coeff_L_eq hLS (z, h)
  rw [ite_eq_left hL] at heq
  have hne : (∑ t ∈ trapezoid k l, if (z, h) + t ∈ S then (1 : ℤ) else 0) ≠ 0 := by omega
  obtain ⟨t, ht, htnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hs : (z, h) + t ∈ S := by
    by_contra hnot
    rw [ite_eq_right hnot] at htnz
    exact htnz rfl
  rcases mem_trapezoid_iff.mp ht with ⟨ht2, h0, hk⟩ | ⟨ht2, h0, hl⟩
  · left
    refine ⟨z + t.1, ?_, by omega, by omega⟩
    have hp : (z + t.1, h) = (z, h) + t := Prod.ext rfl (by simp [ht2])
    rwa [hp]
  · right
    refine ⟨z + t.1, ?_, by omega, by omega⟩
    have hp : (z + t.1, h + 1) = (z, h) + t := Prod.ext rfl (by simp [ht2])
    rwa [hp]

/-! ### Alternation (AL12 Lemma 4.2) -/

/-- No two bottom tiles in the same row are immediately adjacent. -/
theorem no_adj_bottom {k l : ℕ} (hlk : l < k) {S K : Finset Pt} (hK : LatticeConvex K)
    (hKS : genFun K = genFun S * genFun (trapezoid k l))
    {x h : ℤ} (hx : (x, h) ∈ S) : (x + k + 1, h) ∉ S := by
  intro hx'
  have h1 : (x, h + 1) ∈ K := by
    simpa using tile_mem1 hKS hx le_rfl (by omega)
  have h2 : (x + k + 1, h + 1) ∈ K := by
    simpa using tile_mem1 hKS hx' le_rfl (by omega)
  have hmid : (x + l + 1, h + 1) ∈ K :=
    mem_row_between hK h1 h2 (by omega) (by omega)
  rcases tile_cover hKS hmid with ⟨u, hu, hu1, hu2⟩ | ⟨y, hy, hy1, hy2⟩
  · have hdb1 := tile_db hKS hu (by simpa using hx)
    have hu_eq : u = x + l + 1 := by omega
    subst hu_eq
    have hdb2 := tile_db hKS hu (by simpa using hx')
    omega
  · have hy' : (y, h) ∈ S := by simpa using hy
    rcases lt_trichotomy y x with hlt | rfl | hgt
    · have := tile_dd hKS hy' hx hlt
      omega
    · omega
    · have := tile_dd hKS hx hy' hgt
      omega

/-- Alternation (a): a point immediately to the right of a bottom tile starts a top tile. -/
theorem alt_a {k l : ℕ} (hlk : l < k) {S K : Finset Pt} (hK : LatticeConvex K)
    (hKS : genFun K = genFun S * genFun (trapezoid k l))
    {x h : ℤ} (hx : (x, h) ∈ S) (hmem : (x + k + 1, h) ∈ K) :
    (x + k + 1, h - 1) ∈ S := by
  rcases tile_cover hKS hmem with ⟨x', hx', h1, h2⟩ | ⟨y, hy, h1, h2⟩
  · have hlt : x < x' := by omega
    have hdd := tile_dd hKS hx hx' hlt
    have heq : x' = x + k + 1 := by omega
    subst heq
    exact absurd hx' (no_adj_bottom hlk hK hKS hx)
  · have hdb := tile_db hKS hx hy
    have heq : y = x + k + 1 := by omega
    rwa [← heq]

/-- Alternation (b): a point immediately to the right of a top tile starts a bottom tile. -/
theorem alt_b {k l : ℕ} (hlk : l < k) {S K : Finset Pt}
    (hKS : genFun K = genFun S * genFun (trapezoid k l))
    {y h : ℤ} (hy : (y, h - 1) ∈ S) (hmem : (y + l + 1, h) ∈ K) :
    (y + l + 1, h) ∈ S := by
  rcases tile_cover hKS hmem with ⟨x, hx, h1, h2⟩ | ⟨y', hy', h1, h2⟩
  · have hdb := tile_db hKS hx hy
    have heq : x = y + l + 1 := by omega
    rwa [← heq]
  · rcases lt_trichotomy y' y with hlt | rfl | hgt
    · have := tile_dd hKS hy' hy hlt
      omega
    · omega
    · have := tile_dd hKS hy hy' hgt
      omega

/-- Alternation (c): a point immediately to the left of a bottom tile ends a top tile. -/
theorem alt_c {k l : ℕ} (hlk : l < k) {S K : Finset Pt} (hK : LatticeConvex K)
    (hKS : genFun K = genFun S * genFun (trapezoid k l))
    {x h : ℤ} (hx : (x, h) ∈ S) (hmem : (x - 1, h) ∈ K) :
    (x - l - 1, h - 1) ∈ S := by
  rcases tile_cover hKS hmem with ⟨x', hx', h1, h2⟩ | ⟨y, hy, h1, h2⟩
  · have hlt : x' < x := by omega
    have hdd := tile_dd hKS hx' hx hlt
    have heq : x' + k + 1 = x := by omega
    have hx'' : (x' + k + 1, h) ∈ S := by rwa [heq]
    exact absurd hx'' (no_adj_bottom hlk hK hKS hx')
  · have hdb := tile_db hKS hx hy
    have heq : y = x - l - 1 := by omega
    rwa [← heq]

/-- Alternation (d): a point immediately to the left of a top tile ends a bottom tile. -/
theorem alt_d {k l : ℕ} (hlk : l < k) {S K : Finset Pt}
    (hKS : genFun K = genFun S * genFun (trapezoid k l))
    {y h : ℤ} (hy : (y, h - 1) ∈ S) (hmem : (y - 1, h) ∈ K) :
    (y - k - 1, h) ∈ S := by
  rcases tile_cover hKS hmem with ⟨x, hx, h1, h2⟩ | ⟨y', hy', h1, h2⟩
  · have hdb := tile_db hKS hx hy
    have heq : x = y - k - 1 := by omega
    rwa [← heq]
  · have hlt : y' < y := by omega
    have := tile_dd hKS hy' hy hlt
    omega

end HomometricPlanarLatticeConvexSets
