/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HomometricPlanarLatticeConvexSets.Defs
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Topology

set_option autoImplicit false

/-!
# Support infrastructure for quotients of generating functions

Shared lemmas about `ℤ[ℤ²]` (`LPoly`) used by the quotient positivity proofs:

* coefficients of `genFun K` and of `H * genFun T` (the convolution
  `∑_{t ∈ T} H(q - t)`), and the split of a sum over `trapezoid k l` into its
  two rows;
* the Newton bound (`exists_coeff_mul_ne_zero_ge`): for every additive real
  form `φ`, some point of `supp (H * G)` has `φ ≥ φ s + φ t` for any
  `s ∈ supp H`, `t ∈ supp G` (initial forms multiply; ties are broken
  lexicographically);
* Lemma 1 (`tile_mem`): if `K` is lattice-convex and `f_K = H f_T`, then
  `supp H + T ⊆ K`;
* Lemma 2 (`flip_zero_one`): if `f_K = H f_T`, every coefficient of
  `H * f_{u - T}` is `0` or `1`;
* one-dimensional window sums `win n f i = f i + … + f (i - n + 1)`, the
  descent lemma behind Lemma 3, a bounding box for the support of `H`, and the
  row form of `H * f_{T_{k,l}}`.
-/

@[expose] public noncomputable section

namespace HomometricPlanarLatticeConvexSets

open scoped BigOperators
open AddMonoidAlgebra

/-! ### Coefficients of generating functions and of products -/

theorem coeff_genFun_ite (K : Finset Pt) (q : Pt) :
    (genFun K).coeff q = if q ∈ K then 1 else 0 := by
  unfold genFun
  rw [coeff_sum, Finsupp.finsetSum_apply]
  simp [coeff_single, Finsupp.single_apply]

theorem coeff_mul_sum_single {ι : Type*} (H : LPoly) (s : Finset ι) (g : ι → Pt)
    (q : Pt) :
    (H * ∑ i ∈ s, single (g i) (1 : ℤ)).coeff q = ∑ i ∈ s, H.coeff (q - g i) := by
  rw [Finset.mul_sum, coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_mul_single_apply, mul_one, sub_eq_add_neg]

/-- The convolution formula `(H f_T)(q) = ∑_{t ∈ T} H(q - t)`. -/
theorem coeff_mul_genFun (H : LPoly) (T : Finset Pt) (q : Pt) :
    (H * genFun T).coeff q = ∑ t ∈ T, H.coeff (q - t) :=
  coeff_mul_sum_single H T id q

/-- A sum over `T_{k,l}` is the sum over its two rows. -/
theorem sum_trapezoid {M : Type*} [AddCommMonoid M] (k l : ℕ) (F : Pt → M) :
    ∑ t ∈ trapezoid k l, F t =
      ∑ a ∈ Finset.range (k + 1), F ((a : ℤ), 0) +
        ∑ a ∈ Finset.range (l + 1), F ((a : ℤ), 1) := by
  have hdisj : Disjoint ((Finset.range (k + 1)).image (fun i : ℕ => ((i : ℤ), (0 : ℤ))))
      ((Finset.range (l + 1)).image (fun i : ℕ => ((i : ℤ), (1 : ℤ)))) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    simp only [Finset.mem_image] at hp hq
    obtain ⟨a, _, rfl⟩ := hp
    obtain ⟨b, _, hb⟩ := hq
    simp at hb
  unfold trapezoid
  rw [Finset.sum_union hdisj, Finset.sum_image (by intro a _ b _ hab; simpa using hab),
    Finset.sum_image (by intro a _ b _ hab; simpa using hab)]

theorem mem_trapezoid_row0 {k l a : ℕ} (ha : a ≤ k) : ((a : ℤ), (0 : ℤ)) ∈ trapezoid k l := by
  unfold trapezoid
  exact Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr (by omega), rfl⟩)

theorem mem_trapezoid_row1 {k l a : ℕ} (ha : a ≤ l) : ((a : ℤ), (1 : ℤ)) ∈ trapezoid k l := by
  unfold trapezoid
  exact Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr (by omega), rfl⟩)

/-! ### The Newton bound and Lemma 1 -/

/-- Tie-breaking key: a real form first, then the lexicographic order of `ℤ²`. -/
def newtonKey (φ : Pt → ℝ) (p : Pt) : Lex (ℝ × Lex (ℤ × ℤ)) := toLex (φ p, toLex p)

/-- **Newton bound.** For an additive real form `φ`, `s ∈ supp H` and
`t ∈ supp G`, some point `p ∈ supp (H G)` has `φ s + φ t ≤ φ p`. -/
theorem exists_coeff_mul_ne_zero_ge (φ : Pt → ℝ) (hφ : ∀ p q, φ (p + q) = φ p + φ q)
    (H G : LPoly) {s t : Pt} (hs : H.coeff s ≠ 0) (ht : G.coeff t ≠ 0) :
    ∃ p, (H * G).coeff p ≠ 0 ∧ φ s + φ t ≤ φ p := by
  have hinj : Function.Injective (newtonKey φ) := by
    intro p q hpq
    have := congrArg (fun x => (ofLex x).2) hpq
    simpa [newtonKey] using this
  have hadd : ∀ p q, newtonKey φ (p + q) = newtonKey φ p + newtonKey φ q := by
    intro p q
    simp only [newtonKey]
    rw [hφ]
    rfl
  have hfst : ∀ p q, newtonKey φ p ≤ newtonKey φ q → φ p ≤ φ q := by
    intro p q hpq
    rw [Prod.Lex.le_iff] at hpq
    simp only [newtonKey, ofLex_toLex] at hpq
    rcases hpq with h | ⟨h, _⟩
    · exact h.le
    · exact h.le
  obtain ⟨s₀, hs₀, hs₀max⟩ := H.coeff.support.exists_max_image (newtonKey φ)
    ⟨s, Finsupp.mem_support_iff.mpr hs⟩
  obtain ⟨t₀, ht₀, ht₀max⟩ := G.coeff.support.exists_max_image (newtonKey φ)
    ⟨t, Finsupp.mem_support_iff.mpr ht⟩
  refine ⟨s₀ + t₀, ?_, ?_⟩
  · rw [coeff_mul_apply_left, Finsupp.sum, Finset.sum_eq_single s₀]
    · rw [neg_add_cancel_left]
      exact mul_ne_zero (Finsupp.mem_support_iff.mp hs₀) (Finsupp.mem_support_iff.mp ht₀)
    · intro a ha hne
      have hlt : newtonKey φ a < newtonKey φ s₀ :=
        lt_of_le_of_ne (hs₀max a ha) (hinj.ne hne)
      have hb : G.coeff (-a + (s₀ + t₀)) = 0 := by
        by_contra hb
        have hle : newtonKey φ (-a + (s₀ + t₀)) ≤ newtonKey φ t₀ :=
          ht₀max _ (Finsupp.mem_support_iff.mpr hb)
        have h2 := add_lt_add_of_lt_of_le hlt hle
        rw [← hadd, ← hadd, add_neg_cancel_left] at h2
        exact lt_irrefl _ h2
      rw [hb, mul_zero]
    · intro h
      exact absurd hs₀ h
  · rw [hφ]
    have h1 := hfst _ _ (hs₀max s (Finsupp.mem_support_iff.mpr hs))
    have h2 := hfst _ _ (ht₀max t (Finsupp.mem_support_iff.mpr ht))
    linarith

/-- **Lemma 1** (every tile of a signed tiling lies in `K`). If `K` is
lattice-convex and `f_K = H f_T`, then `s + t ∈ K` for `s ∈ supp H`, `t ∈ T`. -/
theorem tile_mem {K T : Finset Pt} (hK : LatticeConvex K) {H : LPoly}
    (hH : genFun K = H * genFun T) {s t : Pt} (hs : H.coeff s ≠ 0) (ht : t ∈ T) :
    s + t ∈ K := by
  apply hK
  by_contra hout
  have hcl : IsClosed (convexHull ℝ (toReal '' (K : Set Pt))) :=
    (Set.Finite.isCompact_convexHull ℝ (K.finite_toSet.image toReal)).isClosed
  obtain ⟨f, u, hfX, hfu⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hcl hout
  have htoReal : ∀ p q : Pt, toReal (p + q) = toReal p + toReal q := by
    intro p q
    simp [toReal]
  have hφ : ∀ p q : Pt, f (toReal (p + q)) = f (toReal p) + f (toReal q) := by
    intro p q
    rw [htoReal, map_add]
  have ht' : (genFun T).coeff t ≠ 0 := by
    simp [coeff_genFun_ite, ht]
  obtain ⟨p, hp, hle⟩ :=
    exists_coeff_mul_ne_zero_ge (fun p => f (toReal p)) hφ H (genFun T) hs ht'
  rw [← hH, coeff_genFun_ite] at hp
  have hpK : p ∈ K := by
    by_contra hpK
    exact hp (by simp [hpK])
  have hpX : toReal p ∈ convexHull ℝ (toReal '' (K : Set Pt)) :=
    subset_convexHull ℝ _ ⟨p, hpK, rfl⟩
  have h1 := hfX _ hpX
  have h2 := hφ s t
  linarith

/-! ### Lemma 2: the flipped product is `0/1` -/

/-- The reflection `p ↦ -p` as a ring endomorphism of `ℤ[ℤ²]`. -/
def reflRingHom : LPoly →+* LPoly := mapDomainRingHom ℤ (negAddMonoidHom : Pt →+ Pt)

theorem refl_eq_reflRingHom (f : LPoly) : refl f = reflRingHom f := rfl

theorem coeff_reflRingHom (f : LPoly) (q : Pt) : (reflRingHom f).coeff q = f.coeff (-q) := by
  rw [← refl_eq_reflRingHom, refl, coeff_mapDomain]
  have := Finsupp.mapDomain_apply_of_injective (neg_injective : Function.Injective (Neg.neg : Pt → Pt)) f.coeff (-q)
  rwa [neg_neg] at this

theorem reflRingHom_single (p : Pt) (r : ℤ) : reflRingHom (single p r) = single (-p) r := by
  rw [← refl_eq_reflRingHom, refl, mapDomain_single]

/-- The augmentation `f ↦ ∑_q f(q)`. -/
def augAlg : LPoly →ₐ[ℤ] ℤ := AddMonoidAlgebra.lift ℤ ℤ Pt 1

theorem augAlg_apply (f : LPoly) : augAlg f = ∑ q ∈ f.coeff.support, f.coeff q := by
  rw [augAlg, lift_apply, Finsupp.sum]
  simp

theorem augAlg_single (p : Pt) (r : ℤ) : augAlg (single p r) = r := by
  rw [augAlg, lift_single]
  simp

theorem coeff_mul_reflRingHom_zero (f g : LPoly) :
    (f * reflRingHom g).coeff 0 = ∑ q ∈ f.coeff.support, f.coeff q * g.coeff q := by
  rw [coeff_mul_apply_left, Finsupp.sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [coeff_reflRingHom, add_zero, neg_neg]

/-- **Lemma 2** (the flipped product is a set). If `f_K = H f_T`, then for every
`u` the coefficients `∑_{t ∈ T} H(q - (u - t))` of `H f_{u - T}` are `0` or `1`. -/
theorem flip_zero_one (K T : Finset Pt) (H : LPoly) (hH : genFun K = H * genFun T)
    (u q : Pt) :
    ∑ t ∈ T, H.coeff (q - (u - t)) = 0 ∨ ∑ t ∈ T, H.coeff (q - (u - t)) = 1 := by
  obtain ⟨X, hXdef⟩ : ∃ X : LPoly, X = ∑ t ∈ T, single (u - t) (1 : ℤ) := ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P : LPoly, P = H * X := ⟨_, rfl⟩
  have hP : ∀ q, P.coeff q = ∑ t ∈ T, H.coeff (q - (u - t)) := fun q => by
    rw [hPdef, hXdef]
    exact coeff_mul_sum_single H T (fun t => u - t) q
  rw [← hP]
  have hrr : ∀ f : LPoly, reflRingHom (reflRingHom f) = f := by
    intro f
    ext q
    rw [coeff_reflRingHom, coeff_reflRingHom, neg_neg]
  have hX : X = single u (1 : ℤ) * reflRingHom (genFun T) := by
    rw [hXdef, genFun, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [reflRingHom_single, single_mul_single, mul_one, sub_eq_add_neg]
  have hinv : (single u (1 : ℤ) : LPoly) * single (-u) 1 = 1 := by
    rw [single_mul_single, add_neg_cancel, mul_one, one_def]
  have h1 : reflRingHom X = single (-u) (1 : ℤ) * genFun T := by
    rw [hX, map_mul, hrr, reflRingHom_single]
  have h2 : X * reflRingHom X = genFun T * reflRingHom (genFun T) := by
    rw [h1, hX]
    calc single u (1 : ℤ) * reflRingHom (genFun T) * (single (-u) (1 : ℤ) * genFun T)
        = (single u (1 : ℤ) * single (-u) 1) * (genFun T * reflRingHom (genFun T)) := by ring
      _ = genFun T * reflRingHom (genFun T) := by rw [hinv, one_mul]
  have hsq : P * reflRingHom P = genFun K * reflRingHom (genFun K) := by
    rw [hPdef, hH, map_mul, map_mul]
    calc H * X * (reflRingHom H * reflRingHom X) = (H * reflRingHom H) * (X * reflRingHom X) := by ring
      _ = (H * reflRingHom H) * (genFun T * reflRingHom (genFun T)) := by rw [h2]
      _ = H * genFun T * (reflRingHom H * reflRingHom (genFun T)) := by ring
  have haugX : augAlg X = augAlg (genFun T) := by
    rw [hXdef, genFun, map_sum, map_sum]
    simp only [augAlg_single]
  have haug : augAlg P = augAlg (genFun K) := by
    rw [hPdef, map_mul, haugX, ← map_mul, ← hH]
  have h01K : ∀ q, (genFun K).coeff q * (genFun K).coeff q = (genFun K).coeff q := by
    intro q
    rw [coeff_genFun_ite]
    split_ifs <;> norm_num
  have hS2P : ∑ q ∈ P.coeff.support, P.coeff q * P.coeff q =
      ∑ q ∈ P.coeff.support, P.coeff q := by
    calc ∑ q ∈ P.coeff.support, P.coeff q * P.coeff q = (P * reflRingHom P).coeff 0 :=
          (coeff_mul_reflRingHom_zero P P).symm
      _ = (genFun K * reflRingHom (genFun K)).coeff 0 := by rw [hsq]
      _ = ∑ q ∈ (genFun K).coeff.support, (genFun K).coeff q * (genFun K).coeff q :=
          coeff_mul_reflRingHom_zero _ _
      _ = ∑ q ∈ (genFun K).coeff.support, (genFun K).coeff q :=
          Finset.sum_congr rfl fun q _ => h01K q
      _ = augAlg (genFun K) := (augAlg_apply _).symm
      _ = augAlg P := haug.symm
      _ = ∑ q ∈ P.coeff.support, P.coeff q := augAlg_apply P
  have hzero : ∑ q ∈ P.coeff.support, P.coeff q * (P.coeff q - 1) = 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hS2P, sub_self]
  have hnn : ∀ q ∈ P.coeff.support, 0 ≤ P.coeff q * (P.coeff q - 1) := by
    intro q _
    rcases le_or_gt (P.coeff q) 0 with h | h
    · nlinarith
    · have h' : 1 ≤ P.coeff q := h
      nlinarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero
  by_cases hq : q ∈ P.coeff.support
  · rcases mul_eq_zero.mp (hall q hq) with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · exact Or.inl (Finsupp.notMem_support_iff.mp hq)

/-! ### Window sums and descent -/

/-- The backward window sum `f i + f (i - 1) + … + f (i - n + 1)`. -/
def win (n : ℕ) (f : ℤ → ℤ) (i : ℤ) : ℤ := ∑ a ∈ Finset.range n, f (i - a)

theorem win_zero (f : ℤ → ℤ) (i : ℤ) : win 0 f i = 0 := by
  simp [win]

theorem win_succ (n : ℕ) (f : ℤ → ℤ) (i : ℤ) : win (n + 1) f i = win n f i + f (i - n) := by
  simp only [win, Finset.sum_range_succ]

theorem win_succ' (n : ℕ) (f : ℤ → ℤ) (i : ℤ) :
    win (n + 1) f i = f i + win n f (i - 1) := by
  unfold win
  rw [Finset.sum_range_succ']
  have e : ∀ a : ℕ, f (i - ((a + 1 : ℕ) : ℤ)) = f (i - 1 - (a : ℤ)) := fun a => by
    congr 1
    push_cast
    ring
  simp only [e, Nat.cast_zero, sub_zero]
  ring

theorem win_add (m n : ℕ) (f : ℤ → ℤ) (i : ℤ) :
    win (m + n) f i = win m f i + win n f (i - m) := by
  unfold win
  rw [Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  push_cast
  ring

theorem win_nonneg {n : ℕ} {f : ℤ → ℤ} {i : ℤ} (h : ∀ p, i - n < p → p ≤ i → 0 ≤ f p) :
    0 ≤ win n f i := by
  unfold win
  refine Finset.sum_nonneg fun a ha => h _ ?_ ?_
  · have := Finset.mem_range.mp ha
    omega
  · omega

theorem win_eq_zero {n : ℕ} {f : ℤ → ℤ} {i : ℤ} (h : ∀ p, i - n < p → p ≤ i → f p = 0) :
    win n f i = 0 := by
  unfold win
  refine Finset.sum_eq_zero fun a ha => h _ ?_ ?_
  · have := Finset.mem_range.mp ha
    omega
  · omega

theorem le_win {n : ℕ} {f : ℤ → ℤ} {i p : ℤ} (h : ∀ q, i - n < q → q ≤ i → 0 ≤ f q)
    (hp₁ : i - n < p) (hp₂ : p ≤ i) : f p ≤ win n f i := by
  unfold win
  have hmem : (i - p).toNat ∈ Finset.range n := by
    rw [Finset.mem_range]
    omega
  have hval : i - ((i - p).toNat : ℤ) = p := by omega
  calc f p = f (i - ((i - p).toNat : ℤ)) := by rw [hval]
    _ ≤ ∑ a ∈ Finset.range n, f (i - a) :=
      Finset.single_le_sum (f := fun a : ℕ => f (i - a))
        (fun a ha => h _ (by have := Finset.mem_range.mp ha; omega) (by omega)) hmem

theorem exists_ne_zero_of_win_ne_zero {n : ℕ} {f : ℤ → ℤ} {i : ℤ} (h : win n f i ≠ 0) :
    ∃ a : ℕ, a < n ∧ f (i - a) ≠ 0 := by
  unfold win at h
  obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨a, Finset.mem_range.mp ha, hne⟩

/-- A forward window sum is a backward window sum ending at its last point. -/
theorem sum_range_add_eq_win (n : ℕ) (f : ℤ → ℤ) (x : ℤ) :
    ∑ a ∈ Finset.range (n + 1), f (x + a) = win (n + 1) f (x + n) := by
  unfold win
  rw [← Finset.sum_range_reflect (fun a : ℕ => f (x + a)) (n + 1)]
  refine Finset.sum_congr rfl fun a ha => ?_
  have := Finset.mem_range.mp ha
  show f (x + ((n + 1 - 1 - a : ℕ) : ℤ)) = f (x + n - a)
  congr 1
  omega

/-- The descent behind Lemma 3: a sequence that, while negative, does not
increase, and that vanishes somewhere, starts nonnegative. -/
theorem nonneg_of_descent (w : ℕ → ℤ) (hstep : ∀ n, w n < 0 → w (n + 1) ≤ w n)
    (hzero : ∃ n, w n = 0) : 0 ≤ w 0 := by
  by_contra h0
  have h : w 0 < 0 := lt_of_not_ge h0
  have hle : ∀ n, w n ≤ w 0 := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact (hstep n (lt_of_le_of_lt ih h)).trans ih
  obtain ⟨n, hn⟩ := hzero
  have := hle n
  omega

/-- A bounding box for the support of `H`. -/
theorem exists_coeff_bound (H : LPoly) :
    ∃ M : ℤ, ∀ p : Pt, H.coeff p ≠ 0 → -M ≤ p.1 ∧ p.1 ≤ M ∧ -M ≤ p.2 ∧ p.2 ≤ M := by
  refine ⟨∑ p ∈ H.coeff.support, (|p.1| + |p.2|), fun p hp => ?_⟩
  have hle : |p.1| + |p.2| ≤ ∑ q ∈ H.coeff.support, (|q.1| + |q.2|) :=
    Finset.single_le_sum (f := fun q : Pt => |q.1| + |q.2|)
      (fun q _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finsupp.mem_support_iff.mpr hp)
  have h1 := abs_nonneg p.1
  have h2 := abs_nonneg p.2
  have h3 := le_abs_self p.1
  have h4 := neg_abs_le p.1
  have h5 := le_abs_self p.2
  have h6 := neg_abs_le p.2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- `H` is the generating function of its support when its coefficients are `0/1`. -/
theorem eq_genFun_support (H : LPoly) (h : ∀ p, H.coeff p = 0 ∨ H.coeff p = 1) :
    H = genFun H.coeff.support := by
  ext q
  rw [coeff_genFun_ite]
  by_cases hq : q ∈ H.coeff.support
  · simp only [hq, ↓reduceIte]
    rcases h q with h0 | h1
    · exact absurd h0 (Finsupp.mem_support_iff.mp hq)
    · exact h1
  · simp only [hq, ↓reduceIte]
    exact Finsupp.notMem_support_iff.mp hq

/-! ### Rows -/

/-- Row `j` of `H`: the coefficient of `x^i y^j` as a function of `i`. -/
def rowFn (H : LPoly) (j i : ℤ) : ℤ := H.coeff (i, j)

/-- Row form of `H f_{T_{k,l}}`: `K_j = [k+1]_x H_j + [l+1]_x H_{j-1}`. -/
theorem coeff_mul_trapezoid (H : LPoly) (k l : ℕ) (i j : ℤ) :
    (H * genFun (trapezoid k l)).coeff (i, j) =
      win (k + 1) (rowFn H j) i + win (l + 1) (rowFn H (j - 1)) i := by
  rw [coeff_mul_genFun, sum_trapezoid]
  simp [win, rowFn]

/-- Row form of the flipped product `H f_{u - T_{k,l}}` at `u = (u₁, u₂)`. -/
theorem sum_flip_trapezoid (H : LPoly) (k l : ℕ) (u₁ u₂ i j : ℤ) :
    ∑ t ∈ trapezoid k l, H.coeff ((i, j) - ((u₁, u₂) - t)) =
      win (k + 1) (rowFn H (j - u₂)) (i - u₁ + k) +
        win (l + 1) (rowFn H (j - u₂ + 1)) (i - u₁ + l) := by
  rw [sum_trapezoid]
  have e1 : ∀ a : ℕ, H.coeff ((i, j) - ((u₁, u₂) - ((a : ℤ), (0 : ℤ)))) =
      rowFn H (j - u₂) (i - u₁ + a) := by
    intro a
    simp only [rowFn, Prod.mk_sub_mk]
    congr 1
    rw [Prod.mk.injEq]
    constructor <;> ring
  have e2 : ∀ a : ℕ, H.coeff ((i, j) - ((u₁, u₂) - ((a : ℤ), (1 : ℤ)))) =
      rowFn H (j - u₂ + 1) (i - u₁ + a) := by
    intro a
    simp only [rowFn, Prod.mk_sub_mk]
    congr 1
    rw [Prod.mk.injEq]
    constructor <;> ring
  simp only [e1, e2, sum_range_add_eq_win]

end HomometricPlanarLatticeConvexSets
