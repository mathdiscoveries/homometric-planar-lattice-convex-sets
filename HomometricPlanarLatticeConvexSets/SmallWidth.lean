/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HomometricPlanarLatticeConvexSets.Defs
public import HomometricPlanarLatticeConvexSets.Support
public import HomometricPlanarLatticeConvexSets.Rows
public import HomometricPlanarLatticeConvexSets.RowConvex
public import HomometricPlanarLatticeConvexSets.Palindrome
public import HomometricPlanarLatticeConvexSets.WidthOne
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Data.Int.GCD

set_option autoImplicit false

/-!
# Pairs of small lattice width (W1.2)

Corollary W1.2: if `K, L` are
homometric lattice-convex sets and `K` has lattice width at most 3, then `L`
is a translate of `K` or of `-K`, or the pair is, up to an automorphism of
`ℤ²` and translations, `(S ⊕ T, S ⊕ (-T))` with `T = T_{n,n-1}`.

`small_width_pairs_of_W1` derives `small_width_pairs` from `width_one_factor`
(an internal reduction whose proof is plugged in at assembly). The steps:

* `ℤ[ℤ²]` is a unique factorization domain, as the localization of
  `ℤ[x, y]` at `x y` (`ufmLPoly`); its units are `± x^c`
  (`isUnit_eq_smul_mono`);
* the Rosenblatt–Seymour factorization `f_K = h₁ h₂`,
  `f_L = ± x^c h₁ h₂*` from `f_K f_K* = f_L f_L*` (`rs_factor`), by the gcd
  argument;
* an automorphism of `ℤ²` turns the width direction into rows
  (`exists_equiv_snd`, `latticeConvex_map`, `SWConcl_of_map`);
* the Newton bound splits the row width `≤ 3` of `K` into row width `≤ 1` of
  `h₁` or of `h₂` (`rows_split`); a width-one `h₁` is handled through
  `(K, -L)` (`SWConcl_of_neg`);
* a factor on one row divides an interval polynomial, so it is palindromic
  up to a monomial (J10's `invert_eq_of_dvd_T_sub_one`) and `L` is a
  translate of `K` (`width_zero`);
* a factor on two rows is `width_one_factor`; its two-row sets are a shear
  of `T_{n,n-1}` or a shear of its row reflection (`genFun_twoRow_long`,
  `genFun_twoRow_short`).
-/

@[expose] public noncomputable section

namespace HomometricPlanarLatticeConvexSets

open scoped BigOperators

/-- Algebraic covariogram equality `f_K f_K* = f_L f_L*`. -/
def HomometricPoly (K L : Finset Pt) : Prop :=
  genFun K * refl (genFun K) = genFun L * refl (genFun L)

/-- Lattice width bound using any nonzero integer linear form. -/
def LatticeWidthLE0 (K : Finset Pt) (w : ℤ) : Prop :=
  ∃ u : Pt, u ≠ 0 ∧ ∀ p ∈ K, ∀ q ∈ K, u.1 * (p.1 - q.1) + u.2 * (p.2 - q.2) ≤ w

/-! ### Integer linear forms and the Newton bound -/

/-- The integer linear form `p ↦ u₁ p₁ + u₂ p₂`. -/
def lin (u p : Pt) : ℤ := u.1 * p.1 + u.2 * p.2

theorem lin_add (u p q : Pt) : lin u (p + q) = lin u p + lin u q := by
  simp only [lin, Prod.fst_add, Prod.snd_add]
  ring

theorem lin_neg_left (u p : Pt) : lin (-u) p = -lin u p := by
  simp only [lin, Prod.fst_neg, Prod.snd_neg]
  ring

/-- Newton bound for an integer form: some point of `supp (H G)` has
`u·p ≥ u·s + u·t`. -/
theorem exists_coeff_mul_lin_ge (u : Pt) (H G : LPoly) {s t : Pt}
    (hs : H.coeff s ≠ 0) (ht : G.coeff t ≠ 0) :
    ∃ p, (H * G).coeff p ≠ 0 ∧ lin u s + lin u t ≤ lin u p := by
  obtain ⟨p, hp, hle⟩ := exists_coeff_mul_ne_zero_ge (fun p => ((lin u p : ℤ) : ℝ))
    (fun p q => by simp only [lin_add, Int.cast_add]) H G hs ht
  exact ⟨p, hp, by exact_mod_cast hle⟩

/-- Newton bound from below: some point of `supp (H G)` has
`u·p ≤ u·s + u·t`. -/
theorem exists_coeff_mul_lin_le (u : Pt) (H G : LPoly) {s t : Pt}
    (hs : H.coeff s ≠ 0) (ht : G.coeff t ≠ 0) :
    ∃ p, (H * G).coeff p ≠ 0 ∧ lin u p ≤ lin u s + lin u t := by
  obtain ⟨p, hp, hle⟩ := exists_coeff_mul_lin_ge (-u) H G hs ht
  refine ⟨p, hp, ?_⟩
  simp only [lin_neg_left] at hle
  linarith

/-! ### Units of `ℤ[ℤ²]` -/

theorem exists_coeff_ne_zero {f : LPoly} (hf : f ≠ 0) : ∃ p, f.coeff p ≠ 0 := by
  obtain ⟨p, hp⟩ :=
    Finsupp.support_nonempty_iff.mpr (fun h => hf (AddMonoidAlgebra.coeff_eq_zero.1 h))
  exact ⟨p, Finsupp.mem_support_iff.mp hp⟩

theorem mono_mul_mono_eq_one {v w : Pt} (h : v + w = 0) : mono v * mono w = 1 := by
  rw [← mono_add, h, mono_zero]

theorem eq_zero_of_coeff_one_ne_zero {p : Pt} (hp : (1 : LPoly).coeff p ≠ 0) : p = 0 := by
  by_contra h
  apply hp
  rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp only [Ne.symm h, ↓reduceIte]

/-- The units of `ℤ[x^{±1}, y^{±1}]` are `± x^c`. -/
theorem isUnit_eq_smul_mono (u : LPoly) (hu : IsUnit u) :
    ∃ (ε : ℤ) (c : Pt), (ε = 1 ∨ ε = -1) ∧ u = ε • mono c := by
  obtain ⟨v, huv⟩ := hu.exists_right_inv
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [zero_mul] at huv
    exact zero_ne_one huv
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [mul_zero] at huv
    exact zero_ne_one huv
  obtain ⟨s, hs⟩ := exists_coeff_ne_zero hu0
  obtain ⟨t, ht⟩ := exists_coeff_ne_zero hv0
  have honly : ∀ s', u.coeff s' ≠ 0 → s' = s := by
    intro s' hs'
    by_contra hne
    obtain ⟨p, hp, hle⟩ := exists_coeff_mul_lin_ge (s - s') u v hs ht
    obtain ⟨q, hq, hle'⟩ := exists_coeff_mul_lin_le (s - s') u v hs' ht
    rw [huv] at hp hq
    have hp0 := eq_zero_of_coeff_one_ne_zero hp
    have hq0 := eq_zero_of_coeff_one_ne_zero hq
    subst hp0 hq0
    have h12 : s.1 ≠ s'.1 ∨ s.2 ≠ s'.2 := by
      by_contra h
      simp only [not_or, ne_eq, not_not] at h
      exact hne (Prod.ext h.1 h.2).symm
    have hpos : 0 < lin (s - s') s - lin (s - s') s' := by
      simp only [lin, Prod.fst_sub, Prod.snd_sub]
      rcases h12 with h | h
      · nlinarith [mul_self_pos.mpr (sub_ne_zero.mpr h), mul_self_nonneg (s.2 - s'.2)]
      · nlinarith [mul_self_pos.mpr (sub_ne_zero.mpr h), mul_self_nonneg (s.1 - s'.1)]
    have h0 : lin (s - s') 0 = 0 := by simp [lin]
    rw [h0] at hle hle'
    linarith
  have hu_eq : u = AddMonoidAlgebra.single s (u.coeff s) := by
    ext q
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hq : s = q
    · subst hq
      simp only [↓reduceIte]
    · simp only [hq, ↓reduceIte]
      by_contra h
      exact hq (honly q h).symm
  have hr : u.coeff s * v.coeff (-s) = 1 := by
    have h1 : (u * v).coeff 0 = 1 := by
      rw [huv, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    rw [hu_eq, AddMonoidAlgebra.coeff_single_mul_apply, add_zero] at h1
    exact h1
  refine ⟨u.coeff s, s, Int.eq_one_or_neg_one_of_mul_eq_one hr, ?_⟩
  ext q
  rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, mono, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  by_cases hq : s = q
  · subst hq
    simp only [↓reduceIte, mul_one]
  · simp only [hq, ↓reduceIte, mul_zero]
    by_contra h
    exact hq (honly q h).symm

/-! ### `ℤ[ℤ²]` is a unique factorization domain -/

/-- Exponent vectors of `ℤ[x, y]` as points of `ℤ²`. -/
def expHom : (Fin 2 →₀ ℕ) →+ Pt where
  toFun f := ((f 0 : ℤ), (f 1 : ℤ))
  map_zero' := by simp
  map_add' f g := by simp

theorem expHom_injective : Function.Injective expHom := by
  intro f g h
  simp only [expHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk.injEq, Nat.cast_inj] at h
  ext i
  fin_cases i
  · exact h.1
  · exact h.2

/-- The inclusion `ℤ[x, y] → ℤ[x^{±1}, y^{±1}]`. -/
def polyHom : MvPolynomial (Fin 2) ℤ →+* LPoly :=
  AddMonoidAlgebra.mapDomainRingHom ℤ expHom

theorem polyHom_injective : Function.Injective polyHom := by
  intro x y h
  simp only [polyHom, AddMonoidAlgebra.mapDomainRingHom_apply] at h
  exact AddMonoidAlgebra.mapDomain_injective expHom_injective h

/-- `ℤ[x^{±1}, y^{±1}]` as a `ℤ[x, y]`-algebra. -/
@[instance_reducible]
def algPoly : Algebra (MvPolynomial (Fin 2) ℤ) LPoly := polyHom.toAlgebra

attribute [local instance] algPoly

/-- The monomial `x y` of `ℤ[x, y]`. -/
def xyPoly : MvPolynomial (Fin 2) ℤ :=
  AddMonoidAlgebra.single (Finsupp.single 0 1 + Finsupp.single 1 1) 1

theorem polyHom_xyPoly : polyHom xyPoly = mono (1, 1) := by
  simp [polyHom, xyPoly, mono, expHom]

/-- `ℤ[x^{±1}, y^{±1}]` is the localization of `ℤ[x, y]` at the powers of `x y`. -/
theorem isLocalization_poly : IsLocalization (Submonoid.powers xyPoly) LPoly := by
  rw [isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨y, n, rfl⟩
    show IsUnit (polyHom (xyPoly ^ n))
    rw [map_pow, polyHom_xyPoly]
    exact (IsUnit.of_mul_eq_one (mono (-1, -1))
      (mono_mul_mono_eq_one (by ext <;> simp))).pow n
  · intro z
    obtain ⟨M, hM⟩ := exists_coeff_bound z
    obtain ⟨N, hN⟩ : ∃ N : ℕ, M ≤ (N : ℤ) := ⟨M.toNat, Int.self_le_toNat M⟩
    have hw : ↑(z * mono ((N : ℤ), (N : ℤ))).coeff.support ⊆ Set.range expHom := by
      intro q hq
      have hq' : (z * mono ((N : ℤ), (N : ℤ))).coeff q ≠ 0 := Finsupp.mem_support_iff.mp hq
      rw [mono, AddMonoidAlgebra.coeff_mul_single_apply, mul_one] at hq'
      obtain ⟨h1, h2, h3, h4⟩ := hM _ hq'
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] at h1 h2 h3 h4
      have e1 : ((q.1.toNat : ℕ) : ℤ) = q.1 := Int.toNat_of_nonneg (by omega)
      have e2 : ((q.2.toNat : ℕ) : ℤ) = q.2 := Int.toNat_of_nonneg (by omega)
      refine ⟨Finsupp.single 0 q.1.toNat + Finsupp.single 1 q.2.toNat, ?_⟩
      simp [expHom, e1, e2]
    refine ⟨⟨AddMonoidAlgebra.comapDomain expHom expHom_injective
      (z * mono ((N : ℤ), (N : ℤ))), ⟨xyPoly ^ N, N, rfl⟩⟩, ?_⟩
    show z * polyHom (xyPoly ^ N) =
      polyHom (AddMonoidAlgebra.comapDomain expHom expHom_injective (z * mono ((N : ℤ), (N : ℤ))))
    rw [map_pow, polyHom_xyPoly, polyHom, AddMonoidAlgebra.mapDomainRingHom_apply,
      AddMonoidAlgebra.mapDomain_comapDomain hw]
    congr 1
    simp only [mono, AddMonoidAlgebra.single_pow, one_pow]
    congr 1
    ext <;> simp
  · intro x y h
    exact ⟨1, by rw [polyHom_injective h]⟩

instance ufmLPoly : UniqueFactorizationMonoid LPoly := by
  have := isLocalization_poly
  exact UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers xyPoly) LPoly

/-! ### The Rosenblatt–Seymour factorization -/

theorem refl_ne_zero {f : LPoly} (hf : f ≠ 0) : refl f ≠ 0 := by
  intro h
  apply hf
  rw [← refl_refl f, h, refl_zero]

/-- **Rosenblatt–Seymour factorization.** If `f_K f_K* = f_L f_L*` and
`f_K ≠ 0`, then `f_K = h₁ h₂` and `f_L = ± x^c h₁ h₂*`. -/
theorem rs_factor (K L : Finset Pt) (hKL : HomometricPoly K L) (hK : genFun K ≠ 0) :
    ∃ (h₁ h₂ : LPoly) (c : Pt) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧ genFun K = h₁ * h₂ ∧
      genFun L = ε • (mono c * (h₁ * refl h₂)) := by
  let _ : GCDMonoid LPoly := UniqueFactorizationMonoid.toGCDMonoid LPoly
  have hFF : genFun K * refl (genFun K) ≠ 0 := mul_ne_zero hK (refl_ne_zero hK)
  set g := gcd (genFun K) (genFun L) with hg
  obtain ⟨a, ha⟩ := gcd_dvd_left (genFun K) (genFun L)
  obtain ⟨b, hb⟩ := gcd_dvd_right (genFun K) (genFun L)
  rw [← hg] at ha hb
  have hg0 : g ≠ 0 := by
    intro h
    apply hK
    rw [ha, h, zero_mul]
  have hrel : IsRelPrime a b := by
    intro d hda hdb
    have h1 : g * d ∣ genFun K := by
      rw [ha]
      exact mul_dvd_mul_left g hda
    have h2 : g * d ∣ genFun L := by
      rw [hb]
      exact mul_dvd_mul_left g hdb
    have h3 : g * d ∣ g * 1 := by
      rw [mul_one, hg]
      exact dvd_gcd h1 h2
    exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left hg0).1 h3)
  have hab : a * refl a = b * refl b := by
    have h := hKL
    unfold HomometricPoly at h
    rw [ha, hb, refl_mul, refl_mul] at h
    have hgg : g * refl g ≠ 0 := mul_ne_zero hg0 (refl_ne_zero hg0)
    apply mul_left_cancel₀ hgg
    linear_combination h
  have h1 : a ∣ refl b := hrel.dvd_of_dvd_mul_left (Dvd.intro _ hab)
  have h2 : b ∣ refl a := hrel.symm.dvd_of_dvd_mul_left (Dvd.intro _ hab.symm)
  have h3 : refl b ∣ a := by
    have := map_dvd reflRingHom h2
    rwa [← refl_eq_reflRingHom, ← refl_eq_reflRingHom, refl_refl] at this
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd h1 h3
  obtain ⟨ε, c, hε, huc⟩ := isUnit_eq_smul_mono (u : LPoly) u.isUnit
  refine ⟨g, a, -c, ε, hε, ha, ?_⟩
  have hb' : b = refl a * (ε • mono (-c)) := by
    rw [← refl_refl b, ← hu, refl_mul, huc, refl_smul, refl_mono]
  rw [hb, hb', mul_smul_comm, mul_smul_comm]
  congr 1
  ring

/-! ### Automorphisms of `ℤ²` acting on `ℤ[ℤ²]` -/

/-- The automorphism `p ↦ (a p₁ + b p₂, c p₁ + d p₂)` of `ℤ²`, `a d - b c = 1`. -/
def unimod (a b c d : ℤ) (h : a * d - b * c = 1) : Pt ≃+ Pt where
  toFun p := (a * p.1 + b * p.2, c * p.1 + d * p.2)
  invFun q := (d * q.1 - b * q.2, -c * q.1 + a * q.2)
  left_inv p := Prod.ext (by dsimp only; linear_combination p.1 * h)
    (by dsimp only; linear_combination p.2 * h)
  right_inv q := Prod.ext (by dsimp only; linear_combination q.1 * h)
    (by dsimp only; linear_combination q.2 * h)
  map_add' p q := Prod.ext (by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (by simp only [Prod.fst_add, Prod.snd_add]; ring)

theorem unimod_apply (a b c d : ℤ) (h : a * d - b * c = 1) (p : Pt) :
    unimod a b c d h p = (a * p.1 + b * p.2, c * p.1 + d * p.2) := rfl

theorem unimod_symm_apply (a b c d : ℤ) (h : a * d - b * c = 1) (q : Pt) :
    (unimod a b c d h).symm q = (d * q.1 - b * q.2, -c * q.1 + a * q.2) := rfl

/-- The shear `(x, y) ↦ (x + t y, y)`. -/
def shear (t : ℤ) : Pt ≃+ Pt := unimod 1 t 0 1 (by ring)

theorem shear_symm_apply (t : ℤ) (q : Pt) : (shear t).symm q = (q.1 - t * q.2, q.2) := by
  simp [shear, unimod_symm_apply]

/-- The shear composed with the row reflection: `(x, y) ↦ (x + t y, -y)`. -/
def flipShear (t : ℤ) : Pt ≃+ Pt where
  toFun p := (p.1 + t * p.2, -p.2)
  invFun q := (q.1 + t * q.2, -q.2)
  left_inv p := Prod.ext (by dsimp only; ring) (by dsimp only; ring)
  right_inv q := Prod.ext (by dsimp only; ring) (by dsimp only; ring)
  map_add' p q := Prod.ext (by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (by simp only [Prod.snd_add]; ring)

theorem flipShear_symm_apply (t : ℤ) (q : Pt) :
    (flipShear t).symm q = (q.1 + t * q.2, -q.2) := rfl

/-- A nonzero integer form is a positive multiple of the second coordinate
after an automorphism of `ℤ²`. -/
theorem exists_equiv_snd (u : Pt) (hu : u ≠ 0) :
    ∃ (e : Pt ≃+ Pt) (g : ℤ), 0 < g ∧ ∀ p, lin u p = g * (e p).2 := by
  obtain ⟨c, hc⟩ := Int.gcd_dvd_left u.1 u.2
  obtain ⟨d, hd⟩ := Int.gcd_dvd_right u.1 u.2
  have hne : u.1 ≠ 0 ∨ u.2 ≠ 0 := by
    by_contra h
    simp only [not_or, ne_eq, not_not] at h
    exact hu (Prod.ext h.1 h.2)
  have hg : 0 < (Int.gcd u.1 u.2 : ℤ) := by exact_mod_cast Int.gcd_pos_iff.mpr hne
  have hbez := Int.gcd_eq_gcd_ab u.1 u.2
  have hcd : c * Int.gcdA u.1 u.2 + d * Int.gcdB u.1 u.2 = 1 := by
    have h1 : (Int.gcd u.1 u.2 : ℤ) * (c * Int.gcdA u.1 u.2 + d * Int.gcdB u.1 u.2) =
        (Int.gcd u.1 u.2 : ℤ) * 1 := by
      linear_combination (-Int.gcdA u.1 u.2) * hc + (-Int.gcdB u.1 u.2) * hd - hbez
    exact mul_left_cancel₀ (ne_of_gt hg) h1
  have hdet : Int.gcdB u.1 u.2 * d - (-Int.gcdA u.1 u.2) * c = 1 := by
    linear_combination hcd
  refine ⟨unimod (Int.gcdB u.1 u.2) (-Int.gcdA u.1 u.2) c d hdet, Int.gcd u.1 u.2, hg, ?_⟩
  intro p
  simp only [lin, unimod_apply]
  linear_combination p.1 * hc + p.2 * hd

theorem coeff_mapDomain_equiv (e : Pt ≃+ Pt) (f : LPoly) (q : Pt) :
    (AddMonoidAlgebra.mapDomain e f).coeff q = f.coeff (e.symm q) := by
  have h := Finsupp.mapDomain_apply_of_injective e.injective f.coeff (e.symm q)
  rw [e.apply_symm_apply] at h
  rw [AddMonoidAlgebra.coeff_mapDomain, h]

theorem mapDomain_equiv_mul (e : Pt ≃+ Pt) (f g : LPoly) :
    AddMonoidAlgebra.mapDomain e (f * g) =
      AddMonoidAlgebra.mapDomain e f * AddMonoidAlgebra.mapDomain e g := by
  exact AddMonoidAlgebra.mapDomain_mul e f g

theorem mapDomain_equiv_mono (e : Pt ≃+ Pt) (c : Pt) :
    AddMonoidAlgebra.mapDomain e (mono c) = mono (e c) := by
  exact AddMonoidAlgebra.mapDomain_single

theorem mapDomain_equiv_smul (e : Pt ≃+ Pt) (r : ℤ) (f : LPoly) :
    AddMonoidAlgebra.mapDomain e (r • f) = r • AddMonoidAlgebra.mapDomain e f := by
  ext q
  simp only [coeff_mapDomain_equiv, AddMonoidAlgebra.coeff_smul_apply]

theorem mapDomain_symm_mapDomain (e : Pt ≃+ Pt) (f : LPoly) :
    AddMonoidAlgebra.mapDomain e.symm (AddMonoidAlgebra.mapDomain e f) = f := by
  ext q
  simp only [coeff_mapDomain_equiv, AddEquiv.symm_symm, AddEquiv.symm_apply_apply]

theorem mapDomain_mapDomain_symm (e : Pt ≃+ Pt) (f : LPoly) :
    AddMonoidAlgebra.mapDomain e (AddMonoidAlgebra.mapDomain e.symm f) = f := by
  ext q
  simp only [coeff_mapDomain_equiv, AddEquiv.symm_symm, AddEquiv.apply_symm_apply]

theorem mapDomain_trans (e₁ e₂ : Pt ≃+ Pt) (f : LPoly) :
    AddMonoidAlgebra.mapDomain (e₁.trans e₂) f =
      AddMonoidAlgebra.mapDomain e₂ (AddMonoidAlgebra.mapDomain e₁ f) := by
  ext q
  simp only [coeff_mapDomain_equiv, AddEquiv.symm_trans_apply]

theorem refl_mapDomain (e : Pt ≃+ Pt) (f : LPoly) :
    refl (AddMonoidAlgebra.mapDomain e f) = AddMonoidAlgebra.mapDomain e (refl f) := by
  ext q
  simp only [coeff_refl, coeff_mapDomain_equiv, map_neg]

theorem genFun_map (e : Pt ≃+ Pt) (K : Finset Pt) :
    genFun (K.map e.toEquiv.toEmbedding) = AddMonoidAlgebra.mapDomain e (genFun K) := by
  ext q
  have hmem : q ∈ K.map e.toEquiv.toEmbedding ↔ e.symm q ∈ K := Finset.mem_map_equiv
  rw [coeff_mapDomain_equiv, coeff_genFun_ite, coeff_genFun_ite]
  simp only [hmem]

/-- The real-linear extension of an additive map of `ℤ²`. -/
def realLin (f : Pt →+ Pt) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun x := (((f (1, 0)).1 : ℝ) * x.1 + ((f (0, 1)).1 : ℝ) * x.2,
    ((f (1, 0)).2 : ℝ) * x.1 + ((f (0, 1)).2 : ℝ) * x.2)
  map_add' x y := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' r x := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring

theorem realLin_toReal (f : Pt →+ Pt) (p : Pt) : realLin f (toReal p) = toReal (f p) := by
  have hp : p = p.1 • ((1 : ℤ), (0 : ℤ)) + p.2 • ((0 : ℤ), (1 : ℤ)) := by
    ext <;> simp
  have hfp : f p = p.1 • f (1, 0) + p.2 • f (0, 1) := by
    conv_lhs => rw [hp]
    rw [map_add, map_zsmul, map_zsmul]
  rw [hfp]
  refine Prod.ext ?_ ?_ <;>
    simp only [realLin, LinearMap.coe_mk, AddHom.coe_mk, toReal, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Int.cast_add, Int.cast_mul] <;> ring

theorem latticeConvex_map (e : Pt ≃+ Pt) {K : Finset Pt} (hK : LatticeConvex K) :
    LatticeConvex (K.map e.toEquiv.toEmbedding) := by
  set F := realLin (e.symm : Pt →+ Pt) with hF
  have hset : ⇑F '' (toReal '' ((K.map e.toEquiv.toEmbedding : Finset Pt) : Set Pt)) =
      toReal '' (K : Set Pt) := by
    ext x
    simp only [Set.mem_image, Finset.coe_map, Equiv.coe_toEmbedding, Finset.mem_coe]
    constructor
    · rintro ⟨_, ⟨_, ⟨k, hk, rfl⟩, rfl⟩, rfl⟩
      refine ⟨k, hk, ?_⟩
      rw [hF, realLin_toReal]
      simp
    · rintro ⟨k, hk, rfl⟩
      refine ⟨toReal (e k), ⟨e k, ⟨k, hk, rfl⟩, rfl⟩, ?_⟩
      rw [hF, realLin_toReal]
      simp
  intro q hq
  rw [Finset.mem_map_equiv]
  apply hK
  show toReal (e.symm q) ∈ convexHull ℝ (toReal '' (K : Set Pt))
  have hq' : toReal (e.symm q) = F (toReal q) := by
    rw [hF, realLin_toReal]
    rfl
  rw [hq', ← hset, ← LinearMap.image_convexHull]
  exact Set.mem_image_of_mem _ hq

theorem homometric_map (e : Pt ≃+ Pt) {K L : Finset Pt} (h : HomometricPoly K L) :
    HomometricPoly (K.map e.toEquiv.toEmbedding) (L.map e.toEquiv.toEmbedding) := by
  unfold HomometricPoly at h ⊢
  rw [genFun_map, genFun_map, refl_mapDomain, refl_mapDomain, ← mapDomain_equiv_mul,
    ← mapDomain_equiv_mul, h]

theorem genFun_neg (L : Finset Pt) :
    genFun (L.map (AddEquiv.neg Pt).toEquiv.toEmbedding) = refl (genFun L) := by
  rw [genFun_map]
  rfl

/-! ### Two-row sets as images of trapezoids -/

theorem mem_trapezoid (k l : ℕ) (i j : ℤ) :
    (i, j) ∈ trapezoid k l ↔ (j = 0 ∧ 0 ≤ i ∧ i ≤ k) ∨ (j = 1 ∧ 0 ≤ i ∧ i ≤ l) := by
  unfold trapezoid
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro (⟨a, ha, rfl, rfl⟩ | ⟨a, ha, rfl, rfl⟩) <;> omega
  · rintro (⟨rfl, h0, hk⟩ | ⟨rfl, h0, hl⟩)
    · exact Or.inl ⟨i.toNat, by omega, by omega, by omega⟩
    · exact Or.inr ⟨i.toNat, by omega, by omega, by omega⟩

/-- `twoRow a b (n + 1) n` is a translate of a shear of `T_{n,n-1}`. -/
theorem genFun_twoRow_long (a b : ℤ) (n : ℕ) (hn : 1 ≤ n) :
    genFun (twoRow a b (n + 1) n) =
      mono (a, 0) * AddMonoidAlgebra.mapDomain (shear (b - a)) (genFun (trapezoid n (n - 1))) := by
  ext ⟨i, j⟩
  rw [coeff_mono_mul, coeff_mapDomain_equiv, coeff_genFun_ite, coeff_genFun_ite]
  have hiff : (i, j) ∈ twoRow a b (n + 1) n ↔
      (shear (b - a)).symm ((i, j) - (a, 0)) ∈ trapezoid n (n - 1) := by
    rw [shear_symm_apply]
    simp only [Prod.fst_sub, Prod.snd_sub, sub_zero]
    rw [mem_twoRow, mem_trapezoid]
    rcases eq_or_ne j 0 with rfl | h0
    · constructor <;> intro h <;> omega
    rcases eq_or_ne j 1 with rfl | h1
    · constructor <;> intro h <;> omega
    generalize (b - a) * j = z
    constructor <;> intro h <;> omega
  simp only [hiff]

/-- `twoRow a b n (n + 1)` is a translate of a sheared row reflection of `T_{n,n-1}`. -/
theorem genFun_twoRow_short (a b : ℤ) (n : ℕ) (hn : 1 ≤ n) :
    genFun (twoRow a b n (n + 1)) =
      mono (b, 1) * AddMonoidAlgebra.mapDomain (flipShear (a - b))
        (genFun (trapezoid n (n - 1))) := by
  ext ⟨i, j⟩
  rw [coeff_mono_mul, coeff_mapDomain_equiv, coeff_genFun_ite, coeff_genFun_ite]
  have hiff : (i, j) ∈ twoRow a b n (n + 1) ↔
      (flipShear (a - b)).symm ((i, j) - (b, 1)) ∈ trapezoid n (n - 1) := by
    rw [flipShear_symm_apply]
    simp only [Prod.fst_sub, Prod.snd_sub]
    rw [mem_twoRow, mem_trapezoid]
    rcases eq_or_ne j 0 with rfl | h0
    · constructor <;> intro h <;> omega
    rcases eq_or_ne j 1 with rfl | h1
    · constructor <;> intro h <;> omega
    generalize (a - b) * (j - 1) = z
    constructor <;> intro h <;> omega
  simp only [hiff]

/-! ### The conclusion of `small_width_pairs` -/

/-- The conclusion of `small_width_pairs` for the pair `(K, L)`. -/
def SWConcl (K L : Finset Pt) : Prop :=
  (∃ v : Pt, genFun L = mono v * genFun K) ∨
  (∃ v : Pt, genFun L = mono v * refl (genFun K)) ∨
  ∃ (e : Pt ≃+ Pt) (n : ℕ) (S : Finset Pt) (v w : Pt), 1 ≤ n ∧
    genFun K = mono v *
      AddMonoidAlgebra.mapDomain (⇑e) (genFun S * genFun (trapezoid n (n - 1))) ∧
    (genFun L = mono w *
        AddMonoidAlgebra.mapDomain (⇑e) (genFun S * refl (genFun (trapezoid n (n - 1)))) ∨
      genFun L = mono w * refl
        (AddMonoidAlgebra.mapDomain (⇑e) (genFun S * refl (genFun (trapezoid n (n - 1))))))

/-- The conclusion pulls back along an automorphism of `ℤ²`. -/
theorem SWConcl_of_map (e : Pt ≃+ Pt) {K L : Finset Pt}
    (h : SWConcl (K.map e.toEquiv.toEmbedding) (L.map e.toEquiv.toEmbedding)) :
    SWConcl K L := by
  have hK : genFun K =
      AddMonoidAlgebra.mapDomain e.symm (genFun (K.map e.toEquiv.toEmbedding)) := by
    rw [genFun_map, mapDomain_symm_mapDomain]
  have hL : genFun L =
      AddMonoidAlgebra.mapDomain e.symm (genFun (L.map e.toEquiv.toEmbedding)) := by
    rw [genFun_map, mapDomain_symm_mapDomain]
  rcases h with ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨e', n, S, v, w, hn, hK', hL'⟩
  · refine Or.inl ⟨e.symm v, ?_⟩
    rw [hL, hK, hv]
    simp only [mapDomain_equiv_mul, mapDomain_equiv_mono]
  · refine Or.inr (Or.inl ⟨e.symm v, ?_⟩)
    rw [hL, hK, hv]
    simp only [mapDomain_equiv_mul, mapDomain_equiv_mono, refl_mapDomain]
  · refine Or.inr (Or.inr ⟨e'.trans e.symm, n, S, e.symm v, e.symm w, hn, ?_, ?_⟩)
    · rw [hK, hK']
      simp only [mapDomain_equiv_mul, mapDomain_equiv_mono, mapDomain_trans]
    · rw [hL]
      rcases hL' with hL' | hL'
      · left
        rw [hL']
        simp only [mapDomain_equiv_mul, mapDomain_equiv_mono, mapDomain_trans]
      · right
        rw [hL']
        simp only [mapDomain_equiv_mul, mapDomain_equiv_mono, refl_mul, refl_mapDomain,
          mapDomain_trans]

/-- The conclusion for `(K, -L)` gives the conclusion for `(K, L)`. -/
theorem SWConcl_of_neg {K L : Finset Pt}
    (h : SWConcl K (L.map (AddEquiv.neg Pt).toEquiv.toEmbedding)) : SWConcl K L := by
  have hL : genFun L = refl (genFun (L.map (AddEquiv.neg Pt).toEquiv.toEmbedding)) := by
    rw [genFun_neg, refl_refl]
  rcases h with ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨e', n, S, v, w, hn, hK', hL'⟩
  · exact Or.inr (Or.inl ⟨-v, by rw [hL, hv, refl_mul, refl_mono]⟩)
  · exact Or.inl ⟨-v, by rw [hL, hv, refl_mul, refl_mono, refl_refl]⟩
  · refine Or.inr (Or.inr ⟨e', n, S, v, -w, hn, hK', ?_⟩)
    rcases hL' with hL' | hL'
    · right
      rw [hL, hL', refl_mul, refl_mono]
    · left
      rw [hL, hL', refl_mul, refl_mono, refl_refl]

/-- A two-row decomposition from `width_one_factor` in the shape of the conclusion. -/
theorem SWConcl_of_twoRow {K L : Finset Pt} (n : ℕ) (hn : 1 ≤ n) (S : Finset Pt) (a b : ℤ)
    (v : Pt)
    (h : (genFun K = genFun S * genFun (twoRow a b (n + 1) n) ∧
          genFun L = mono v * (genFun S * refl (genFun (twoRow a b (n + 1) n)))) ∨
        (genFun K = genFun S * genFun (twoRow a b n (n + 1)) ∧
          genFun L = mono v * (genFun S * refl (genFun (twoRow a b n (n + 1)))))) :
    SWConcl K L := by
  rcases h with ⟨hK, hL⟩ | ⟨hK, hL⟩
  · refine Or.inr (Or.inr ⟨shear (b - a), n, S.map (shear (b - a)).symm.toEquiv.toEmbedding,
      (a, 0), v + -(a, 0), hn, ?_, Or.inl ?_⟩)
    · rw [hK, genFun_twoRow_long a b n hn, genFun_map, mapDomain_equiv_mul,
        mapDomain_mapDomain_symm]
      ring
    · rw [hL, genFun_twoRow_long a b n hn, refl_mul, refl_mono, refl_mapDomain, genFun_map,
        mapDomain_equiv_mul, mapDomain_mapDomain_symm, mono_add]
      ring
  · refine Or.inr (Or.inr ⟨flipShear (a - b), n,
      S.map (flipShear (a - b)).symm.toEquiv.toEmbedding, (b, 1), v + -(b, 1), hn, ?_, Or.inl ?_⟩)
    · rw [hK, genFun_twoRow_short a b n hn, genFun_map, mapDomain_equiv_mul,
        mapDomain_mapDomain_symm]
      ring
    · rw [hL, genFun_twoRow_short a b n hn, refl_mul, refl_mono, refl_mapDomain, genFun_map,
        mapDomain_equiv_mul, mapDomain_mapDomain_symm, mono_add]
      ring

/-! ### A factor on one row -/

/-- A factor of `f_K` supported on row `0` is palindromic up to a monomial. -/
theorem refl_eq_of_one_row {K : Finset Pt} (hK : LatticeConvex K) {H₁ H₂ : LPoly}
    (hfK : genFun K = H₁ * H₂) (hK0 : genFun K ≠ 0)
    (hrow : ∀ p ∈ H₂.coeff.support, p.2 = 0) :
    ∃ (e r : ℤ), (e = 1 ∨ e = -1) ∧ refl H₂ = e • (mono (r, 0) * H₂) := by
  have hH₁ : H₁ ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hfK
    exact hK0 hfK
  have hH₂ : H₂ ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hfK
    exact hK0 hfK
  have hrow2 : ∀ j, j ≠ 0 → row H₂ j = 0 := by
    intro j hj
    ext i
    rw [coeff_row, xcoeff_zero]
    by_contra h
    exact hj (hrow (i, j) (Finsupp.mem_support_iff.mpr h))
  have hrow0 : row H₂ 0 ≠ 0 := by
    obtain ⟨p, hp⟩ := exists_coeff_ne_zero hH₂
    have := row_ne_zero_of_mem H₂ p (Finsupp.mem_support_iff.mpr hp)
    rwa [hrow p (Finsupp.mem_support_iff.mpr hp)] at this
  obtain ⟨lo, hi, -, hlo, -, -⟩ := exists_row_bounds H₁ hH₁
  have hKrow : row (genFun K) lo = row H₁ lo * row H₂ 0 := by
    rw [hfK, row_mul_two H₁ H₂ (fun j h0 _ => hrow2 j h0), hrow2 1 one_ne_zero, mul_zero,
      add_zero]
  obtain ⟨A, B, hAB, hmem⟩ := row_interval K hK lo
  have hivl : row (genFun K) lo = ivl A B := row_genFun_ivl K A B lo hmem
  have hlt : A < B := by
    rcases hAB.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [h, ivl_self] at hivl
      rw [hivl] at hKrow
      exact mul_ne_zero hlo hrow0 hKrow.symm
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (N : ℤ) = B - A := ⟨(B - A).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hN0 : 0 < N := by omega
  have hdvd : row H₂ 0 ∣ (LaurentPolynomial.T (N : ℤ) : XPoly) - 1 := by
    refine ⟨LaurentPolynomial.T (-A) * (LaurentPolynomial.T 1 - 1) * row H₁ lo, ?_⟩
    rw [hN]
    calc (LaurentPolynomial.T (B - A) : XPoly) - 1
        = LaurentPolynomial.T (-A) * (LaurentPolynomial.T B - LaurentPolynomial.T A) := by
          rw [mul_sub, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add, neg_add_cancel,
            LaurentPolynomial.T_zero, neg_add_eq_sub]
      _ = LaurentPolynomial.T (-A) * ((LaurentPolynomial.T 1 - 1) * ivl A B) := by
          rw [T_one_sub_one_mul_ivl A B hAB]
      _ = row H₂ 0 * (LaurentPolynomial.T (-A) * (LaurentPolynomial.T 1 - 1) * row H₁ lo) := by
          rw [← hivl, hKrow]
          ring
  obtain ⟨e, r, he, hinv⟩ := invert_eq_of_dvd_T_sub_one hN0 hdvd
  refine ⟨e, r, he, ext_row fun j => ?_⟩
  rw [row_refl, row_smul, row_mono_mul]
  dsimp only
  rw [sub_zero]
  rcases eq_or_ne j 0 with rfl | hj
  · rw [neg_zero, hinv, LaurentPolynomial.smul_eq_C_mul]
    ring
  · rw [hrow2 j hj, hrow2 (-j) (neg_ne_zero.mpr hj)]
    simp

/-- **Width zero.** If the reflected factor lies on one row, `L` is a translate of `K`. -/
theorem width_zero {K L : Finset Pt} (hK : LatticeConvex K) {H₁ H₂ : LPoly} {c : Pt}
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hfK : genFun K = H₁ * H₂)
    (hfL : genFun L = ε • (mono c * (H₁ * refl H₂))) (hK0 : genFun K ≠ 0)
    (hrow : ∀ p ∈ H₂.coeff.support, p.2 = 0) :
    ∃ v : Pt, genFun L = mono v * genFun K := by
  obtain ⟨e, r, he, hre⟩ := refl_eq_of_one_row hK hfK hK0 hrow
  have hL' : genFun L = (ε * e) • (mono (c + (r, 0)) * genFun K) := by
    rw [hfL, hre, hfK, mono_add, mul_smul_comm, mul_smul_comm, smul_smul]
    congr 1
    ring
  have hKpos : 0 < K.card := by
    rw [Finset.card_pos, Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact hK0 (by simp [genFun])
  have h1 : (L.card : ℤ) = (ε * e) * K.card := by
    have := congrArg aug hL'
    simpa [aug_genFun, aug_mono] using this
  have hσ : ε * e = 1 := by
    have hσ' : ε * e = 1 ∨ ε * e = -1 := by
      rcases hε with rfl | rfl <;> rcases he with rfl | rfl <;> norm_num
    rcases hσ' with h | h
    · exact h
    · rw [h] at h1
      have : (0 : ℤ) < K.card := by exact_mod_cast hKpos
      have : (0 : ℤ) ≤ L.card := by positivity
      linarith
  refine ⟨c + (r, 0), ?_⟩
  rw [hL', hσ, one_smul]

/-! ### Row width and the reduction to `width_one_factor` -/

/-- **Newton splitting.** If the rows of `K = supp (h₁ h₂)` span at most `3`,
the rows of `h₁` or of `h₂` span at most `1`. -/
theorem rows_split {K : Finset Pt} {h₁ h₂ : LPoly} (hfK : genFun K = h₁ * h₂)
    (hw : ∀ p ∈ K, ∀ q ∈ K, p.2 - q.2 ≤ 3) :
    (∀ s ∈ h₁.coeff.support, ∀ s' ∈ h₁.coeff.support, s.2 - s'.2 ≤ 1) ∨
      (∀ t ∈ h₂.coeff.support, ∀ t' ∈ h₂.coeff.support, t.2 - t'.2 ≤ 1) := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  simp only [not_forall, not_le] at h1 h2
  obtain ⟨s, hs, s', hs', hss⟩ := h1
  obtain ⟨t, ht, t', ht', htt⟩ := h2
  have hmemK : ∀ p, (h₁ * h₂).coeff p ≠ 0 → p ∈ K := by
    intro p hp
    rw [← hfK, coeff_genFun_ite] at hp
    by_contra hpK
    exact hp (by simp [hpK])
  obtain ⟨p, hp, hle⟩ := exists_coeff_mul_lin_ge (0, 1) h₁ h₂ (Finsupp.mem_support_iff.mp hs)
    (Finsupp.mem_support_iff.mp ht)
  obtain ⟨q, hq, hle'⟩ := exists_coeff_mul_lin_le (0, 1) h₁ h₂ (Finsupp.mem_support_iff.mp hs')
    (Finsupp.mem_support_iff.mp ht')
  have := hw p (hmemK p hp) q (hmemK q hq)
  simp only [lin, zero_mul, one_mul, zero_add] at hle hle'
  omega

/-- The reflected factor `h₂` spans at most two rows. -/
theorem sw_core_rows (hW1 : type_of% @width_one_factor_proof) {K L : Finset Pt}
    (hK : LatticeConvex K) (hL : LatticeConvex L) {h₁ h₂ : LPoly} {c : Pt} {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (hfK : genFun K = h₁ * h₂)
    (hfL : genFun L = ε • (mono c * (h₁ * refl h₂))) (hK0 : genFun K ≠ 0)
    (hw : ∀ t ∈ h₂.coeff.support, ∀ t' ∈ h₂.coeff.support, t.2 - t'.2 ≤ 1) :
    SWConcl K L := by
  have hh₂ : h₂ ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hfK
    exact hK0 hfK
  obtain ⟨t₀, ht₀⟩ := exists_coeff_ne_zero hh₂
  obtain ⟨tm, htm, hmin⟩ := h₂.coeff.support.exists_min_image (fun t => t.2)
    (⟨t₀, Finsupp.mem_support_iff.mpr ht₀⟩ : h₂.coeff.support.Nonempty)
  have hfK' : genFun K = (mono (0, tm.2) * h₁) * (mono (0, -tm.2) * h₂) := by
    rw [hfK]
    have h1 : mono (0, tm.2) * mono (0, -tm.2) = 1 :=
      mono_mul_mono_eq_one (by ext <;> simp)
    linear_combination (-(h₁ * h₂)) * h1
  have hfL' : genFun L = ε • (mono (c + (0, -2 * tm.2)) *
      ((mono (0, tm.2) * h₁) * refl (mono (0, -tm.2) * h₂))) := by
    rw [hfL, refl_mul, refl_mono]
    congr 1
    have hu : mono (0, -2 * tm.2) * mono (0, tm.2) * mono (-(0, -tm.2)) = 1 := by
      rw [← mono_add]
      exact mono_mul_mono_eq_one (Prod.ext (by simp) (by simp; ring))
    rw [mono_add]
    linear_combination (-(mono c * (h₁ * refl h₂))) * hu
  have hcoeff : ∀ p, (mono (0, -tm.2) * h₂).coeff p = h₂.coeff (p - (0, -tm.2)) :=
    fun p => coeff_mono_mul _ _ _
  have hrows : ∀ p ∈ (mono (0, -tm.2) * h₂).coeff.support, p.2 = 0 ∨ p.2 = 1 := by
    intro p hp
    have hp' := Finsupp.mem_support_iff.mp hp
    rw [hcoeff] at hp'
    have h1 := hmin _ (Finsupp.mem_support_iff.mpr hp')
    have h2 := hw _ (Finsupp.mem_support_iff.mpr hp') tm htm
    simp only [Prod.snd_sub] at h1 h2
    omega
  by_cases hhi : ∃ p ∈ (mono (0, -tm.2) * h₂).coeff.support, p.2 = 1
  · have hlo : ∃ p ∈ (mono (0, -tm.2) * h₂).coeff.support, p.2 = 0 := by
      refine ⟨tm + (0, -tm.2), ?_, ?_⟩
      · rw [Finsupp.mem_support_iff, hcoeff, add_sub_cancel_right]
        exact Finsupp.mem_support_iff.mp htm
      · simp
    rcases hW1 K L hK hL (mono (0, tm.2) * h₁) (mono (0, -tm.2) * h₂) (c + (0, -2 * tm.2)) ε hε
      hfK' hfL' hrows hlo hhi with h | h | ⟨n, S, a, b, v, hn, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact SWConcl_of_twoRow n hn S a b v h
  · have hrow0 : ∀ p ∈ (mono (0, -tm.2) * h₂).coeff.support, p.2 = 0 := by
      intro p hp
      rcases hrows p hp with h | h
      · exact h
      · exact absurd ⟨p, hp, h⟩ hhi
    exact Or.inl (width_zero hK hε hfK' hfL' hK0 hrow0)

/-- W1.2 when the width direction is the second coordinate. -/
theorem small_width_rows (hW1 : type_of% @width_one_factor_proof) {K L : Finset Pt}
    (hK : LatticeConvex K) (hL : LatticeConvex L) (hKL : HomometricPoly K L)
    (hw : ∀ p ∈ K, ∀ q ∈ K, p.2 - q.2 ≤ 3) : SWConcl K L := by
  by_cases hK0 : genFun K = 0
  · have hL0 : genFun L = 0 := by
      have h := hKL
      unfold HomometricPoly at h
      rw [hK0, zero_mul] at h
      rcases mul_eq_zero.mp h.symm with h' | h'
      · exact h'
      · rw [← refl_refl (genFun L), h', refl_zero]
    exact Or.inl ⟨0, by rw [hL0, hK0, mul_zero]⟩
  obtain ⟨h₁, h₂, c, ε, hε, hfK, hfL⟩ := rs_factor K L hKL hK0
  rcases rows_split hfK hw with h1 | h2
  · apply SWConcl_of_neg
    refine sw_core_rows hW1 hK (latticeConvex_map (AddEquiv.neg Pt) hL) (h₁ := h₂) (h₂ := h₁)
      (c := -c) hε (by rw [hfK, mul_comm]) ?_ hK0 h1
    rw [genFun_neg, hfL, refl_smul, refl_mul, refl_mul, refl_refl, refl_mono]
    congr 1
    ring
  · exact sw_core_rows hW1 hK hL hε hfK hfL hK0 h2

/-- **W1.2 from W1** (`small_width_pairs` with `width_one_factor_proof` as input). -/
theorem small_width_pairs_of_W1 (hW1 : type_of% @width_one_factor_proof)
    (K L : Finset Pt) (hK : LatticeConvex K)
    (hL : LatticeConvex L) (hKL : HomometricPoly K L) (hw : LatticeWidthLE0 K 3) :
    (∃ v : Pt, genFun L = mono v * genFun K) ∨
    (∃ v : Pt, genFun L = mono v * refl (genFun K)) ∨
    ∃ (e : Pt ≃+ Pt) (n : ℕ) (S : Finset Pt) (v w : Pt), 1 ≤ n ∧
      genFun K = mono v *
        AddMonoidAlgebra.mapDomain (⇑e) (genFun S * genFun (trapezoid n (n - 1))) ∧
      (genFun L = mono w *
          AddMonoidAlgebra.mapDomain (⇑e) (genFun S * refl (genFun (trapezoid n (n - 1)))) ∨
        genFun L = mono w * refl
          (AddMonoidAlgebra.mapDomain (⇑e) (genFun S * refl (genFun (trapezoid n (n - 1)))))) := by
  obtain ⟨u, hu0, hu⟩ := hw
  obtain ⟨e, g, hg, he⟩ := exists_equiv_snd u hu0
  show SWConcl K L
  apply SWConcl_of_map e
  apply small_width_rows hW1 (latticeConvex_map e hK) (latticeConvex_map e hL)
    (homometric_map e hKL)
  intro p hp q hq
  have hp' : e.symm p ∈ K := Finset.mem_map_equiv.mp hp
  have hq' : e.symm q ∈ K := Finset.mem_map_equiv.mp hq
  have h1 := hu _ hp' _ hq'
  have h2 : u.1 * ((e.symm p).1 - (e.symm q).1) + u.2 * ((e.symm p).2 - (e.symm q).2) =
      g * (p.2 - q.2) := by
    have hpe := he (e.symm p)
    have hqe := he (e.symm q)
    simp only [lin, AddEquiv.apply_symm_apply] at hpe hqe
    linear_combination hpe - hqe
  rw [h2] at h1
  by_contra hcon
  have h3 := not_le.mp hcon
  nlinarith

/-- **W1.2, pairs of small lattice width**: `small_width_pairs_of_W1` applied to
`width_one_factor_proof`. -/
theorem small_width_pairs_proof (K L : Finset Pt) (hK : LatticeConvex K)
    (hL : LatticeConvex L) (hKL : HomometricPoly K L) (hw : LatticeWidthLE0 K 3) :
    (∃ v : Pt, genFun L = mono v * genFun K) ∨
    (∃ v : Pt, genFun L = mono v * refl (genFun K)) ∨
    ∃ (e : Pt ≃+ Pt) (n : ℕ) (S : Finset Pt) (v w : Pt), 1 ≤ n ∧
      genFun K = mono v *
        AddMonoidAlgebra.mapDomain (⇑e) (genFun S * genFun (trapezoid n (n - 1))) ∧
      (genFun L = mono w *
          AddMonoidAlgebra.mapDomain (⇑e) (genFun S * refl (genFun (trapezoid n (n - 1)))) ∨
        genFun L = mono w * refl
          (AddMonoidAlgebra.mapDomain (⇑e) (genFun S * refl (genFun (trapezoid n (n - 1)))))) :=
  small_width_pairs_of_W1 width_one_factor_proof K L hK hL hKL hw

end HomometricPlanarLatticeConvexSets
