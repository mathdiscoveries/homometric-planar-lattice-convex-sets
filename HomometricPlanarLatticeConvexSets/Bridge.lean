/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HomometricPlanarLatticeConvexSets.Defs
public import HomometricPlanarLatticeConvexSets.Rows
public import HomometricPlanarLatticeConvexSets.RowCore
public import HomometricPlanarLatticeConvexSets.SmallWidth
public import HomometricPlanarLatticeConvexSets.Cor26Geom
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

set_option autoImplicit false

/-!
# Algebraic and geometric bridge lemmas for `W1Full`

Connects the set-theoretic definitions in `Defs.lean` (`covariogram`,
`Homometric`, `InEquivClass`, `IsDirectSum`, `InKZ2`, `IsTwoDim`,
`IsCentrallySymmetricSet`, `IsPrimitive`, `blockPoly`, `polyToLPoly`,
`blockXStep`) to the Laurent-polynomial calculus of `Rows`, `RowCore`,
`SmallWidth`, and `Cor26Geom`, and proves:
- `homometric_iff_poly`
- `inEquivClass_iff_genFun`
- `isDirectSum_iff_genFun`
- `isTwoDim_conv_of_cor26`
- `xpoly_factor_of_coprime_geo` (`a_poly ∣ p` in `ℤ[x]` and `c * q = blockPoly g`).
-/

@[expose] public noncomputable section

namespace HomometricPlanarLatticeConvexSets

open scoped BigOperators
open LaurentPolynomial

/-! ### Generating functions, translations, reflections, images -/

theorem genFun_injective {A B : Finset Pt} (h : genFun A = genFun B) : A = B := by
  ext p
  have hp := congrArg (fun F : LPoly => F.coeff p) h
  rw [coeff_genFun, coeff_genFun] at hp
  by_cases hA : p ∈ A <;> by_cases hB : p ∈ B <;> simp [hA, hB] at hp ⊢

theorem genFun_translateSet (K : Finset Pt) (t : Pt) :
    genFun (translateSet K t) = mono t * genFun K :=
  (mono_mul_genFun t K).symm

theorem genFun_negSet (K : Finset Pt) :
    genFun (negSet K) = refl (genFun K) := by
  have h : negSet K = K.map (AddEquiv.neg Pt).toEquiv.toEmbedding := by
    ext p
    simp only [negSet, Finset.mem_image, Finset.mem_map, Function.Embedding.coeFn_mk]
    rfl
  rw [h, genFun_neg]

theorem image_equiv_eq_map (e : Pt ≃+ Pt) (K : Finset Pt) :
    K.image (⇑e) = K.map e.toEquiv.toEmbedding := by
  ext p
  simp only [Finset.mem_image, Finset.mem_map, Function.Embedding.coeFn_mk]
  rfl

theorem genFun_image_equiv (e : Pt ≃+ Pt) (K : Finset Pt) :
    genFun (K.image (⇑e)) = AddMonoidAlgebra.mapDomain (⇑e) (genFun K) := by
  rw [image_equiv_eq_map, genFun_map]

theorem translateSet_zero (K : Finset Pt) : translateSet K 0 = K := by
  ext p
  simp [translateSet]

theorem translateSet_add (K : Finset Pt) (t₁ t₂ : Pt) :
    translateSet (translateSet K t₁) t₂ = translateSet K (t₁ + t₂) := by
  ext p
  simp only [translateSet, Finset.mem_image]
  constructor
  · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨r, hr, by abel⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r + t₁, ⟨r, hr, rfl⟩, by abel⟩

theorem negSet_negSet (K : Finset Pt) : negSet (negSet K) = K := by
  ext p
  simp only [negSet, Finset.mem_image]
  constructor
  · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
    simpa using hr
  · intro hp
    exact ⟨-p, ⟨p, hp, rfl⟩, neg_neg p⟩

theorem negSet_translateSet (K : Finset Pt) (t : Pt) :
    negSet (translateSet K t) = translateSet (negSet K) (-t) := by
  ext p
  simp only [negSet, translateSet, Finset.mem_image]
  constructor
  · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨-r, ⟨r, hr, rfl⟩, by abel⟩
  · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨r + t, ⟨r, hr, rfl⟩, by abel⟩

theorem image_equiv_translateSet (e : Pt ≃+ Pt) (K : Finset Pt) (t : Pt) :
    (translateSet K t).image (⇑e) = translateSet (K.image (⇑e)) (e t) := by
  ext p
  simp only [translateSet, Finset.mem_image]
  constructor
  · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨e r, ⟨r, hr, rfl⟩, (map_add e r t).symm⟩
  · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨r + t, ⟨r, hr, rfl⟩, map_add e r t⟩

theorem image_equiv_negSet (e : Pt ≃+ Pt) (K : Finset Pt) :
    (negSet K).image (⇑e) = negSet (K.image (⇑e)) := by
  ext p
  simp only [negSet, Finset.mem_image]
  constructor
  · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨e r, ⟨r, hr, rfl⟩, (map_neg e r).symm⟩
  · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨-r, ⟨r, hr, rfl⟩, map_neg e r⟩

theorem image_equiv_comp (e₁ e₂ : Pt ≃+ Pt) (K : Finset Pt) :
    (K.image (⇑e₁)).image (⇑e₂) = K.image (⇑(e₁.trans e₂)) := by
  ext p
  simp only [Finset.mem_image, AddEquiv.trans_apply]
  constructor
  · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨r, hr, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨e₁ r, ⟨r, hr, rfl⟩, rfl⟩

theorem image_equiv_symm_image (e : Pt ≃+ Pt) (K : Finset Pt) :
    (K.image (⇑e)).image (⇑e.symm) = K := by
  ext p
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
    simpa using hr
  · intro hp
    exact ⟨e p, ⟨p, hp, rfl⟩, e.symm_apply_apply p⟩

/-! ### Equivalence of `Homometric`, `InEquivClass`, `IsDirectSum` with Laurent polynomials -/

theorem coeff_genFun_mul_genFun (S T : Finset Pt) (p : Pt) :
    (genFun S * genFun T).coeff p =
      (((S ×ˢ T).filter (fun st => st.1 + st.2 = p)).card : ℤ) := by
  classical
  have h1 : genFun S * genFun T =
      ∑ s ∈ S, ∑ t ∈ T, AddMonoidAlgebra.single (s + t) (1 : ℤ) := by
    simp only [genFun, Finset.sum_mul, Finset.mul_sum, AddMonoidAlgebra.single_mul_single, one_mul]
    rw [Finset.sum_comm]
  rw [h1, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  rw [← Finset.sum_product']
  rw [Finset.card_filter]
  push_cast
  rfl

theorem coeff_genFun_mul_refl (K : Finset Pt) (u : Pt) :
    (genFun K * refl (genFun K)).coeff u = (covariogram K u : ℤ) := by
  classical
  rw [← genFun_negSet, coeff_genFun_mul_genFun]
  congr 1
  refine Finset.card_bij (fun st _ => st.1) ?_ ?_ ?_
  · intro st hst
    simp only [Finset.mem_filter, Finset.mem_product, negSet, Finset.mem_image] at hst
    rcases hst with ⟨⟨h1, ⟨q, hq, hqeq⟩⟩, hsum⟩
    refine Finset.mem_inter.mpr ⟨h1, Finset.mem_image.mpr ⟨q, hq, ?_⟩⟩
    have : st.1 - q = u := by rw [← hsum, ← hqeq]; abel
    rw [← this]; abel
  · intro st₁ hst₁ st₂ hst₂ hEq
    simp only [Finset.mem_filter, Finset.mem_product] at hst₁ hst₂
    refine Prod.ext hEq ?_
    have h1 := hst₁.2
    have h2 := hst₂.2
    rw [hEq] at h1
    exact add_left_cancel (h1.trans h2.symm)
  · intro p hp
    rcases Finset.mem_inter.mp hp with ⟨hpK, hpT⟩
    rcases Finset.mem_image.mp hpT with ⟨q, hqK, hqeq⟩
    refine ⟨(p, -q), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, negSet, Finset.mem_image]
    refine ⟨⟨hpK, ⟨q, hqK, rfl⟩⟩, ?_⟩
    rw [← hqeq]; abel

theorem homometric_iff_poly (K L : Finset Pt) :
    Homometric K L ↔ HomometricPoly K L := by
  constructor
  · intro h
    unfold HomometricPoly
    ext u
    rw [coeff_genFun_mul_refl, coeff_genFun_mul_refl, h u]
  · intro h u
    have hc := congrArg (fun F : LPoly => F.coeff u) h
    rw [coeff_genFun_mul_refl, coeff_genFun_mul_refl] at hc
    exact_mod_cast hc

theorem inEquivClass_iff_genFun (L K : Finset Pt) :
    InEquivClass L K ↔
      (∃ v : Pt, genFun L = mono v * genFun K) ∨
      (∃ v : Pt, genFun L = mono v * refl (genFun K)) := by
  constructor
  · rintro ⟨t, rfl | rfl⟩
    · exact Or.inl ⟨t, genFun_translateSet K t⟩
    · exact Or.inr ⟨t, by rw [genFun_translateSet, genFun_negSet]⟩
  · rintro (⟨v, hv⟩ | ⟨v, hv⟩)
    · refine ⟨v, Or.inl (genFun_injective ?_)⟩
      rw [hv, genFun_translateSet]
    · refine ⟨v, Or.inr (genFun_injective ?_)⟩
      rw [hv, genFun_translateSet, genFun_negSet]

theorem isDirectSum_iff_genFun (S T K : Finset Pt) :
    IsDirectSum S T K ↔ genFun K = genFun S * genFun T := by
  classical
  constructor
  · rintro ⟨hsub, huniq⟩
    ext p
    rw [coeff_genFun, coeff_genFun_mul_genFun]
    by_cases hp : p ∈ K
    · rw [ite_eq_left hp]
      obtain ⟨st, hst, hstU⟩ := huniq p hp
      have hfilt : (S ×ˢ T).filter (fun x => x.1 + x.2 = p) = {st} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hx1, hx2⟩, hxsum⟩
          exact hstU x ⟨hx1, hx2, hxsum⟩
        · rintro rfl
          exact ⟨⟨hst.1, hst.2.1⟩, hst.2.2⟩
      rw [hfilt, Finset.card_singleton]; rfl
    · rw [ite_eq_right hp]
      have hfilt : (S ×ˢ T).filter (fun x => x.1 + x.2 = p) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_product, Finset.notMem_empty, iff_false, not_and]
        rintro ⟨hx1, hx2⟩ hxsum
        exact hp (hxsum ▸ hsub x.1 hx1 x.2 hx2)
      rw [hfilt, Finset.card_empty]; rfl
  · intro h
    constructor
    · intro s hs t ht
      have hc := congrArg (fun F : LPoly => F.coeff (s + t)) h
      rw [coeff_genFun, coeff_genFun_mul_genFun] at hc
      have hmem : (s, t) ∈ (S ×ˢ T).filter (fun x => x.1 + x.2 = s + t) := by
        simp [hs, ht]
      have hpos : 0 < ((S ×ˢ T).filter (fun x => x.1 + x.2 = s + t)).card :=
        Finset.card_pos.mpr ⟨(s, t), hmem⟩
      by_contra hnot
      rw [ite_eq_right hnot] at hc
      omega
    · intro p hp
      have hc := congrArg (fun F : LPoly => F.coeff p) h
      rw [coeff_genFun, ite_eq_left hp, coeff_genFun_mul_genFun] at hc
      have hcard : ((S ×ˢ T).filter (fun x => x.1 + x.2 = p)).card = 1 := by exact_mod_cast hc.symm
      obtain ⟨st, hst⟩ := Finset.card_eq_one.mp hcard
      have hmem : st ∈ (S ×ˢ T).filter (fun x => x.1 + x.2 = p) := by rw [hst]; simp
      simp only [Finset.mem_filter, Finset.mem_product] at hmem
      refine ⟨st, ⟨hmem.1.1, hmem.1.2, hmem.2⟩, fun x hx => ?_⟩
      have hxmem : x ∈ (S ×ˢ T).filter (fun y => y.1 + y.2 = p) := by
        simp [hx.1, hx.2.1, hx.2.2]
      rw [hst, Finset.mem_singleton] at hxmem
      exact hxmem

/-! ### Invariance of `InEquivClass`, `LatticeConvex`, `IsTwoDim`, `InKZ2` -/

theorem inEquivClass_refl (K : Finset Pt) : InEquivClass K K :=
  ⟨0, Or.inl (translateSet_zero K).symm⟩

theorem inEquivClass_symm {K L : Finset Pt} (h : InEquivClass L K) : InEquivClass K L := by
  rcases h with ⟨t, rfl | rfl⟩
  · refine ⟨-t, Or.inl ?_⟩
    rw [translateSet_add, add_neg_cancel, translateSet_zero]
  · refine ⟨t, Or.inr ?_⟩
    rw [negSet_translateSet, negSet_negSet, translateSet_add, neg_add_cancel, translateSet_zero]

theorem inEquivClass_trans {A B C : Finset Pt} (hAB : InEquivClass A B) (hBC : InEquivClass B C) :
    InEquivClass A C := by
  rcases hAB with ⟨t₁, rfl | rfl⟩ <;> rcases hBC with ⟨t₂, rfl | rfl⟩
  · exact ⟨t₂ + t₁, Or.inl (translateSet_add C t₂ t₁)⟩
  · exact ⟨t₂ + t₁, Or.inr (translateSet_add (negSet C) t₂ t₁)⟩
  · exact ⟨-t₂ + t₁, Or.inr (by rw [negSet_translateSet, translateSet_add])⟩
  · exact ⟨-t₂ + t₁, Or.inl (by rw [negSet_translateSet, negSet_negSet, translateSet_add])⟩

theorem inEquivClass_negSet (K : Finset Pt) : InEquivClass (negSet K) K :=
  ⟨0, Or.inr (translateSet_zero (negSet K)).symm⟩

theorem inEquivClass_translateSet (K : Finset Pt) (t : Pt) : InEquivClass (translateSet K t) K :=
  ⟨t, Or.inl rfl⟩

theorem inEquivClass_map_equiv (e : Pt ≃+ Pt) {L K : Finset Pt} (h : InEquivClass L K) :
    InEquivClass (L.image (⇑e)) (K.image (⇑e)) := by
  rcases h with ⟨t, rfl | rfl⟩
  · exact ⟨e t, Or.inl (image_equiv_translateSet e K t)⟩
  · exact ⟨e t, Or.inr (by rw [image_equiv_translateSet, image_equiv_negSet])⟩

theorem latticeConvex_translateSet {K : Finset Pt} (hK : LatticeConvex K) (t : Pt) :
    LatticeConvex (translateSet K t) := by
  intro p hp
  let φ : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ) := AffineEquiv.constVAdd ℝ (ℝ × ℝ) (toReal t)
  have hφ : ∀ q : Pt, φ (toReal q) = toReal (q + t) := fun q => by
    simp only [φ, AffineEquiv.constVAdd_apply, vadd_eq_add]
    ext <;> simp [toReal, add_comm]
  have himg : toReal '' ((translateSet K t : Finset Pt) : Set Pt) =
      φ.toAffineMap '' (toReal '' (K : Set Pt)) := by
    ext x
    simp only [translateSet, Finset.coe_image, Set.mem_image, AffineEquiv.coe_toAffineMap]
    constructor
    · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
      exact ⟨toReal r, ⟨r, hr, rfl⟩, hφ r⟩
    · rintro ⟨y, ⟨r, hr, rfl⟩, rfl⟩
      exact ⟨r + t, ⟨r, hr, rfl⟩, (hφ r).symm⟩
  rw [himg, ← AffineMap.image_convexHull] at hp
  obtain ⟨y, hy, hyEq⟩ := hp
  have hyEq' : φ y = toReal p := hyEq
  have hpe : φ (toReal (p - t)) = toReal p := by rw [hφ, sub_add_cancel]
  have hmem : p - t ∈ K := hK (p - t) ((φ.injective (hyEq'.trans hpe.symm)) ▸ hy)
  exact Finset.mem_image.mpr ⟨p - t, hmem, sub_add_cancel p t⟩

theorem latticeConvex_image_equiv (e : Pt ≃+ Pt) {K : Finset Pt} (hK : LatticeConvex K) :
    LatticeConvex (K.image (⇑e)) := by
  rw [image_equiv_eq_map]
  exact latticeConvex_map e hK

theorem latticeConvex_negSet {K : Finset Pt} (hK : LatticeConvex K) :
    LatticeConvex (negSet K) := by
  have h : negSet K = K.image (⇑(AddEquiv.neg Pt)) := rfl
  rw [h]
  exact latticeConvex_image_equiv (AddEquiv.neg Pt) hK

theorem isTwoDim_nonempty {P : Set (ℝ × ℝ)} (hP : IsTwoDim P) : P.Nonempty := by
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ affineSpan ℝ P := by rw [hP]; exact Set.mem_univ _
  obtain ⟨p, hp, _⟩ := (mem_affineSpan_iff_exists ℝ).mp h0
  exact ⟨p, hp⟩

theorem inKZ2_nonempty {K : Finset Pt} (hK : InKZ2 K) : K.Nonempty := by
  obtain ⟨x, hx⟩ := isTwoDim_nonempty hK.2
  rcases hx with ⟨p, hp, _⟩
  exact ⟨p, Finset.mem_coe.mp hp⟩

def realLinearEquiv (e : Pt ≃+ Pt) : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
  LinearEquiv.ofLinearMap (realLin e.toAddMonoidHom) (realLin e.symm.toAddMonoidHom)
    (by
      have a1 := realLin_toReal e.toAddMonoidHom (e.symm (1, 0))
      have a2 := realLin_toReal e.toAddMonoidHom (e.symm (0, 1))
      simp only [AddEquiv.coe_toAddMonoidHom, e.apply_symm_apply] at a1 a2
      have b1 := realLin_toReal e.symm.toAddMonoidHom (1, 0)
      have b2 := realLin_toReal e.symm.toAddMonoidHom (0, 1)
      simp only [AddEquiv.coe_toAddMonoidHom] at b1 b2
      refine LinearMap.ext fun ⟨x, y⟩ => ?_
      change (realLin e.toAddMonoidHom) ((realLin e.symm.toAddMonoidHom) (x, y)) = (x, y)
      have hx : (x, y) = x • toReal (1, 0) + y • toReal (0, 1) := by ext <;> simp [toReal]
      rw [hx, map_add, map_smul, map_smul, map_add, map_smul, map_smul, b1, b2, a1, a2])
    (by
      have a1 := realLin_toReal e.symm.toAddMonoidHom (e (1, 0))
      have a2 := realLin_toReal e.symm.toAddMonoidHom (e (0, 1))
      simp only [AddEquiv.coe_toAddMonoidHom, e.symm_apply_apply] at a1 a2
      have b1 := realLin_toReal e.toAddMonoidHom (1, 0)
      have b2 := realLin_toReal e.toAddMonoidHom (0, 1)
      simp only [AddEquiv.coe_toAddMonoidHom] at b1 b2
      refine LinearMap.ext fun ⟨x, y⟩ => ?_
      change (realLin e.symm.toAddMonoidHom) ((realLin e.toAddMonoidHom) (x, y)) = (x, y)
      have hx : (x, y) = x • toReal (1, 0) + y • toReal (0, 1) := by ext <;> simp [toReal]
      rw [hx, map_add, map_smul, map_smul, map_add, map_smul, map_smul, b1, b2, a1, a2])

theorem isTwoDim_of_affineEquiv (φ : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)) {P : Set (ℝ × ℝ)}
    (hP : IsTwoDim P) : IsTwoDim (φ '' P) :=
  (AffineEquiv.span_eq_top_iff φ).mp hP

theorem isTwoDim_image_equiv (e : Pt ≃+ Pt) {K : Finset Pt}
    (hK : IsTwoDim (toReal '' (K : Set Pt))) :
    IsTwoDim (toReal '' ((K.image (⇑e) : Finset Pt) : Set Pt)) := by
  have hre : ∀ r : Pt, (realLinearEquiv e) (toReal r) = toReal (e r) :=
    fun r => realLin_toReal e.toAddMonoidHom r
  have himg : toReal '' ((K.image (⇑e) : Finset Pt) : Set Pt) =
      (realLinearEquiv e).toAffineEquiv '' (toReal '' (K : Set Pt)) := by
    ext x
    simp only [Finset.coe_image, Set.mem_image, LinearEquiv.coe_toAffineEquiv]
    constructor
    · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
      exact ⟨toReal r, ⟨r, hr, rfl⟩, hre r⟩
    · rintro ⟨y, ⟨r, hr, rfl⟩, rfl⟩
      exact ⟨e r, ⟨r, hr, rfl⟩, (hre r).symm⟩
  rw [himg]
  exact isTwoDim_of_affineEquiv (realLinearEquiv e).toAffineEquiv hK

theorem isTwoDim_translateSet {K : Finset Pt} (t : Pt)
    (hK : IsTwoDim (toReal '' (K : Set Pt))) :
    IsTwoDim (toReal '' ((translateSet K t : Finset Pt) : Set Pt)) := by
  let φ : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ) := AffineEquiv.constVAdd ℝ (ℝ × ℝ) (toReal t)
  have himg : toReal '' ((translateSet K t : Finset Pt) : Set Pt) =
      φ '' (toReal '' (K : Set Pt)) := by
    ext x
    simp only [translateSet, Finset.coe_image, Set.mem_image, φ, AffineEquiv.constVAdd_apply,
      vadd_eq_add]
    constructor
    · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
      refine ⟨toReal r, ⟨r, hr, rfl⟩, ?_⟩
      ext <;> simp [toReal, add_comm]
    · rintro ⟨y, ⟨r, hr, rfl⟩, rfl⟩
      refine ⟨r + t, ⟨r, hr, rfl⟩, ?_⟩
      ext <;> simp [toReal, add_comm]
  rw [himg]
  exact isTwoDim_of_affineEquiv φ hK

theorem isTwoDim_negSet {K : Finset Pt} (hK : IsTwoDim (toReal '' (K : Set Pt))) :
    IsTwoDim (toReal '' ((negSet K : Finset Pt) : Set Pt)) := by
  have h : negSet K = K.image (⇑(AddEquiv.neg Pt)) := rfl
  rw [h]
  exact isTwoDim_image_equiv (AddEquiv.neg Pt) hK

theorem inKZ2_image_equiv (e : Pt ≃+ Pt) {K : Finset Pt} (hK : InKZ2 K) :
    InKZ2 (K.image (⇑e)) :=
  ⟨latticeConvex_image_equiv e hK.1, isTwoDim_image_equiv e hK.2⟩

theorem inKZ2_translateSet {K : Finset Pt} (hK : InKZ2 K) (t : Pt) :
    InKZ2 (translateSet K t) :=
  ⟨latticeConvex_translateSet hK.1 t, isTwoDim_translateSet t hK.2⟩

theorem inKZ2_negSet {K : Finset Pt} (hK : InKZ2 K) :
    InKZ2 (negSet K) :=
  ⟨latticeConvex_negSet hK.1, isTwoDim_negSet hK.2⟩

theorem isPrimitive_ne_zero {u : Pt} (hu : IsPrimitive u) : u ≠ 0 := by
  intro h
  rw [h] at hu
  simp [IsPrimitive] at hu

theorem latticeWidthLE_imp_le0 {K : Finset Pt} {w : ℤ} (hw : LatticeWidthLE K w) :
    LatticeWidthLE0 K w := by
  obtain ⟨u, hu, h⟩ := hw
  exact ⟨u, isPrimitive_ne_zero hu, h⟩

/-! ### Full-dimensionality of `conv S` in AL12 Corollary 2.6 -/

/-- Two non-collinear lattice points together with `0` span `ℝ²` affinely. -/
theorem isTwoDim_of_det_ne_zero {S : Finset Pt} (h0 : (0 : Pt) ∈ S)
    {p₁ p₂ : Pt} (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S)
    (hdet : p₁.1 * p₂.2 - p₁.2 * p₂.1 ≠ 0) :
    IsTwoDim (convexHull ℝ (toReal '' (S : Set Pt))) := by
  unfold IsTwoDim
  rw [eq_top_iff]
  intro x _
  have h0m : (0 : ℝ × ℝ) ∈ convexHull ℝ (toReal '' (S : Set Pt)) :=
    subset_convexHull ℝ _ ⟨0, Finset.mem_coe.mpr h0, by simp [toReal]⟩
  have h1m : toReal p₁ ∈ convexHull ℝ (toReal '' (S : Set Pt)) :=
    subset_convexHull ℝ _ ⟨p₁, Finset.mem_coe.mpr hp₁, rfl⟩
  have h2m : toReal p₂ ∈ convexHull ℝ (toReal '' (S : Set Pt)) :=
    subset_convexHull ℝ _ ⟨p₂, Finset.mem_coe.mpr hp₂, rfl⟩
  have hv1 : toReal p₁ ∈ vectorSpan ℝ (convexHull ℝ (toReal '' (S : Set Pt))) := by
    have := vsub_mem_vectorSpan ℝ h1m h0m
    simpa [vsub_eq_sub] using this
  have hv2 : toReal p₂ ∈ vectorSpan ℝ (convexHull ℝ (toReal '' (S : Set Pt))) := by
    have := vsub_mem_vectorSpan ℝ h2m h0m
    simpa [vsub_eq_sub] using this
  set D : ℝ := (p₁.1 : ℝ) * (p₂.2 : ℝ) - (p₁.2 : ℝ) * (p₂.1 : ℝ)
  have hD : D ≠ 0 := by
    have : (D : ℝ) = ((p₁.1 * p₂.2 - p₁.2 * p₂.1 : ℤ) : ℝ) := by push_cast; rfl
    rw [this]
    exact Int.cast_ne_zero.mpr hdet
  set α : ℝ := (x.1 * (p₂.2 : ℝ) - x.2 * (p₂.1 : ℝ)) / D
  set β : ℝ := ((p₁.1 : ℝ) * x.2 - (p₁.2 : ℝ) * x.1) / D
  have hx : α • toReal p₁ + β • toReal p₂ = x := by
    rcases x with ⟨x1, x2⟩
    simp only [toReal, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
    constructor <;> (apply mul_left_cancel₀ hD; simp only [α, β]; field_simp; ring)
  rw [mem_affineSpan_iff_exists]
  refine ⟨(0 : ℝ × ℝ), h0m, α • toReal p₁ + β • toReal p₂, ?_, ?_⟩
  · exact Submodule.add_mem _ (Submodule.smul_mem _ α hv1) (Submodule.smul_mem _ β hv2)
  · simp [hx]

/-- A non-centrally-symmetric finite set `S` with `0 ∈ S` that is lattice-convex
with respect to `tileLattice k l` has a two-dimensional convex hull `conv S`. -/
theorem isTwoDim_conv_of_cor26 {k l : ℕ} {S : Finset Pt}
    (h0 : (0 : Pt) ∈ S) (hlc : LatticeConvexWrt (tileLattice k l) S)
    (hncs : ¬ CentrallySymmetric S) :
    IsTwoDim (convexHull ℝ (toReal '' (S : Set Pt))) := by
  by_cases hex : ∃ p₁ ∈ S, ∃ p₂ ∈ S, p₁.1 * p₂.2 - p₁.2 * p₂.1 ≠ 0
  · obtain ⟨p₁, hp₁, p₂, hp₂, hdet⟩ := hex
    exact isTwoDim_of_det_ne_zero h0 hp₁ hp₂ hdet
  · exfalso
    push Not at hex
    by_cases hall0 : ∀ p ∈ S, p = 0
    · apply hncs
      refine ⟨0, fun p => ?_⟩
      constructor
      · intro hp; rw [hall0 p hp]; simpa using h0
      · intro hp
        have hneg0 : 0 - p = 0 := hall0 (0 - p) hp
        have hp0 : p = 0 := by
          have := congrArg Neg.neg hneg0
          simpa using this
        rw [hp0]; exact h0
    · push Not at hall0
      obtain ⟨p₀, hp₀S, hp₀0⟩ := hall0
      obtain ⟨i₀, j₀, hp₀eq⟩ := (mem_tileLattice_iff k l p₀).mp (hlc.1 (Finset.mem_coe.mpr hp₀S))
      have hij0 : i₀ ≠ 0 ∨ j₀ ≠ 0 := by
        by_contra h
        push Not at h
        rw [h.1, h.2] at hp₀eq
        exact hp₀0 (by simp [hp₀eq, lcPt])
      set g : ℕ := Int.gcd i₀ j₀
      have hgpos : 0 < (g : ℤ) := by exact_mod_cast Int.gcd_pos_iff.mpr hij0
      obtain ⟨a, ha⟩ := Int.gcd_dvd_left i₀ j₀
      obtain ⟨b, hb⟩ := Int.gcd_dvd_right i₀ j₀
      have hbez := Int.gcd_eq_gcd_ab i₀ j₀
      set u₁ : ℤ := Int.gcdA i₀ j₀
      set u₂ : ℤ := Int.gcdB i₀ j₀
      have hab1 : u₁ * a + u₂ * b = 1 := by
        have h1 : (g : ℤ) * (u₁ * a + u₂ * b) = (g : ℤ) * 1 := by
          linear_combination (-u₁) * ha + (-u₂) * hb - hbez
        exact mul_left_cancel₀ hgpos.ne' h1
      set v : Pt := lcPt k l a b
      have hv_eq : ∀ p ∈ S, ∃ m : ℤ, p = m • v := by
        intro p hp
        obtain ⟨i, j, rfl⟩ := (mem_tileLattice_iff k l p).mp (hlc.1 (Finset.mem_coe.mpr hp))
        have hdet0 := hex (lcPt k l i j) hp p₀ hp₀S
        rw [hp₀eq, lcPt_eq, lcPt_eq] at hdet0
        have hD : (0 : ℤ) < (k : ℤ) + (l : ℤ) + 2 := by omega
        have hcross : ((k : ℤ) + (l : ℤ) + 2) * (i * j₀ - j * i₀) = 0 := by
          linear_combination -hdet0
        have hij : i * j₀ - j * i₀ = 0 := by nlinarith
        have hcross2 : (g : ℤ) * (i * b - j * a) = 0 := by
          linear_combination hij - i * hb + j * ha
        have hib : i * b = j * a := by
          have : i * b - j * a = 0 := mul_left_cancel₀ hgpos.ne' (by simpa using hcross2)
          omega
        refine ⟨u₁ * i + u₂ * j, ?_⟩
        have hia : (u₁ * i + u₂ * j) * a = i := by
          linear_combination i * hab1 - u₂ * hib
        have hjb : (u₁ * i + u₂ * j) * b = j := by
          linear_combination j * hab1 + u₁ * hib
        simp only [v, lcPt_eq, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
        constructor
        · linear_combination (-((k : ℤ) + 1)) * hia.symm + ((l : ℤ) + 1) * hjb.symm
        · linear_combination hia.symm + hjb.symm
      -- Extract integer coordinate function `mOf p` on `S`
      have hcoord : ∀ p : Pt, ∀ m : ℤ, p = m • v →
          m = u₁ * (Int.floor (coordI k l (toReal p))) + u₂ * (Int.floor (coordJ k l (toReal p))) := by
        intro p m hpm
        have hpm' : p = lcPt k l (m * a) (m * b) := by
          rw [hpm]
          simp only [v, lcPt_eq, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
          constructor <;> ring
        rw [hpm', coordI_lcPt, coordJ_lcPt, Int.floor_intCast, Int.floor_intCast]
        linear_combination m * hab1.symm
      let mFn : Pt → ℤ := fun p =>
        u₁ * Int.floor (coordI k l (toReal p)) + u₂ * Int.floor (coordJ k l (toReal p))
      have hS_ne : S.Nonempty := ⟨0, h0⟩
      obtain ⟨pmin, hpminS, hpmin⟩ := S.exists_min_image mFn hS_ne
      obtain ⟨pmax, hpmaxS, hpmax⟩ := S.exists_max_image mFn hS_ne
      set m₁ : ℤ := mFn pmin
      set m₂ : ℤ := mFn pmax
      have hp_eq_m : ∀ p ∈ S, p = mFn p • v := by
        intro p hp
        obtain ⟨m, hm⟩ := hv_eq p hp
        have hmeq : m = mFn p := hcoord p m hm
        rwa [← hmeq]
      have hiff : ∀ p : Pt, p ∈ S ↔ ∃ m : ℤ, m₁ ≤ m ∧ m ≤ m₂ ∧ p = m • v := by
        intro p
        constructor
        · intro hp
          exact ⟨mFn p, hpmin p hp, hpmax p hp, hp_eq_m p hp⟩
        · rintro ⟨m, hm1, hm2, rfl⟩
          have hmemL : m • v ∈ tileLattice k l := by
            refine ⟨m * a, m * b, ?_⟩
            simp only [v, lcPt_eq, w1, w2, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
            constructor <;> ring
          apply hlc.2 _ hmemL
          rcases eq_or_lt_of_le (show m₁ ≤ m₂ from le_trans hm1 hm2) with heq | hlt
          · have : m = m₁ := by omega
            subst this
            rw [← hp_eq_m pmin hpminS]
            exact subset_convexHull ℝ _ ⟨pmin, Finset.mem_coe.mpr hpminS, rfl⟩
          · have hpmin_eq : toReal pmin = (m₁ : ℝ) • toReal v := by
              rw [hp_eq_m pmin hpminS]
              simp [m₁, toReal, Prod.smul_mk]
            have hpmax_eq : toReal pmax = (m₂ : ℝ) • toReal v := by
              rw [hp_eq_m pmax hpmaxS]
              simp [m₂, toReal, Prod.smul_mk]
            have hD : (0 : ℝ) < (m₂ : ℝ) - (m₁ : ℝ) := by exact_mod_cast (sub_pos.mpr hlt)
            set s : ℝ := ((m₂ : ℝ) - (m : ℝ)) / ((m₂ : ℝ) - (m₁ : ℝ))
            set t : ℝ := ((m : ℝ) - (m₁ : ℝ)) / ((m₂ : ℝ) - (m₁ : ℝ))
            have hs : 0 ≤ s := div_nonneg (by exact_mod_cast (sub_nonneg.mpr hm2)) hD.le
            have ht : 0 ≤ t := div_nonneg (by exact_mod_cast (sub_nonneg.mpr hm1)) hD.le
            have hst : s + t = 1 := by
              simp only [s, t]
              rw [← add_div, sub_add_sub_cancel, div_self hD.ne']
            have hcomb : s • toReal pmin + t • toReal pmax = toReal (m • v) := by
              rw [hpmin_eq, hpmax_eq, smul_smul, smul_smul, ← add_smul]
              have hsc : s * (m₁ : ℝ) + t * (m₂ : ℝ) = (m : ℝ) := by
                simp only [s, t]
                field_simp [hD.ne']
                ring
              rw [hsc]
              simp [toReal, Prod.smul_mk]
            rw [← hcomb]
            exact convex_convexHull ℝ (toReal '' (S : Set Pt))
              (subset_convexHull ℝ (toReal '' (S : Set Pt)) ⟨pmin, Finset.mem_coe.mpr hpminS, rfl⟩)
              (subset_convexHull ℝ (toReal '' (S : Set Pt)) ⟨pmax, Finset.mem_coe.mpr hpmaxS, rfl⟩)
              hs ht hst
      apply hncs
      refine ⟨(m₁ + m₂) • v, fun p => ?_⟩
      rw [hiff p, hiff ((m₁ + m₂) • v - p)]
      constructor
      · rintro ⟨m, hm1, hm2, rfl⟩
        refine ⟨m₁ + m₂ - m, by omega, by omega, ?_⟩
        rw [sub_smul]
      · rintro ⟨m, hm1, hm2, hpeq⟩
        refine ⟨m₁ + m₂ - m, by omega, by omega, ?_⟩
        have : p = (m₁ + m₂) • v - m • v := by rw [← hpeq]; abel
        rw [this, sub_smul]

/-! ### Univariate polynomials in `LPoly` and `XPoly` -/

theorem polyToLPoly_coeff (p : Polynomial ℤ) (q : Pt) :
    (polyToLPoly p).coeff q = if q.2 = 0 ∧ 0 ≤ q.1 then p.coeff q.1.toNat else 0 := by
  classical
  simp only [polyToLPoly, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hq : q.2 = 0 ∧ 0 ≤ q.1
  · rw [ite_eq_left hq]
    by_cases hmem : q.1.toNat ∈ p.support
    · rw [Finset.sum_eq_single q.1.toNat]
      · have hpair : ((q.1.toNat : ℤ), (0 : ℤ)) = q := by
          ext
          · exact Int.toNat_of_nonneg hq.2
          · exact hq.1.symm
        rw [hpair]
        simp
      · intro i _ hi
        have hne : ((i : ℤ), (0 : ℤ)) ≠ q := by
          intro heq
          have := congrArg Prod.fst heq
          apply hi
          omega
        simp [hne]
      · intro hnot; exact absurd hmem hnot
    · have hc0 : p.coeff q.1.toNat = 0 := Polynomial.notMem_support_iff.mp hmem
      rw [hc0]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hne : ((i : ℤ), (0 : ℤ)) ≠ q := by
        intro heq
        have := congrArg Prod.fst heq
        apply hmem
        have : i = q.1.toNat := by omega
        rwa [← this]
      simp [hne]
  · rw [ite_eq_right hq]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : ((i : ℤ), (0 : ℤ)) ≠ q := by
      intro heq
      apply hq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      exact ⟨h2.symm, by omega⟩
    simp [hne]

theorem coeff_toLaurent_eq (p : Polynomial ℤ) (k : ℤ) :
    p.toLaurent.coeff k = if 0 ≤ k then p.coeff k.toNat else 0 := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg, Polynomial.coeff_add]
    split_ifs <;> ring
  | monomial n r =>
    have hml : (Polynomial.monomial n r).toLaurent = AddMonoidAlgebra.single (n : ℤ) r := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.toLaurent_C,
        Polynomial.toLaurent_X_pow, LaurentPolynomial.single_eq_C_mul_T]
    rw [hml, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Polynomial.coeff_monomial]
    by_cases hk : 0 ≤ k
    · rw [ite_eq_left hk]
      by_cases hnk : (n : ℤ) = k
      · have hnt : n = k.toNat := by omega
        rw [ite_eq_left hnk, ite_eq_left hnt]
      · have hnt : n ≠ k.toNat := by omega
        rw [ite_eq_right hnk, ite_eq_right hnt]
    · rw [ite_eq_right hk, ite_eq_right (by omega)]

theorem toLaurent_coeff_nat (p : Polynomial ℤ) (n : ℕ) :
    p.toLaurent.coeff (n : ℤ) = p.coeff n := by
  rw [coeff_toLaurent_eq, ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast]

theorem toLaurent_coeff_neg (p : Polynomial ℤ) {k : ℤ} (hk : k < 0) :
    p.toLaurent.coeff k = 0 := by
  rw [coeff_toLaurent_eq, ite_eq_right (not_le.mpr hk)]

theorem row_polyToLPoly (p : Polynomial ℤ) (j : ℤ) :
    row (polyToLPoly p) j = if j = 0 then p.toLaurent else 0 := by
  ext i
  rw [coeff_row, polyToLPoly_coeff]
  by_cases hj : j = 0
  · subst hj
    rw [ite_eq_left rfl]
    by_cases hi : 0 ≤ i
    · rw [ite_eq_left ⟨rfl, hi⟩]
      rw [← toLaurent_coeff_nat, Int.toNat_of_nonneg hi]
    · rw [ite_eq_right (fun h => hi h.2)]
      exact (toLaurent_coeff_neg p (not_le.mp hi)).symm
  · rw [ite_eq_right hj, ite_eq_right (fun h => hj h.1), xcoeff_zero]

theorem row_blockXStep (m g : ℕ) (j : ℤ) :
    row (blockXStep m g) j = if j = 0 then geo (g : ℤ) m else 0 := by
  have h1 : blockXStep m g = ofRows (fun k => if k = 0 then geo (g : ℤ) m else 0) {0} := by
    refine ext_row fun k => ?_
    rw [row_ofRows]
    simp only [blockXStep, Finset.mem_singleton]
    have hsum : ∀ (S : Finset ℕ) (f : ℕ → LPoly), row (∑ i ∈ S, f i) k = ∑ i ∈ S, row (f i) k := by
      intro S f
      induction S using Finset.cons_induction with
      | empty => simp [row_zero]
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, row_add, ih]
    rw [hsum]
    by_cases hk : k = 0
    · subst hk
      simp only [↓reduceIte, geo]
      refine Finset.sum_congr rfl fun i _ => ?_
      ext x
      rw [coeff_row, mono, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, coeff_T]
      simp only [Prod.mk.injEq, and_true, Nat.cast_mul, mul_comm (g : ℤ) (i : ℤ)]
    · simp only [ite_eq_right hk]
      refine Finset.sum_eq_zero fun i _ => ?_
      ext x
      rw [coeff_row, mono, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, xcoeff_zero]
      have hne : (((i * g : ℕ) : ℤ), (0 : ℤ)) ≠ (x, k) := by
        intro h; exact hk (congrArg Prod.snd h).symm
      rw [ite_eq_right hne]
  rw [h1, row_ofRows]
  by_cases hj : j = 0 <;> simp [hj]

theorem toLaurent_blockPoly (m : ℕ) : (blockPoly m).toLaurent = geo 1 m := by
  simp only [blockPoly, geo, map_sum, Polynomial.toLaurent_X_pow, one_mul]

theorem blockXStep_mul_blockPoly (a g : ℕ) :
    polyToLPoly (blockPoly g) * blockXStep a g = blockXStep (a * g) 1 := by
  refine ext_row fun j => ?_
  have h0 : ∀ k, k ≠ 0 → k ≠ 1 → row (blockXStep a g) k = 0 := by
    intro k hk _; rw [row_blockXStep, ite_eq_right hk]
  rw [row_mul_two _ _ h0, row_blockXStep, row_blockXStep, row_blockXStep]
  simp only [one_ne_zero, ↓reduceIte, mul_zero, add_zero, row_polyToLPoly]
  by_cases hj : j = 0
  · subst hj
    simp only [↓reduceIte, toLaurent_blockPoly]
    by_cases hg : g = 0
    · subst hg; simp [geo]
    · have hX : (T 1 - 1 : XPoly) ≠ 0 := T_sub_one_ne_zero one_ne_zero
      refine mul_left_cancel₀ hX ?_
      calc (T 1 - 1) * (geo 1 g * geo (g : ℤ) a)
          = ((T 1 - 1) * geo 1 g) * geo (g : ℤ) a := by ring
        _ = (T (g : ℤ) - 1) * geo (g : ℤ) a := by rw [T_sub_one_mul_geo, one_mul]
        _ = T ((g : ℤ) * a) - 1 := T_sub_one_mul_geo (g : ℤ) a
        _ = (T 1 - 1) * geo 1 (a * g) := by
            rw [T_sub_one_mul_geo, one_mul, Nat.cast_mul, mul_comm]
  · simp [hj]

theorem genFun_trapezoid_eq_blockXStep (N n : ℕ) (hN : 1 ≤ N) (hn : 1 ≤ n) :
    genFun (trapezoid (N - 1) (n - 1)) =
      blockXStep N 1 + mono (0, 1) * blockXStep n 1 := by
  refine ext_row fun j => ?_
  rw [row_add, row_mono_mul, row_blockXStep, row_blockXStep, T_zero, one_mul]
  ext i
  simp only [coeff_row, coeff_genFun, mem_trapezoid]
  by_cases hj0 : j = 0
  · subst hj0
    simp only [↓reduceIte, zero_sub, show (-1 : ℤ) ≠ 0 by omega, add_zero]
    have hgeo : geo ((1 : ℕ) : ℤ) N = ivl 0 (N : ℤ) := by
      ext k
      rw [coeff_ivl]
      simp only [geo, Nat.cast_one, one_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, coeff_T]
      by_cases hk : 0 ≤ k ∧ k < N
      · rw [ite_eq_left hk]
        rw [Finset.sum_eq_single k.toNat]
        · simp [Int.toNat_of_nonneg hk.1]
        · intro b _ hb; simp [show (b : ℤ) ≠ k by omega]
        · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; omega
      · rw [ite_eq_right hk]
        refine Finset.sum_eq_zero fun b hb => ?_
        rw [Finset.mem_range] at hb
        simp [show (b : ℤ) ≠ k by omega]
    rw [hgeo, coeff_ivl]
    have : (0 ≤ i ∧ i ≤ ((N - 1 : ℕ) : ℤ)) ↔ (0 ≤ i ∧ i < (N : ℤ)) := by omega
    simp [this]
  · by_cases hj1 : j = 1
    · subst hj1
      simp only [hj0, ↓reduceIte, sub_self, zero_add]
      have hgeo : geo ((1 : ℕ) : ℤ) n = ivl 0 (n : ℤ) := by
        ext k
        rw [coeff_ivl]
        simp only [geo, Nat.cast_one, one_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, coeff_T]
        by_cases hk : 0 ≤ k ∧ k < n
        · rw [ite_eq_left hk]
          rw [Finset.sum_eq_single k.toNat]
          · simp [Int.toNat_of_nonneg hk.1]
          · intro b _ hb; simp [show (b : ℤ) ≠ k by omega]
          · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; omega
        · rw [ite_eq_right hk]
          refine Finset.sum_eq_zero fun b hb => ?_
          rw [Finset.mem_range] at hb
          simp [show (b : ℤ) ≠ k by omega]
      rw [hgeo, coeff_ivl]
      have : (0 ≤ i ∧ i ≤ ((n - 1 : ℕ) : ℤ)) ↔ (0 ≤ i ∧ i < (n : ℤ)) := by omega
      simp [this]
    · simp [hj0, hj1, show j - 1 ≠ 0 by omega]

theorem polyToLPoly_mul (p q : Polynomial ℤ) :
    polyToLPoly (p * q) = polyToLPoly p * polyToLPoly q := by
  refine ext_row fun j => ?_
  have h0 : ∀ k, k ≠ 0 → k ≠ 1 → row (polyToLPoly q) k = 0 := by
    intro k hk _; rw [row_polyToLPoly, ite_eq_right hk]
  rw [row_mul_two _ _ h0, row_polyToLPoly, row_polyToLPoly, row_polyToLPoly, row_polyToLPoly,
    row_polyToLPoly]
  have h10 : (1 : ℤ) ≠ 0 := by omega
  by_cases hj : j = 0
  · subst hj; simp [h10, map_mul]
  · simp [hj, h10]

theorem polyToLPoly_one : polyToLPoly 1 = 1 := by
  ext ⟨i, j⟩
  rw [polyToLPoly_coeff, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  by_cases h : (0 : Pt) = (i, j)
  · rw [ite_eq_left h]
    have h0 : ((0 : ℤ), (0 : ℤ)) = (i, j) := h
    rcases Prod.mk.inj h0 with ⟨hi, hj⟩
    subst hi; subst hj; simp
  · rw [ite_eq_right h]
    split_ifs with hcond
    · have hi0 : i.toNat ≠ 0 := by
        intro hz; apply h; ext
        · dsimp; omega
        · exact hcond.1.symm
      simp [Polynomial.coeff_one, hi0]
    · rfl

/-! ### Coprime geometric-sum divisibility and `c * q = blockPoly g` in `ℤ[x]` -/

/-- Every nonzero `f : XPoly` shifts to `T k * p.toLaurent` with `p.coeff 0 ≠ 0`. -/
theorem exists_shift_poly_coeff_zero_ne {f : XPoly} (hf : f ≠ 0) :
    ∃ (k : ℤ) (p : Polynomial ℤ), p.coeff 0 ≠ 0 ∧ f = T k * p.toLaurent := by
  classical
  have hne : f.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (fun h => hf (AddMonoidAlgebra.coeff_eq_zero.1 h))
  obtain ⟨k, hkmem, hkmin⟩ := f.coeff.support.exists_min_image id hne
  set f' : XPoly := T (-k) * f
  have hf'_zero : ∀ m : ℤ, m < 0 → f'.coeff m = 0 := by
    intro m hm
    rw [coeff_T_mul, sub_neg_eq_add]
    by_contra hne0
    have hmem : m + k ∈ f.coeff.support := Finsupp.mem_support_iff.mpr hne0
    have := hkmin (m + k) hmem
    simp only [id_eq] at this
    omega
  let p : Polynomial ℤ := ∑ m ∈ f'.coeff.support, Polynomial.monomial m.toNat (f'.coeff m)
  have hp_coeff : ∀ n : ℕ, p.coeff n = f'.coeff (n : ℤ) := by
    intro n
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hmem : (n : ℤ) ∈ f'.coeff.support
    · rw [Finset.sum_eq_single (n : ℤ)]
      · simp
      · intro m hm hne'
        have hm0 : 0 ≤ m := by
          by_contra hlt
          exact (Finsupp.mem_support_iff.mp hm) (hf'_zero m (not_le.mp hlt))
        have : m.toNat ≠ n := by omega
        simp [this]
      · intro hnot; exact absurd hmem hnot
    · have h0 : f'.coeff (n : ℤ) = 0 := Finsupp.notMem_support_iff.mp hmem
      rw [h0]
      refine Finset.sum_eq_zero fun m hm => ?_
      have hm0 : 0 ≤ m := by
        by_contra hlt
        exact (Finsupp.mem_support_iff.mp hm) (hf'_zero m (not_le.mp hlt))
      have hne' : m ≠ (n : ℤ) := fun heq => hmem (heq ▸ hm)
      have : m.toNat ≠ n := by omega
      simp [this]
  have hp0 : p.coeff 0 ≠ 0 := by
    rw [hp_coeff 0, Nat.cast_zero, coeff_T_mul, sub_neg_eq_add, zero_add]
    exact Finsupp.mem_support_iff.mp hkmem
  have hpl : p.toLaurent = f' := by
    ext m
    by_cases hm : 0 ≤ m
    · rw [show m = (m.toNat : ℤ) from (Int.toNat_of_nonneg hm).symm,
        toLaurent_coeff_nat, hp_coeff]
    · rw [toLaurent_coeff_neg p (not_le.mp hm), hf'_zero m (not_le.mp hm)]
  refine ⟨k, p, hp0, ?_⟩
  rw [hpl]
  simp only [f', ← mul_assoc, ← T_add, add_neg_cancel, T_zero, one_mul]

/-- The polynomial `∑_{i < m} X^(i * g)` in `ℤ[X]`. -/
def geoPoly (g m : ℕ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range m, Polynomial.X ^ (i * g)

theorem toLaurent_geoPoly (g m : ℕ) : (geoPoly g m).toLaurent = geo (g : ℤ) m := by
  simp only [geoPoly, geo, map_sum, Polynomial.toLaurent_X_pow, Nat.cast_mul, mul_comm (g : ℤ)]

theorem X_pow_sub_one_mul_geoPoly (g m : ℕ) :
    (Polynomial.X ^ g - 1) * geoPoly g m = Polynomial.X ^ (m * g) - 1 := by
  apply Polynomial.toLaurent_injective
  simp only [map_mul, map_sub, map_one, Polynomial.toLaurent_X_pow, toLaurent_geoPoly,
    Nat.cast_mul, mul_comm (m : ℤ) (g : ℤ)]
  exact T_sub_one_mul_geo (g : ℤ) m

theorem geoPoly_monic {g m : ℕ} (hg : 1 ≤ g) (hm : 1 ≤ m) : (geoPoly g m).Monic := by
  have h1 : ((Polynomial.X ^ g - 1 : Polynomial ℤ)).Monic := by
    simpa using Polynomial.monic_X_pow_sub_C (1 : ℤ) (by omega : g ≠ 0)
  have h2 : ((Polynomial.X ^ (m * g) - 1 : Polynomial ℤ)).Monic := by
    simpa using Polynomial.monic_X_pow_sub_C (1 : ℤ) (Nat.mul_ne_zero (by omega) (by omega))
  rw [← X_pow_sub_one_mul_geoPoly g m] at h2
  exact Polynomial.Monic.of_mul_monic_left h1 h2

/-- If `z ^ N = 1` and `z ^ n = 1` in `ℂ`, then `z ^ (Nat.gcd N n) = 1`. -/
theorem complex_pow_gcd_eq_one {z : ℂ} {N n : ℕ} (hN : z ^ N = 1) (hn : z ^ n = 1) :
    z ^ Nat.gcd N n = 1 := by
  induction N, n using Nat.gcd.induction with
  | H0 b => simpa using hn
  | H1 a b ha ih =>
    have hrem : z ^ (b % a) = 1 := by
      have hdiv := Nat.div_add_mod b a
      have h1 : z ^ (a * (b / a) + b % a) = 1 := by rw [hdiv]; exact hn
      rw [pow_add, pow_mul, hN, one_pow, one_mul] at h1
      exact h1
    rw [Nat.gcd_rec]
    exact ih hrem hN

/-- Coprime geometric sums: for `g = gcd(N, n)`, `a = geo g (N/g)`, `b = geo g (n/g)`,
if `a * Q = T t0 * b * P` in `XPoly`, then `a ∣ P` in `XPoly`. -/
theorem dvd_of_geo_mul_eq {N n : ℕ} (hn : 1 ≤ n) (hNn : n < N) {P Q : XPoly} {t0 : ℤ}
    (haQ : geo (Nat.gcd N n : ℤ) (N / Nat.gcd N n) * Q =
      T t0 * geo (Nat.gcd N n : ℤ) (n / Nat.gcd N n) * P) :
    geo (Nat.gcd N n : ℤ) (N / Nat.gcd N n) ∣ P := by
  set g := Nat.gcd N n
  set A := N / g
  set B := n / g
  have hg : 1 ≤ g := Nat.gcd_pos_of_pos_left n (by omega)
  have hAg : A * g = N := Nat.div_mul_cancel (Nat.gcd_dvd_left N n)
  have hBg : B * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_right N n)
  have hA1 : 1 ≤ A := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left N n)) hg
  have hB1 : 1 ≤ B := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right N n)) hg
  by_cases hP0 : P = 0
  · rw [hP0]; exact dvd_zero _
  obtain ⟨kP, p, -, hPeq⟩ := exists_shift_poly_coeff_zero_ne hP0
  by_cases hQ0 : Q = 0
  · rw [hQ0, mul_zero] at haQ
    have hb0 : geo (g : ℤ) B ≠ 0 := geo_ne_zero (g : ℤ) (by omega)
    have htb : T t0 * geo (g : ℤ) B ≠ 0 := mul_ne_zero (T_ne_zero t0) hb0
    exact absurd ((mul_eq_zero.mp haQ.symm).resolve_left htb) hP0
  obtain ⟨kQ, q, -, hQeq⟩ := exists_shift_poly_coeff_zero_ne hQ0
  -- Clear negative powers of `T` to an equation in `ℤ[X]`
  set shift : ℤ := max (max (-kQ) (-(t0 + kP))) 0
  have hshift1 : 0 ≤ shift + kQ := by omega
  have hshift2 : 0 ≤ shift + t0 + kP := by omega
  set m₁ : ℕ := (shift + kQ).toNat
  set m₂ : ℕ := (shift + t0 + kP).toNat
  have hpoly : geoPoly g A * (q * Polynomial.X ^ m₁) =
      geoPoly g B * p * Polynomial.X ^ m₂ := by
    apply Polynomial.toLaurent_injective
    simp only [map_mul, toLaurent_geoPoly, Polynomial.toLaurent_X_pow]
    have hm1 : (m₁ : ℤ) = shift + kQ := Int.toNat_of_nonneg hshift1
    have hm2 : (m₂ : ℤ) = shift + t0 + kP := Int.toNat_of_nonneg hshift2
    rw [hm1, hm2]
    have hmul := congrArg (T shift * ·) haQ
    rw [hQeq, hPeq] at hmul
    have hT1 : (T shift * T kQ : XPoly) = T (shift + kQ) := (T_add shift kQ).symm
    have hT2 : (T shift * T t0 * T kP : XPoly) = T (shift + t0 + kP) := by
      rw [← T_add, ← T_add]
    linear_combination hmul - (geo (g : ℤ) A * q.toLaurent) * hT1 +
      (geo (g : ℤ) B * p.toLaurent) * hT2
  -- Pass to `ℂ[X]` and show `geoPoly g A` divides `p` in `ℂ[X]`
  have hinj : Function.Injective (Int.castRingHom ℂ) := (Int.castRingHom ℂ).injective_int
  have hmon : (geoPoly g A).Monic := geoPoly_monic hg hA1
  have ha0 : geoPoly g A ≠ 0 := hmon.ne_zero
  have haC0 : (geoPoly g A).map (Int.castRingHom ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff hinj).mpr ha0
  have hp0 : p ≠ 0 := by
    rintro rfl; rw [map_zero, mul_zero] at hPeq; exact hP0 hPeq
  have hpC0 : p.map (Int.castRingHom ℂ) ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hp0
  have ha_dvd_XN : (geoPoly g A).map (Int.castRingHom ℂ) ∣ (Polynomial.X ^ N - 1 : Polynomial ℂ) := by
    have h1 : geoPoly g A ∣ Polynomial.X ^ N - 1 :=
      ⟨Polynomial.X ^ g - 1, by rw [mul_comm, X_pow_sub_one_mul_geoPoly, hAg]⟩
    simpa using Polynomial.map_dvd (Int.castRingHom ℂ) h1
  have hsep : ((geoPoly g A).map (Int.castRingHom ℂ)).Separable := by
    refine Polynomial.Separable.of_dvd ?_ ha_dvd_XN
    simpa using Polynomial.separable_X_pow_sub_C (1 : ℂ)
      (Nat.cast_ne_zero.mpr (by omega : N ≠ 0)) one_ne_zero
  have hroots : ((geoPoly g A).map (Int.castRingHom ℂ)).roots ≤
      (p.map (Int.castRingHom ℂ)).roots := by
    refine (Multiset.le_iff_subset (Polynomial.nodup_roots hsep)).mpr ?_
    intro z hz
    rw [Polynomial.mem_roots haC0, Polynomial.IsRoot.def] at hz
    rw [Polynomial.mem_roots hpC0, Polynomial.IsRoot.def]
    have hzN : z ^ N = 1 := by
      obtain ⟨r, hr⟩ := ha_dvd_XN
      have h := congrArg (Polynomial.eval z) hr
      simp [hz] at h
      exact sub_eq_zero.mp h
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega : N ≠ 0)] at hzN
      exact zero_ne_one hzN
    have hzg : z ^ g ≠ 1 := by
      intro h1
      have hev : Polynomial.eval z ((geoPoly g A).map (Int.castRingHom ℂ)) = (A : ℂ) := by
        simp only [geoPoly, Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X]
        have : ∀ i ∈ Finset.range A, z ^ (i * g) = 1 := fun i _ => by
          rw [mul_comm, pow_mul, h1, one_pow]
        rw [Finset.sum_congr rfl this]
        simp
      rw [hz] at hev
      exact (Nat.cast_ne_zero.mpr (by omega : A ≠ 0)) hev.symm
    have hzb : Polynomial.eval z ((geoPoly g B).map (Int.castRingHom ℂ)) ≠ 0 := by
      intro h0
      have hmul := congrArg (Polynomial.eval z)
        (congrArg (Polynomial.map (Int.castRingHom ℂ)) (X_pow_sub_one_mul_geoPoly g B))
      simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_one, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one, h0, mul_zero, hBg] at hmul
      have hzn : z ^ n = 1 := sub_eq_zero.mp hmul.symm
      exact hzg (complex_pow_gcd_eq_one hzN hzn)
    have hpolyC := congrArg (Polynomial.eval z)
      (congrArg (Polynomial.map (Int.castRingHom ℂ)) hpoly)
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hz, zero_mul] at hpolyC
    have hzm2 : z ^ m₂ ≠ 0 := pow_ne_zero m₂ hz0
    have h1 := (mul_eq_zero.mp hpolyC.symm).resolve_right hzm2
    exact (mul_eq_zero.mp h1).resolve_left hzb
  have hdvdC : (geoPoly g A).map (Int.castRingHom ℂ) ∣ p.map (Int.castRingHom ℂ) :=
    (IsAlgClosed.dvd_iff_roots_le_roots haC0 hpC0).mpr hroots
  -- Descend from `ℂ[X]` to `ℤ[X]` via `modByMonic`
  have hrem0 : p %ₘ geoPoly g A = 0 := by
    by_cases hAeq1 : geoPoly g A = 1
    · rw [hAeq1, Polynomial.modByMonic_one]
    · by_contra hne
      have hremC0 : (p %ₘ geoPoly g A).map (Int.castRingHom ℂ) ≠ 0 :=
        (Polynomial.map_ne_zero_iff hinj).mpr hne
      have hmod := Polynomial.modByMonic_add_div p (geoPoly g A)
      have hrem_dvd : (geoPoly g A).map (Int.castRingHom ℂ) ∣
          (p %ₘ geoPoly g A).map (Int.castRingHom ℂ) := by
        have hsum : (p %ₘ geoPoly g A).map (Int.castRingHom ℂ) =
            p.map (Int.castRingHom ℂ) -
              (geoPoly g A).map (Int.castRingHom ℂ) * (p /ₘ geoPoly g A).map (Int.castRingHom ℂ) := by
          have := congrArg (Polynomial.map (Int.castRingHom ℂ)) hmod
          simp only [Polynomial.map_add, Polynomial.map_mul] at this
          exact eq_sub_of_add_eq this
        rw [hsum]
        exact dvd_sub hdvdC (dvd_mul_right _ _)
      have hdeg_le := (hmon.map (Int.castRingHom ℂ)).natDegree_le_of_dvd hremC0 hrem_dvd
      rw [Polynomial.natDegree_map_eq_of_injective hinj,
        Polynomial.natDegree_map_eq_of_injective hinj] at hdeg_le
      have hdeg_lt := Polynomial.natDegree_modByMonic_lt p hmon hAeq1
      omega
  have hdiv : p = geoPoly g A * (p /ₘ geoPoly g A) := by
    have := Polynomial.modByMonic_add_div p (geoPoly g A)
    rw [hrem0, zero_add] at this
    exact this.symm
  refine ⟨T kP * (p /ₘ geoPoly g A).toLaurent, ?_⟩
  conv_lhs => rw [hPeq, hdiv]
  rw [map_mul, toLaurent_geoPoly]
  ring

/-- If `f₁ * f₂ = T s * (blockPoly g).toLaurent` in `XPoly` (`1 ≤ g`), then up to
monomials `f₁` and `f₂` are `c.toLaurent` and `q.toLaurent` with `c * q = blockPoly g`
in `Polynomial ℤ`. -/
theorem factor_blockPoly_of_xpoly {g : ℕ} (hg : 1 ≤ g) {f₁ f₂ : XPoly} {s : ℤ}
    (h : f₁ * f₂ = T s * (blockPoly g).toLaurent) :
    ∃ (c q : Polynomial ℤ) (k₁ k₂ : ℤ),
      c * q = blockPoly g ∧ f₁ = T k₁ * c.toLaurent ∧ f₂ = T k₂ * q.toLaurent := by
  have hbg0 : (blockPoly g).toLaurent ≠ 0 := by
    rw [toLaurent_blockPoly]; exact geo_ne_zero 1 (by omega)
  have hf1 : f₁ ≠ 0 := by
    rintro rfl; rw [zero_mul] at h; exact mul_ne_zero (T_ne_zero s) hbg0 h.symm
  have hf2 : f₂ ≠ 0 := by
    rintro rfl; rw [mul_zero] at h; exact mul_ne_zero (T_ne_zero s) hbg0 h.symm
  obtain ⟨k₁, c, hc0, hf1eq⟩ := exists_shift_poly_coeff_zero_ne hf1
  obtain ⟨k₂, q, hq0, hf2eq⟩ := exists_shift_poly_coeff_zero_ne hf2
  have hcq : (c * q).toLaurent = T (s - k₁ - k₂) * (blockPoly g).toLaurent := by
    rw [map_mul]
    have hT : (T (-k₁ - k₂) * T k₁ * T k₂ : XPoly) = 1 := by
      rw [← T_add, ← T_add]; exact T_eq_one (by ring)
    have hTs : (T (-k₁ - k₂) * T s : XPoly) = T (s - k₁ - k₂) := by
      rw [← T_add]; exact T_congr (by ring)
    rw [hf1eq, hf2eq] at h
    linear_combination T (-k₁ - k₂) * h - (c.toLaurent * q.toLaurent) * hT +
      (blockPoly g).toLaurent * hTs
  have hbg_c0 : (blockPoly g).coeff 0 = 1 := by
    simp only [blockPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi; simp [Ne.symm hi]
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr hg)
  have hm0 : s - k₁ - k₂ = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hc := congrArg (fun F : XPoly => F.coeff (s - k₁ - k₂)) hcq
      rw [toLaurent_coeff_neg (c * q) hlt, coeff_T_mul, sub_self,
        show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, toLaurent_coeff_nat, hbg_c0] at hc
      exact zero_ne_one hc
    · have hc := congrArg (fun F : XPoly => F.coeff 0) hcq
      rw [coeff_T_mul, zero_sub,
        toLaurent_coeff_neg (blockPoly g) (neg_lt_zero.mpr hgt),
        show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, toLaurent_coeff_nat,
        Polynomial.mul_coeff_zero] at hc
      exact mul_ne_zero hc0 hq0 hc
  rw [hm0, T_zero, one_mul] at hcq
  exact ⟨c, q, k₁, k₂, Polynomial.toLaurent_injective hcq, hf1eq, hf2eq⟩

end HomometricPlanarLatticeConvexSets
