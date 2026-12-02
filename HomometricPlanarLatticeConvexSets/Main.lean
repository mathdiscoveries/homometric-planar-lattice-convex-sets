/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HomometricPlanarLatticeConvexSets.Defs
import HomometricPlanarLatticeConvexSets.W1Full

set_option autoImplicit false

/-!
# Main theorem entrypoints for `HomometricPlanarLatticeConvexSets`

Discharges all six headline statements of `Spec.lean` in the exact same public
Mathlib import environment (`public import Defs`, private `import W1Full`),
guaranteeing kernel-level type equality against `Spec.lean`.
-/

@[expose] public noncomputable section

namespace HomometricPlanarLatticeConvexSets

open scoped BigOperators

/-- **Theorem W1(i).** -/
theorem theorem_W1_i (K L : Finset Pt) (hK : InKZ2 K) (hL : InKZ2 L)
    (hKL : Homometric K L) (h₁ h₂ : LPoly) (hRS : IsRSFactorization K L h₁ h₂)
    (h2d : IsTwoDim (newtonPoly h₂)) (hw1 : HasLatticeWidth h₂.coeff.support 1)
    (hncs : ¬ IsCentrallySymmetricSet (newtonPoly h₂)) :
    ∃ (e : Pt ≃+ Pt) (tK tL : Pt) (N n a b : ℕ) (S : Finset Pt)
      (c q : Polynomial ℤ) (σ : ℤ) (v₁ v₂ : Pt),
      1 ≤ n ∧ n < N ∧
      a * Nat.gcd N n = N ∧ b * Nat.gcd N n = n ∧
      IsDirectSum S (trapezoid (N - 1) (n - 1)) (translateSet (K.image e) tK) ∧
      IsDirectSum S (negSet (trapezoid (N - 1) (n - 1))) (translateSet (L.image e) tL) ∧
      (σ = 1 ∨ σ = -1) ∧ c * q = blockPoly (Nat.gcd N n) ∧
      AddMonoidAlgebra.mapDomain (⇑e) h₂ =
        σ • (mono v₂ * (polyToLPoly c *
          (blockXStep a (Nat.gcd N n) + mono (0, 1) * blockXStep b (Nat.gcd N n)))) ∧
      AddMonoidAlgebra.mapDomain (⇑e) h₁ =
        σ • (mono v₁ * (polyToLPoly q * genFun S)) :=
  theorem_W1_i_proof K L hK hL hKL h₁ h₂ hRS h2d hw1 hncs

/-- **Theorem W1(ii).** -/
theorem theorem_W1_ii (K L : Finset Pt) (hK : InKZ2 K) (hL : InKZ2 L)
    (hKL : NontriviallyHomometric K L) (h₁ h₂ : LPoly)
    (hRS : IsRSFactorization K L h₁ h₂) (h2d : IsTwoDim (newtonPoly h₂))
    (hw1 : HasLatticeWidth h₂.coeff.support 1)
    (hncs : ¬ IsCentrallySymmetricSet (newtonPoly h₂)) :
    (∃ (e : Pt ≃+ Pt) (tK tL : Pt) (n : ℕ) (S : Finset Pt) (σ : ℤ) (v₁ v₂ : Pt),
      IsAL12Cor26PairWith n S (translateSet (K.image e) tK) (translateSet (L.image e) tL) ∧
      (σ = 1 ∨ σ = -1) ∧
      AddMonoidAlgebra.mapDomain (⇑e) h₂ = σ • (mono v₂ * genFun (trapezoid n (n - 1))) ∧
      AddMonoidAlgebra.mapDomain (⇑e) h₁ = σ • (mono v₁ * genFun S)) ∧
    GeometricallyConstructible K L ∧
    (∀ (e : Pt ≃+ Pt) (tK tL : Pt) (N n : ℕ) (S : Finset Pt) (c q : Polynomial ℤ),
      1 ≤ n → n < N →
      IsDirectSum S (trapezoid (N - 1) (n - 1)) (translateSet (K.image e) tK) →
      IsDirectSum S (negSet (trapezoid (N - 1) (n - 1))) (translateSet (L.image e) tL) →
      c * q = blockPoly (Nat.gcd N n) →
      N = n + 1 ∧ Nat.gcd N n = 1 ∧ (c = 1 ∨ c = -1)) :=
  theorem_W1_ii_proof K L hK hL hKL h₁ h₂ hRS h2d hw1 hncs

/-- **Theorem W1(iii).** -/
theorem theorem_W1_iii (K L : Finset Pt) (hK : InKZ2 K) (hL : InKZ2 L)
    (hKL : Homometric K L) (h₁ h₂ : LPoly) (hRS : IsRSFactorization K L h₁ h₂)
    (h2d : IsTwoDim (newtonPoly h₁)) (hw1 : HasLatticeWidth h₁.coeff.support 1)
    (hncs : ¬ IsCentrallySymmetricSet (newtonPoly h₁)) :
    (∃ (e : Pt ≃+ Pt) (tK tL : Pt) (N n a b : ℕ) (S : Finset Pt)
      (c q : Polynomial ℤ) (σ : ℤ) (v₁ v₂ : Pt),
      1 ≤ n ∧ n < N ∧
      a * Nat.gcd N n = N ∧ b * Nat.gcd N n = n ∧
      IsDirectSum S (trapezoid (N - 1) (n - 1)) (translateSet (K.image e) tK) ∧
      IsDirectSum S (negSet (trapezoid (N - 1) (n - 1)))
        (translateSet ((negSet L).image e) tL) ∧
      (σ = 1 ∨ σ = -1) ∧ c * q = blockPoly (Nat.gcd N n) ∧
      AddMonoidAlgebra.mapDomain (⇑e) h₁ =
        σ • (mono v₁ * (polyToLPoly c *
          (blockXStep a (Nat.gcd N n) + mono (0, 1) * blockXStep b (Nat.gcd N n)))) ∧
      AddMonoidAlgebra.mapDomain (⇑e) h₂ =
        σ • (mono v₂ * (polyToLPoly q * genFun S))) ∧
    (¬ InEquivClass L K →
      (∃ (e : Pt ≃+ Pt) (tK tL : Pt) (n : ℕ) (S : Finset Pt) (σ : ℤ) (v₁ v₂ : Pt),
        IsAL12Cor26PairWith n S (translateSet (K.image e) tK)
          (translateSet ((negSet L).image e) tL) ∧
        (σ = 1 ∨ σ = -1) ∧
        AddMonoidAlgebra.mapDomain (⇑e) h₁ = σ • (mono v₁ * genFun (trapezoid n (n - 1))) ∧
        AddMonoidAlgebra.mapDomain (⇑e) h₂ = σ • (mono v₂ * genFun S)) ∧
      GeometricallyConstructible K L ∧
      (∀ (e : Pt ≃+ Pt) (tK tL : Pt) (N n : ℕ) (S : Finset Pt) (c q : Polynomial ℤ),
        1 ≤ n → n < N →
        IsDirectSum S (trapezoid (N - 1) (n - 1)) (translateSet (K.image e) tK) →
        IsDirectSum S (negSet (trapezoid (N - 1) (n - 1)))
          (translateSet ((negSet L).image e) tL) →
        c * q = blockPoly (Nat.gcd N n) →
        N = n + 1 ∧ Nat.gcd N n = 1 ∧ (c = 1 ∨ c = -1))) :=
  theorem_W1_iii_proof K L hK hL hKL h₁ h₂ hRS h2d hw1 hncs

/-- **Corollary W1.2.** -/
theorem corollary_W1_2 (K L : Finset Pt) (hK : InKZ2 K) (hL : InKZ2 L)
    (hKL : NontriviallyHomometric K L) (hw : LatticeWidthLE K 3) :
    EquivToAL12Cor26Pair K L :=
  corollary_W1_2_proof K L hK hL hKL hw

/-- **Corollary W1.3.** -/
theorem corollary_W1_3 (K L : Finset Pt) (hK : InKZ2 K) (hL : InKZ2 L)
    (hKL : NontriviallyHomometric K L)
    (hnot : ¬ GeometricallyConstructible K L ∨
      (GeometricallyConstructible K L ∧ ¬ EquivToAL12Cor26Pair K L)) :
    (∀ h₁ h₂ : LPoly, IsRSFactorization K L h₁ h₂ →
      LatticeWidthGE h₁.coeff.support 2 ∧ LatticeWidthGE h₂.coeff.support 2) ∧
    LatticeWidthGE K 4 ∧ LatticeWidthGE L 4 :=
  corollary_W1_3_proof K L hK hL hKL hnot

/-- **Corollary W1.5.** -/
theorem corollary_W1_5 (K L : Finset Pt) (hK : InKZ2 K) (hL : InKZ2 L)
    (N n : ℕ) (hn : 1 ≤ n) (hNn : n + 2 ≤ N) (S : Finset Pt)
    (hKS : IsDirectSum S (trapezoid (N - 1) (n - 1)) K)
    (hLS : IsDirectSum S (negSet (trapezoid (N - 1) (n - 1))) L) :
    (∃ (t : Pt) (p q : ℕ), S = translateSet (parallelogram N n p q) t) ∧
    InEquivClass L K :=
  corollary_W1_5_proof K L hK hL N n hn hNn S hKS hLS

end HomometricPlanarLatticeConvexSets
