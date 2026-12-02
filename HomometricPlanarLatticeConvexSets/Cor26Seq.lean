/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Tactic.Linarith

set_option autoImplicit false

/-!
# Pure integer sequence lemmas for AL12 Corollary 2.6

Given a predicate `e : ℤ → Prop` and an integer sequence `b : ℤ → ℤ` stepping by
`b h = b (h - 1) + (if e h then 0 else 1)` on `(H1, H2]`:

* `seq_mono`, `seq_const`, `seq_lin`: basic monotonicity, constant and linear stretches;
* `seq_two`: if `(1, 0)` never occurs in `(H1, H2]`, then for any `h0`,
  `e` holds on `(h0, H2]` or fails on `(H1, h0]`;
* `seq_tri`: if neither `(1, 1, 0)` nor `(1, 0, 0)` occurs in `(H1, H2]`, then for any
  `h0 ∈ [H1, H2]`, `e` holds on `(h0, H2]`, or fails on `(H1, h0]`, or the walk
  `h ↦ 2 * b h - h` satisfies `2 * b h - h ≤ 2 * b h0 - h0 + 1` on `[H1, H2]`.
-/

@[expose] public noncomputable section

namespace HomometricPlanarLatticeConvexSets

open Classical

/-- Monotonicity and 1-Lipschitz bound for a `{0, 1}`-increment sequence. -/
theorem seq_mono {H1 H2 : ℤ} {b : ℤ → ℤ} {e : ℤ → Prop}
    (hb : ∀ h, H1 < h → h ≤ H2 → b h = b (h - 1) + if e h then 0 else 1)
    {h1 h2 : ℤ} (h1lo : H1 ≤ h1) (h12 : h1 ≤ h2) (h2hi : h2 ≤ H2) :
    b h1 ≤ b h2 ∧ b h2 - b h1 ≤ h2 - h1 := by
  suffices ∀ n : ℕ, h1 + n ≤ H2 → b h1 ≤ b (h1 + n) ∧ b (h1 + n) - b h1 ≤ n by
    have h := this (h2 - h1).toNat (by omega)
    have heq : h1 + ((h2 - h1).toNat : ℤ) = h2 := by omega
    rw [heq] at h
    exact ⟨h.1, by omega⟩
  intro n
  induction n with
  | zero =>
    intro _
    simp
  | succ n ih =>
    intro hle
    have hprev := ih (by omega)
    have hstep := hb (h1 + (n + 1 : ℕ)) (by omega) hle
    have hsub : h1 + ((n + 1 : ℕ) : ℤ) - 1 = h1 + (n : ℤ) := by omega
    rw [hsub] at hstep
    split_ifs at hstep <;> omega

/-- Constant stretch where `e` holds throughout `(h1, h2]`. -/
theorem seq_const {H1 H2 : ℤ} {b : ℤ → ℤ} {e : ℤ → Prop}
    (hb : ∀ h, H1 < h → h ≤ H2 → b h = b (h - 1) + if e h then 0 else 1)
    {h1 h2 : ℤ} (h1lo : H1 ≤ h1) (h12 : h1 ≤ h2) (h2hi : h2 ≤ H2)
    (he : ∀ h, h1 < h → h ≤ h2 → e h) : b h2 = b h1 := by
  suffices ∀ n : ℕ, h1 + n ≤ h2 → b (h1 + n) = b h1 by
    have h := this (h2 - h1).toNat (by omega)
    have heq : h1 + ((h2 - h1).toNat : ℤ) = h2 := by omega
    rwa [heq] at h
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hle
    have hprev := ih (by omega)
    have hstep := hb (h1 + (n + 1 : ℕ)) (by omega) (by omega)
    have hsub : h1 + ((n + 1 : ℕ) : ℤ) - 1 = h1 + (n : ℤ) := by omega
    rw [hsub, ite_eq_left (he _ (by omega) hle)] at hstep
    omega

/-- Linear stretch where `e` fails throughout `(h1, h2]`. -/
theorem seq_lin {H1 H2 : ℤ} {b : ℤ → ℤ} {e : ℤ → Prop}
    (hb : ∀ h, H1 < h → h ≤ H2 → b h = b (h - 1) + if e h then 0 else 1)
    {h1 h2 : ℤ} (h1lo : H1 ≤ h1) (h12 : h1 ≤ h2) (h2hi : h2 ≤ H2)
    (he : ∀ h, h1 < h → h ≤ h2 → ¬ e h) : b h2 - b h1 = h2 - h1 := by
  suffices ∀ n : ℕ, h1 + n ≤ h2 → b (h1 + n) - b h1 = n by
    have h := this (h2 - h1).toNat (by omega)
    have heq : h1 + ((h2 - h1).toNat : ℤ) = h2 := by omega
    rw [heq] at h
    omega
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hle
    have hprev := ih (by omega)
    have hstep := hb (h1 + (n + 1 : ℕ)) (by omega) (by omega)
    have hsub : h1 + ((n + 1 : ℕ) : ℤ) - 1 = h1 + (n : ℤ) := by omega
    rw [hsub, ite_eq_right (he _ (by omega) hle)] at hstep
    omega

/-- If `(1, 0)` never occurs on `(H1, H2]`, then for every `h0`,
either `e` holds on all of `(h0, H2]` or `e` fails on all of `(H1, h0]`. -/
theorem seq_two {H1 H2 : ℤ} {e : ℤ → Prop}
    (h10 : ∀ h, H1 < h → h < H2 → ¬ (e h ∧ ¬ e (h + 1))) (h0 : ℤ) :
    (∀ h, h0 < h → h ≤ H2 → e h) ∨ (∀ h, H1 < h → h ≤ h0 → ¬ e h) := by
  by_contra hboth
  rw [not_or] at hboth
  obtain ⟨h1, h2⟩ := hboth
  rw [Classical.not_forall] at h1 h2
  obtain ⟨q, hq⟩ := h1
  rw [Classical.not_forall] at hq
  obtain ⟨hq1, hq⟩ := hq
  rw [Classical.not_forall] at hq
  obtain ⟨hq2, hqe⟩ := hq
  obtain ⟨p, hp⟩ := h2
  rw [Classical.not_forall] at hp
  obtain ⟨hp1, hp⟩ := hp
  rw [Classical.not_forall] at hp
  obtain ⟨hp2, hpe⟩ := hp
  rw [Classical.not_not] at hpe
  have hprop : ∀ n : ℕ, p + n ≤ q → e (p + n) := by
    intro n
    induction n with
    | zero => intro _; simpa using hpe
    | succ n ih =>
      intro hle
      have hp' := ih (by omega)
      by_contra hneg
      have hbad := h10 (p + n) (by omega) (by omega)
      have heq : p + (n : ℤ) + 1 = p + ((n + 1 : ℕ) : ℤ) := by omega
      rw [heq] at hbad
      exact hbad ⟨hp', hneg⟩
  have h := hprop (q - p).toNat (by omega)
  have heq : p + ((q - p).toNat : ℤ) = q := by omega
  rw [heq] at h
  exact hqe h

/-- Helper: existence of the smallest index in `(a, b]` where `e` holds. -/
private lemma exists_min_in {a b : ℤ} {e : ℤ → Prop} (hex : ∃ p, a < p ∧ p ≤ b ∧ e p) :
    ∃ P, a < P ∧ P ≤ b ∧ e P ∧ ∀ h, a < h → h < P → ¬ e h := by
  obtain ⟨p0, hp01, hp02, hp0e⟩ := hex
  have hexN : ∃ n : ℕ, a + 1 + n ≤ b ∧ e (a + 1 + n) := by
    refine ⟨(p0 - (a + 1)).toNat, by omega, ?_⟩
    have heq : a + 1 + ((p0 - (a + 1)).toNat : ℤ) = p0 := by omega
    rwa [heq]
  let m := Nat.find hexN
  have hm := Nat.find_spec hexN
  refine ⟨a + 1 + m, by omega, hm.1, hm.2, fun h ha hlt heh => ?_⟩
  have hltm : (h - (a + 1)).toNat < m := by omega
  refine Nat.find_min hexN hltm ⟨by omega, ?_⟩
  have heq : a + 1 + ((h - (a + 1)).toNat : ℤ) = h := by omega
  rwa [heq]

/-- Helper: existence of the largest index in `(a, b]` where `¬ e` holds. -/
private lemma exists_max_not_in {a b : ℤ} {e : ℤ → Prop} (hex : ∃ q, a < q ∧ q ≤ b ∧ ¬ e q) :
    ∃ Q, a < Q ∧ Q ≤ b ∧ ¬ e Q ∧ ∀ h, Q < h → h ≤ b → e h := by
  obtain ⟨q0, hq01, hq02, hq0e⟩ := hex
  have hexN : ∃ n : ℕ, a < b - n ∧ ¬ e (b - n) := by
    refine ⟨(b - q0).toNat, by omega, ?_⟩
    have heq : b - ((b - q0).toNat : ℤ) = q0 := by omega
    rwa [heq]
  let m := Nat.find hexN
  have hm := Nat.find_spec hexN
  refine ⟨b - m, hm.1, by omega, hm.2, fun h hgt hle => ?_⟩
  by_contra hneg
  have hltm : (b - h).toNat < m := by omega
  refine Nat.find_min hexN hltm ⟨by omega, ?_⟩
  have heq : b - ((b - h).toNat : ℤ) = h := by omega
  rwa [heq]

/-- **Three-alternative walk lemma.** If `b h = b (h - 1) + [¬ e h]` on `(H1, H2]` and the
consecutive `e`-patterns `(1, 1, 0)` and `(1, 0, 0)` never occur inside `(H1, H2]`, then for
every `h0 ∈ [H1, H2]`:
1. `e` holds on all of `(h0, H2]`, or
2. `e` fails on all of `(H1, h0]`, or
3. `2 * b h - h ≤ 2 * b h0 - h0 + 1` for every `h ∈ [H1, H2]`. -/
theorem seq_tri {H1 H2 : ℤ} {b : ℤ → ℤ} {e : ℤ → Prop}
    (hb : ∀ h, H1 < h → h ≤ H2 → b h = b (h - 1) + if e h then 0 else 1)
    (h110 : ∀ h, H1 + 1 < h → h < H2 → ¬ (e (h - 1) ∧ e h ∧ ¬ e (h + 1)))
    (h100 : ∀ h, H1 + 1 < h → h < H2 → ¬ (e (h - 1) ∧ ¬ e h ∧ ¬ e (h + 1)))
    {h0 : ℤ} (_h0lo : H1 ≤ h0) (_h0hi : h0 ≤ H2) :
    (∀ h, h0 < h → h ≤ H2 → e h) ∨
    (∀ h, H1 < h → h ≤ h0 → ¬ e h) ∨
    (∀ h, H1 ≤ h → h ≤ H2 → 2 * b h - h ≤ 2 * b h0 - h0 + 1) := by
  by_cases h1 : ∀ h, h0 < h → h ≤ H2 → e h
  · exact Or.inl h1
  by_cases h2 : ∀ h, H1 < h → h ≤ h0 → ¬ e h
  · exact Or.inr (Or.inl h2)
  right; right
  have hex2 : ∃ p, H1 < p ∧ p ≤ h0 ∧ e p := by
    rw [Classical.not_forall] at h2
    obtain ⟨p, hp⟩ := h2
    rw [Classical.not_forall] at hp
    obtain ⟨hp1, hp⟩ := hp
    rw [Classical.not_forall] at hp
    obtain ⟨hp2, hpe⟩ := hp
    exact ⟨p, hp1, hp2, Classical.not_not.mp hpe⟩
  have hex1 : ∃ q, h0 < q ∧ q ≤ H2 ∧ ¬ e q := by
    rw [Classical.not_forall] at h1
    obtain ⟨q, hq⟩ := h1
    rw [Classical.not_forall] at hq
    obtain ⟨hq1, hq⟩ := hq
    rw [Classical.not_forall] at hq
    obtain ⟨hq2, hqe⟩ := hq
    exact ⟨q, hq1, hq2, hqe⟩
  obtain ⟨P, hP1, hP2, hPe, hPmin⟩ := exists_min_in hex2
  obtain ⟨Q, hQ1, hQ2, hQe, hQmax⟩ := exists_max_not_in hex1
  -- No two consecutive `e = true` inside `[P, Q]`, else `h110` propagates `true` to `Q`.
  have hno11 : ∀ t, P ≤ t → t < Q → e t → ¬ e (t + 1) := by
    intro t ht1 ht2 het het1
    have hprop : ∀ n : ℕ, t + 1 + n ≤ Q → e (t + n) ∧ e (t + 1 + n) := by
      intro n
      induction n with
      | zero => intro _; exact ⟨by simpa using het, by simpa using het1⟩
      | succ n ih =>
        intro hle
        obtain ⟨hprev1, hprev2⟩ := ih (by omega)
        have h1eq : t + ((n + 1 : ℕ) : ℤ) = t + 1 + (n : ℤ) := by omega
        have h2eq : t + 1 + (n : ℤ) - 1 = t + (n : ℤ) := by omega
        have h3eq : t + 1 + (n : ℤ) + 1 = t + 1 + ((n + 1 : ℕ) : ℤ) := by omega
        refine ⟨by rwa [h1eq], ?_⟩
        by_contra hneg
        have hbad := h110 (t + 1 + n) (by omega) (by omega)
        rw [h2eq, h3eq] at hbad
        exact hbad ⟨hprev1, hprev2, hneg⟩
    have h := (hprop (Q - (t + 1)).toNat (by omega)).2
    have heq : t + 1 + ((Q - (t + 1)).toNat : ℤ) = Q := by omega
    rw [heq] at h
    exact hQe h
  let f : ℤ → ℤ := fun h => 2 * b h - h
  have hf_step : ∀ h, H1 < h → h ≤ H2 → f h = f (h - 1) + if e h then -1 else 1 := by
    intro h ha hle
    have := hb h ha hle
    simp only [f]
    split_ifs at this ⊢ <;> omega
  let M : ℤ := f (P - 1)
  -- On `[P - 1, Q]`, `f` alternates between `M` (even offset) and `M - 1` (odd offset).
  have halt : ∀ n : ℕ, P - 1 + n ≤ Q →
      (n % 2 = 0 → f (P - 1 + n) = M ∧ (P - 1 + n < Q → e (P + n))) ∧
      (n % 2 = 1 → f (P - 1 + n) = M - 1 ∧ e (P - 1 + n) ∧ (P - 1 + n < Q → ¬ e (P + n))) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨fun _ => ⟨by simp [M], fun _ => by simpa using hPe⟩, fun h => by omega⟩
    | succ n ih =>
      intro hle
      obtain ⟨ihe, iho⟩ := ih (by omega)
      have heq1 : P - 1 + ((n + 1 : ℕ) : ℤ) = P + (n : ℤ) := by omega
      have heq2 : P + ((n + 1 : ℕ) : ℤ) = P + (n : ℤ) + 1 := by omega
      have hsub : P + (n : ℤ) - 1 = P - 1 + (n : ℤ) := by omega
      rcases Nat.mod_two_eq_zero_or_one n with hn | hn
      · obtain ⟨hfprev, henext⟩ := ihe hn
        have hecur : e (P + n) := henext (by omega)
        have hst := hf_step (P + n) (by omega) (by omega)
        rw [hsub, ite_eq_left hecur] at hst
        refine ⟨fun h => by omega, fun _ => ?_⟩
        rw [heq1, heq2]
        refine ⟨by omega, hecur, fun hlt => hno11 (P + n) (by omega) (by omega) hecur⟩
      · obtain ⟨hfprev, heprev, hecur⟩ := iho hn
        have hncur : ¬ e (P + n) := hecur (by omega)
        have hst := hf_step (P + n) (by omega) (by omega)
        rw [hsub, ite_eq_right hncur] at hst
        refine ⟨fun _ => ?_, fun h => by omega⟩
        rw [heq1, heq2]
        refine ⟨by omega, fun hlt => ?_⟩
        by_contra hneg
        have hbad := h100 (P + n) (by omega) (by omega)
        rw [hsub] at hbad
        exact hbad ⟨heprev, hncur, hneg⟩
  -- Deduce `f Q = M`.
  have hfQ : f Q = M := by
    let nQ := (Q - (P - 1)).toNat
    have heqQ : P - 1 + (nQ : ℤ) = Q := by omega
    obtain ⟨he, ho⟩ := halt nQ (by omega)
    rcases Nat.mod_two_eq_zero_or_one nQ with hmod | hmod
    · have h := (he hmod).1
      rwa [heqQ] at h
    · have h := (ho hmod).2.1
      rw [heqQ] at h
      exact absurd h hQe
  -- Deduce `M ≤ f h0 + 1` (since `P ≤ h0 < Q`).
  have hfh0 : M ≤ f h0 + 1 := by
    let n0 := (h0 - (P - 1)).toNat
    have heq0 : P - 1 + (n0 : ℤ) = h0 := by omega
    obtain ⟨he, ho⟩ := halt n0 (by omega)
    rcases Nat.mod_two_eq_zero_or_one n0 with hmod | hmod
    · have h := (he hmod).1
      rw [heq0] at h
      omega
    · have h := (ho hmod).1
      rw [heq0] at h
      omega
  -- Show `f h ≤ M` for all `h ∈ [H1, H2]`.
  intro h hlo hhi
  change f h ≤ f h0 + 1
  suffices f h ≤ M by omega
  by_cases hltP : h ≤ P - 1
  · have hlin := seq_lin hb hlo hltP (by omega) (fun t ht1 ht2 => hPmin t (by omega) (by omega))
    simp only [M, f] at *
    omega
  · by_cases hleQ : h ≤ Q
    · let nh := (h - (P - 1)).toNat
      have heqh : P - 1 + (nh : ℤ) = h := by omega
      obtain ⟨he, ho⟩ := halt nh (by omega)
      rcases Nat.mod_two_eq_zero_or_one nh with hmod | hmod
      · have h' := (he hmod).1
        rw [heqh] at h'
        omega
      · have h' := (ho hmod).1
        rw [heqh] at h'
        omega
    · have hcon := seq_const hb (by omega) (by omega) hhi (fun t ht1 ht2 => hQmax t ht1 (by omega))
      simp only [f] at hfQ ⊢
      omega

end HomometricPlanarLatticeConvexSets
