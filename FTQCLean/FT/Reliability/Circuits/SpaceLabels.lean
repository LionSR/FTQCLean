/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.ForMathlib.Coding.Hamming
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reading logical values on a linear space of errors

A word of a code has a label, and words of distinct labels have large
distance. Consider a linear family of observations. If every observation
is close to the code, the labels of its nearest words form a linear map.
We also treat the other case, charging the cost of the zero map to an
estimate on the whole space. The latter form is useful in an induction
over concatenations.

We use integer weights. The nearest physical representative need not be unique.
-/

open Finset

namespace Reliability.SpaceLabels

noncomputable section

/-- An upper bound on the diameter together with an invariant weight.
The examples below count symbols and sums of symbol weights across blocks. -/
structure Weight (F V : Type) [Field F] [AddCommGroup V] [Module F V] where
  size : ℕ
  mass : V → ℕ
  bound : ∀ v, mass v ≤ size
  zero : mass 0 = 0
  add : ∀ v w, mass (v + w) ≤ mass v + mass w
  neg : ∀ v, mass (-v) = mass v
  smul : ∀ (a : F) (v : V), mass (a • v) ≤ mass v

variable {F V X L : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup X] [Module F X] [AddCommGroup L] [Module F L]
  {I J : Type} [Fintype I] [Fintype J]

/-- Symbol count for a vector alphabet. -/
def symbols (F V J : Type) [Field F] [DecidableEq V] [AddCommGroup V] [Module F V] [Fintype J] :
    Weight F (J → V) where
  size := Fintype.card J
  mass := hammingNorm
  bound _ := hammingNorm_le_card_fintype
  zero := hammingNorm_zero
  add := hammingNorm_add_le
  neg := hammingNorm_neg
  smul _ _ := hammingNorm_smul_le_hammingNorm

/-- Count all individual symbols of an array. -/
def Weight.blocks (w : Weight F V) (J : Type) [Fintype J] : Weight F (J → V) where
  size := Fintype.card J * w.size
  mass v := ∑ j, w.mass (v j)
  bound v := by
    simpa using sum_le_sum (s := univ) (fun j _ ↦ w.bound (v j))
  zero := by simp [w.zero]
  add v z := by
    simp only [Pi.add_apply, ← sum_add_distrib]
    exact sum_le_sum (fun j _ ↦ w.add _ _)
  neg _ := by simp [w.neg]
  smul a v := sum_le_sum (fun j _ ↦ w.smul a (v j))

theorem Weight.sub (w : Weight F V) (v z : V) :
    w.mass (v - z) ≤ w.mass v + w.mass z := by
  simpa only [sub_eq_add_neg, w.neg] using w.add v (-z)

/-- In every nonzero scalar projection at least a fraction 1/q of the
list is nonzero. We use a map out of the coefficient space X so that
projections and repetitions require no change of the parameter. -/
def Spread (F : Type) [Field F] [DecidableEq F] [Module F X] (q : ℕ) (u : I → X) : Prop :=
  ∀ (f : X →ₗ[F] F) (x : X), f x ≠ 0 →
    Fintype.card I ≤ q * hammingNorm (fun i ↦ f (u i))

variable [DecidableEq F]

/-- The subspace estimate, with an arbitrary choice of approximating
word at each sampled point. The target x need not occur in the sample. -/
def Controls (X I : Type) [AddCommGroup X] [Module F X] [Fintype I]
    (w : Weight F V) (C : Submodule F V) (q B : ℕ) : Prop :=
  ∀ (u : I → X), Spread F q u → ∀ (g : X →ₗ[F] V) (c : I → V), (∀ i, c i ∈ C) →
    ∀ x, ∃ z ∈ C, Fintype.card I * w.mass (g x - z) ≤
      B * ∑ i, w.mass (g (u i) - c i)

/-- The relative distance bound concerns distinct labels only. -/
def Separated (w : Weight F V) (C : Submodule F V) (p : V →ₗ[F] L) (R : ℕ) : Prop :=
  ∀ v ∈ C, p v ≠ 0 → w.size ≤ R * w.mass v

variable {w : Weight F V} {C : Submodule F V} {p : V →ₗ[F] L} {q B R : ℕ}

theorem controls_top (X I : Type) [AddCommGroup X] [Module F X] [Fintype I]
    (w : Weight F V) (q B : ℕ) : Controls X I w ⊤ q B := by
  intro u _ g c _ x
  exact ⟨g x, Submodule.mem_top, by simp [w.zero]⟩

omit [DecidableEq F] in
/-- Distinct labels cost distance even in the presence of stabilizers. -/
theorem Separated.cost (hd : Separated w C p R) {v z t : V} (hv : v ∈ C) (hz : z ∈ C)
    (hne : p v ≠ p z) :
    w.size ≤ R * (w.mass (t - v) + w.mass (t - z)) := by
  apply le_trans (hd (v - z) (C.sub_mem hv hz) (by rwa [map_sub, sub_ne_zero]))
  have h := w.sub (t - z) (t - v)
  rw [show t - z - (t - v) = v - z by abel, add_comm] at h
  exact Nat.mul_le_mul_left _ h

omit [DecidableEq F] in
/-- Within less than one third of the relative label distance,
any representatives give a linear label map. -/
theorem Separated.linear (hd : Separated w C p R) (g : X →ₗ[F] V) (z : X → V)
    (hz : ∀ x, z x ∈ C) (h : ∀ x, 3 * (R * w.mass (g x - z x)) < w.size) :
    ∃ P : X →ₗ[F] L, ∀ x, P x = p (z x) := by
  have ha (x y : X) : p (z (x + y)) = p (z x) + p (z y) := by
    rw [← map_add]
    by_contra hn
    have hc := hd.cost (t := g (x + y)) (hz (x + y)) (C.add_mem (hz x) (hz y)) hn
    have he : w.mass (g (x + y) - (z x + z y)) ≤
        w.mass (g x - z x) + w.mass (g y - z y) := by
      rw [map_add, show g x + g y - (z x + z y) = (g x - z x) + (g y - z y) by abel]
      exact w.add _ _
    have ht := Nat.mul_le_mul_left R he
    rw [Nat.mul_add] at hc ht
    have := h x
    have := h y
    have := h (x + y)
    omega
  have hs (a : F) (x : X) : p (z (a • x)) = a • p (z x) := by
    rw [← map_smul]
    by_contra hn
    have hc := hd.cost (t := g (a • x)) (hz (a • x)) (C.smul_mem a (hz x)) hn
    have he : w.mass (g (a • x) - a • z x) ≤ w.mass (g x - z x) := by
      rw [map_smul, ← smul_sub]
      exact w.smul _ _
    have ht := Nat.mul_le_mul_left R he
    rw [Nat.mul_add] at hc
    have := h x
    have := h (a • x)
    omega
  exact ⟨{ toFun := fun x ↦ p (z x), map_add' := ha, map_smul' := hs }, fun _ ↦ rfl⟩

/-- A linear family of labels with a uniform cost, including the case
where the code is too far for the small distance argument. -/
theorem Controls.labels (hc : Controls X I w C q B) (hd : Separated w C p R)
    (u : I → X) (hu : Spread F q u) (g : X →ₗ[F] V) (c : I → V) (h : ∀ i, c i ∈ C) :
    ∃ (P : X →ₗ[F] L) (z : X → V), ∀ x, z x ∈ C ∧ P x = p (z x) ∧
      Fintype.card I * w.mass (g x - z x) ≤
        (1 + 3 * R) * B * ∑ i, w.mass (g (u i) - c i) := by
  choose z hz hb using hc u hu g c h
  by_cases hsmall : ∀ x, 3 * (R * w.mass (g x - z x)) < w.size
  · obtain ⟨P, hp⟩ := hd.linear g z hz hsmall
    refine ⟨P, z, fun x ↦ ⟨hz x, hp x, (hb x).trans ?_⟩⟩
    exact Nat.mul_le_mul_right _ (by rw [add_mul, one_mul]; omega)
  push Not at hsmall
  obtain ⟨x, hx⟩ := hsmall
  refine ⟨0, 0, fun y ↦ ⟨C.zero_mem, (map_zero p).symm, ?_⟩⟩
  let m := ∑ i, w.mass (g (u i) - c i)
  calc
    _ ≤ Fintype.card I * w.size := Nat.mul_le_mul_left _ (w.bound _)
    _ ≤ Fintype.card I * (3 * (R * w.mass (g x - z x))) := Nat.mul_le_mul_left _ hx
    _ = 3 * R * (Fintype.card I * w.mass (g x - z x)) := by ring
    _ ≤ 3 * R * (B * m) := Nat.mul_le_mul_left _ (hb x)
    _ ≤ (1 + 3 * R) * B * m := by rw [add_mul, add_mul, mul_assoc (3 * R)]; omega

/-- Count a support by evaluating at the sample. This version allows
the individual test values to be vectors. -/
theorem Spread.count {W : Type} [AddCommGroup W] [Module F W] [DecidableEq W]
    {u : I → X} (hu : Spread F q u) (H : X →ₗ[F] (J → W)) (x : X) :
    Fintype.card I * hammingNorm (H x) ≤ q * ∑ i, hammingNorm (H (u i)) := by
  simp only [hammingNorm, card_filter, Finset.mul_sum]
  rw [sum_comm (s := (univ : Finset I))]
  apply sum_le_sum
  intro j _
  by_cases h : H x j = 0
  · simp [h]
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero F h
  let f' := f.comp ((LinearMap.proj j).comp H)
  have he : f' x ≠ 0 := hf
  rw [ite_eq_left h, mul_one]
  apply (hu f' x he).trans
  rw [hammingNorm, card_filter, Finset.mul_sum]
  apply sum_le_sum
  intro i _
  by_cases hc : H (u i) j = 0
  · have hn : f' (u i) = 0 := by
      change f (H (u i) j) = 0
      rw [hc, map_zero]
    simp [hn]
  simp [hc]
  split <;> simp

omit [DecidableEq F] in
/-- Each discrepancy of labels can be charged to the distances from
one common observation, counting the two costs only once. -/
theorem Separated.compare [DecidableEq L] (hd : Separated w C p R)
    (v z t : J → V) (hv : ∀ j, v j ∈ C) (hz : ∀ j, z j ∈ C) :
    w.size * hammingNorm (fun j ↦ p (v j) - p (z j)) ≤
      R * ((∑ j, w.mass (t j - v j)) + ∑ j, w.mass (t j - z j)) := by
  simp only [hammingNorm, card_filter, ← sum_add_distrib, Finset.mul_sum]
  apply sum_le_sum
  intro j _
  by_cases hn : p (v j) = p (z j)
  · simp [hn]
  rw [ite_eq_left (sub_ne_zero.mpr hn), mul_one]
  exact hd.cost (t := t j) (hv j) (hz j) hn

/-- A linear predictor for an arbitrary set of proposed representatives
at the sample points. Its disagreements are charged to the total cost
of those representatives. No restriction on this total is needed. -/
theorem Controls.predict [DecidableEq L] [Nonempty I]
    (hc : Controls X I w C q B) (hd : Separated w C p R)
    (u : I → X) (hu : Spread F q u) (g : X →ₗ[F] V) (c : I → V) (h : ∀ i, c i ∈ C) :
    ∃ (P : X →ₗ[F] L), w.size * hammingNorm (fun i ↦ P (u i) - p (c i)) ≤
      R * ((1 + 3 * R) * B + 1) * ∑ i, w.mass (g (u i) - c i) := by
  obtain ⟨P, z, hz⟩ := hc.labels hd u hu g c h
  refine ⟨P, ?_⟩
  let m := ∑ i, w.mass (g (u i) - c i)
  have he : ∑ i, w.mass (g (u i) - z (u i)) ≤ (1 + 3 * R) * B * m := by
    apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := I))
    rw [Finset.mul_sum]
    simpa [m] using sum_le_sum (s := univ) (fun i _ ↦ (hz (u i)).2.2)
  simp_rw [fun x ↦ (hz x).2.1]
  apply (hd.compare (fun i ↦ z (u i)) c (fun i ↦ g (u i))
    (fun i ↦ (hz (u i)).1) h).trans
  rw [mul_assoc R _ _, add_mul, one_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right he _)

end

end Reliability.SpaceLabels
