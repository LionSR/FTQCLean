/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Entropy.BinaryPinch
import FTQCLean.FT.Reliability.Entropy.Gain

/-!
# Entropy contraction by commuting conjugations

Commuting conjugations need not have commuting representatives. This
distinction is useful for independent Pauli generators. If each partial
average has bias at most v, the entropy deficit from the full average
contracts by v², regardless of how many conjugations are applied.
-/

open Matrix EntropyFresh DephasingStorage
open scoped ComplexOrder

namespace Reliability.Entropy

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Average with the conjugate, with bias c in favor of retaining the input. -/
def pulse (U : Matrix ι ι ℂ) (c : ℝ) : Module.End ℂ (Matrix ι ι ℂ) :=
  (((1 + c) / 2 : ℝ) : ℂ) • LinearMap.id + (((1 - c) / 2 : ℝ) : ℂ) • singleKrausMap U

omit [DecidableEq ι] in
theorem pulse_apply (U : Matrix ι ι ℂ) (c : ℝ) (X : Matrix ι ι ℂ) :
    pulse U c X = mix c X (U * X * Uᴴ) := by
  simp only [pulse, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    ← Complex.coe_smul, mix]
  rfl

theorem pulse_channel {U : Matrix ι ι ℂ} (hu : Uᴴ * U = 1) {c : ℝ}
    (hc : 0 ≤ c) (hd : c ≤ 1) : IsKrausCPTP (pulse U c) := by
  apply isKrausCPTP_of_isKrausCP_trace_preserving
  · exact (isKrausCPTP_id.isKrausCP.nonneg_smul (by linarith)).add
      ((singleKrausMap_isKrausCPTP U hu).isKrausCP.nonneg_smul (by linarith))
  · intro X
    rw [pulse_apply, mix, trace_add, trace_smul, trace_smul, trace_mul_comm (U * X),
      ← Matrix.mul_assoc, hu, one_mul, ← add_smul]
    rw [show (1 + c) / 2 + (1 - c) / 2 = 1 by ring, one_smul]

theorem pulse_erase {U : Matrix ι ι ℂ} (hu : Uᴴ * U = 1) (hh : U.IsHermitian)
    (c : ℝ) (X : Matrix ι ι ℂ) : pulse U 0 (pulse U c X) = pulse U 0 X := by
  have he : U * U = 1 := by rwa [hh.eq] at hu
  have hx : U * (U * X * U) * U = X := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, he, one_mul,
      Matrix.mul_assoc, he, mul_one]
  simp only [pulse_apply, mix, hh.eq, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, hx]
  module

private theorem pulse_ge {U A : Matrix ι ι ℂ} (hu : Uᴴ * U = 1)
    (hh : U.IsHermitian) (ha : A.PosSemidef) (ta : A.trace = 1)
    {c v : ℝ} (hc : 0 ≤ c) (hv : c ≤ v) (hw : v ≤ 1) :
    v ^ 2 * stateEntropy A + (1 - v ^ 2) * stateEntropy (pulse U 0 A) ≤
      stateEntropy (pulse U c A) := by
  have h := stateEntropy_mixture_ge (q := 1 / 2) (by norm_num) (by norm_num)
    ha (ha.mul_mul_conjTranspose_same U) ta
    (by rw [trace_mul_comm, ← Matrix.mul_assoc, hu, one_mul, ta])
  rw [stateEntropy_unitary_conj hu ha.isHermitian, show 1 - 1 / 2 = (1 / 2 : ℝ) by norm_num] at h
  have he : stateEntropy A ≤ stateEntropy (mix 0 A (U * A * Uᴴ)) := by
    simp only [mix, add_zero, sub_zero]
    linarith
  rw [pulse_apply, pulse_apply]
  linarith only [involution ha hu hh hc (hv.trans hw),
    mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hc hv 2)) (sub_nonneg.mpr he)]

/-- A list of unitary matrices paired with biases. -/
abbrev Pulses (ι : Type) := List (Matrix ι ι ℂ × ℝ)

/-- The first operator in the list acts first. The Boolean flag chooses
between the given biases and complete pinching. -/
def train (full : Bool) : Pulses ι → Module.End ℂ (Matrix ι ι ℂ)
  | [] => LinearMap.id
  | (U, c) :: L => train full L ∘ₗ pulse U (if full then 0 else c)

/-- Pairwise commutation is imposed on the conjugations. -/
def Compatible (U V : Matrix ι ι ℂ) : Prop :=
  ∀ X, V * (U * X * Uᴴ) * Vᴴ = U * (V * X * Vᴴ) * Uᴴ

omit [DecidableEq ι] in
theorem compatible_of_sign {U V : Matrix ι ι ℂ}
    (h : V * U = U * V ∨ V * U = -(U * V)) : Compatible U V := by
  intro X
  have he (A B : Matrix ι ι ℂ) : A * (B * X * Bᴴ) * Aᴴ = (A * B) * X * (A * B)ᴴ := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [he, he]
  rcases h with h | h
  · rw [h]
  · rw [h, conjTranspose_neg, neg_mul, neg_mul_neg]

omit [DecidableEq ι] in
private theorem covariance {L : Pulses ι} {U : Matrix ι ι ℂ}
    (hc : ∀ p ∈ L, Compatible U p.1) (X : Matrix ι ι ℂ) :
    train true L (U * X * Uᴴ) = U * train true L X * Uᴴ := by
  induction L generalizing X with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨V, c⟩ := p
    have hh : Compatible U V := hc (V, c) (by simp)
    have he : pulse V 0 (U * X * Uᴴ) = U * pulse V 0 X * Uᴴ := by
      simp only [pulse_apply, mix, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, hh X]
    simp only [train, ↓reduceIte, LinearMap.comp_apply, he]
    exact ih (fun p hp ↦ hc p (List.mem_cons_of_mem _ hp)) _

/-- Admissible biases and unitary, self-adjoint representatives. -/
def Bounded (v : ℝ) (L : Pulses ι) : Prop :=
  ∀ p ∈ L, p.1ᴴ * p.1 = 1 ∧ p.1.IsHermitian ∧ 0 ≤ p.2 ∧ p.2 ≤ v

theorem train_channel {L : Pulses ι} {v : ℝ} (hb : Bounded v L) (hw : v ≤ 1) (full : Bool) :
    IsKrausCPTP (train full L) := by
  induction L with
  | nil => exact isKrausCPTP_id
  | cons p L ih =>
    obtain ⟨U, c⟩ := p
    obtain ⟨hu, _, hc, hv⟩ := hb (U, c) (by simp)
    rw [train]
    refine isKrausCPTP_comp (pulse_channel hu ?_ ?_)
      (ih fun p hp ↦ hb p (List.mem_cons_of_mem _ hp))
    · split
      · exact le_rfl
      · exact hc
    · split
      · exact zero_le_one
      · exact hv.trans hw

/-- Product of partial averages, with an arbitrary untouched system allowed
in the underlying representation. The initial density matrix may be singular. -/
theorem train_contraction {L : Pulses ι} {v : ℝ} (hb : Bounded v L) (hw : v ≤ 1)
    (hp : L.Pairwise fun p q ↦ Compatible p.1 q.1)
    {A : Matrix ι ι ℂ} (ha : A.PosSemidef) (ta : A.trace = 1) :
    v ^ 2 * stateEntropy A + (1 - v ^ 2) * stateEntropy (train true L A) ≤
      stateEntropy (train false L A) := by
  induction L generalizing A with
  | nil =>
    simp only [train, LinearMap.id_apply]
    linarith
  | cons p L ih =>
    obtain ⟨U, c⟩ := p
    obtain ⟨hu, hh, hc, hv⟩ := hb (U, c) (by simp)
    have hb' : Bounded v L := fun p hp ↦ hb p (List.mem_cons_of_mem _ hp)
    obtain ⟨hcomm, hp'⟩ := List.pairwise_cons.mp hp
    have ht := train_channel hb' hw true
    have h := pulse_channel hu hc (hv.trans hw)
    have hd := h.map_posSemidef ha
    have he := (h.trace_map A).trans ta
    have hg := gain_average ht hu hu (covariance hcomm) hd he
      (q := 1 / 2) (by norm_num) (by norm_num)
    have eq : (1 - (1 / 2 : ℝ)) • pulse U c A + (1 / 2 : ℝ) • (U * pulse U c A * Uᴴ) =
        pulse U 0 (pulse U c A) := by
      rw [pulse_apply U 0, mix]
      norm_num
    dsimp only at hg
    rw [eq, pulse_erase hu hh] at hg
    have hq : 0 ≤ 1 - v ^ 2 := by nlinarith [hc.trans hv]
    simp only [train, LinearMap.comp_apply, ↓reduceIte, Bool.false_eq_true]
    linarith only [ih hb' hp' hd he, pulse_ge hu hh ha ta hc hv hw,
      mul_le_mul_of_nonneg_left hg hq]

end

end Reliability.Entropy
