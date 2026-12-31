/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Discrimination.FidelityDamping
import FTQCLean.FT.Reliability.Discrimination.FidelityMeasure
import FTQCLean.FT.Reliability.Discrimination.Regenerate
import FTQCLean.FT.Reliability.Discrimination.BathScale
import FTQCLean.Quantum.Channel.ErrorModels

/-!
# Lifetime of a bit under independent amplitude damping

For decay probability p in the open unit interval and target average
error ε between zero and one half, the maximum time in n qubits has
order p⁻ⁿ. Every control is an unrestricted channel on the entire
register. The upper bound also holds when storing a qubit by the Bell
criterion. The construction below stores a classical bit.
-/

open Matrix
open scoped MatrixOrder ComplexOrder

namespace Reliability.Bath

noncomputable section

variable {A : Type} [Fintype A] [DecidableEq A]

/-- A uniform bit with average error at most ε after T rounds. At each
round a control channel precedes the noise. Only the register A passes
between rounds. -/
def Stores (K : KrausFamily A A) (T : ℕ) (ε : ℝ) : Prop :=
  ∃ (C : ℕ → KrausFamily A A) (P R M : Matrix A A ℂ), (∀ t, (C t).IsTP) ∧
    P.PosSemidef ∧ R.PosSemidef ∧ P.trace = 1 ∧ R.trace = 1 ∧ 0 ≤ M ∧ M ≤ 1 ∧
    bitError M (run C (fun _ ↦ K) P T) (run C (fun _ ↦ K) R T) ≤ ε

/-- The factor pⁿ in the converse applies to any test and all choices of
the two initial states and all intervening channels. -/
theorem damping_bit {n T : ℕ} {p ε : ℝ} (hp : 0 ≤ p) (hp' : p < 1)
    (h : Stores (noise (damping p) n) T ε) :
    1 - 2 * ε ≤ √(1 - p ^ n) ^ T := by
  obtain ⟨C, P, R, M, hc, h₁, h₂, h₃, h₄, h₅, h₆, he⟩ := h
  have hn := noise_tp (damping_tp hp hp'.le) n
  have hb := bit_test hc (fun _ ↦ hn)
    (fun _ ↦ (damping_power hp hp' n).contracts hn) h₁ h₂ h₃ h₄ h₅ h₆ T
  rw [Finset.prod_const, Finset.card_range] at hb
  linarith

/-- The same converse with a qubit encoder and decoder. -/
theorem damping_qubit {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1)
    {C : ℕ → KrausFamily (Wires n) (Wires n)} (hc : ∀ t, (C t).IsTP)
    {E : KrausFamily Q (Wires n)} {D : KrausFamily (Wires n) Q} (he : E.IsTP) (hd : D.IsTP)
    (T : ℕ) {ε : ℝ} (hf : 1 - ε ≤ fidelity
      (D.map.comp ((runMap C (fun _ ↦ noise (damping p) n) T).comp E.map))) :
    1 - 2 * ε ≤ √(1 - p ^ n) ^ T := by
  have hn := noise_tp (damping_tp hp hp'.le) n
  simpa only [Finset.prod_const, Finset.card_range] using
    qubit_test hc (fun _ ↦ hn)
      (fun _ ↦ (damping_power hp hp' n).contracts hn) he hd T hf

private theorem damping_ground {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (X : Matrix Q Q ℂ) : (damping p).map X 0 0 = X 0 0 + (p : ℂ) * X 1 1 :=
  (map_amplitudeDampingChannel_apply hp hp' X).1

/-- Test the all-zero word. On a negative outcome prepare all ones.
The error formula is exact at every finite width and time. -/
theorem damping_regeneration {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (T : ℕ) :
    let x := repeated 0 n
    let y := repeated 1 n
    let N := fun _ : ℕ ↦ noise (damping p) n
    let C := fun _ : ℕ ↦ regenerate x y
    1 - 2 * bitError (letter x) (run C N (letter x) T) (run C N (letter y) T) =
      (1 - p ^ n) ^ T := by
  intro x y N C
  have h₀ : (damping p).map (letter 0) 0 0 = 1 := by
    rw [damping_ground hp hp']
    simp [letter]
  have h₁ : (damping p).map (letter 1) 0 0 = p := by
    rw [damping_ground hp hp']
    simp [letter]
  rw [regeneration (repeated_ne hn) (fun _ ↦ noise_tp (damping_tp hp hp') n) T,
    Finset.prod_const, Finset.card_range, map_sub, Matrix.sub_apply,
    repeated_test, repeated_test, h₀, h₁, one_pow, ← Complex.ofReal_pow,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_pow, Complex.ofReal_re]


/-- At fixed error between zero and one half, the largest feasible
number of rounds has order p⁻ⁿ. Both implications hold at finite width. -/
theorem damping_lifetime {n : ℕ} (hn : 0 < n) {p ε : ℝ} (hp : 0 < p) (hp' : p < 1)
    (he : ε < 1 / 2) (T : ℕ) :
    (T ≤ 2 * ε / p ^ n → Stores (noise (damping p) n) T ε) ∧
    (Stores (noise (damping p) n) T ε → T ≤ -2 * Real.log (1 - 2 * ε) / p ^ n) := by
  have h₀ := pow_pos hp n
  have h₁ := pow_le_one₀ hp.le hp'.le (n := n)
  refine ⟨?_, fun hs ↦ time_from_contraction h₀ h₁ he (damping_bit hp.le hp' hs)⟩
  intro ht
  let x := repeated 0 n
  let y := repeated 1 n
  refine ⟨fun _ ↦ regenerate x y, letter x, letter y, letter x,
    fun _ ↦ regenerate_tp _ _, letter_pos _, letter_pos _, letter_trace _, letter_trace _,
    nonneg_iff_posSemidef.mpr (letter_pos _), letter_le _, ?_⟩
  have hg := damping_regeneration hn hp.le hp'.le T
  have ha := one_add_mul_le_pow (show -2 ≤ -(p ^ n) by linarith) T
  rw [mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at ha
  unfold x y
  linarith only [hg, ha, (le_div_iff₀ h₀).mp ht]

end

end Reliability.Bath
