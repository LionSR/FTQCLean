/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.TransversalInstances

/-!
# Distillation of `|0⟩ + i|1⟩` with the 7-qubit code

Gottesman, Section 15.7.2: the magic state `|0⟩ + i|1⟩` of the `R_{π/4}` gate is distilled with
the 7-qubit code, "very similar" to the 15-to-1 distillation of Section 13.5, using that the
transversal `R_{π/4}` is the logical `R_{-π/4}` (`Steane713.transversalS_logicalX`,
`Steane713.transversalS_logicalZ`). This file gives the error analysis, the analogue of the
`QRM15` analysis of `FTQCLean.Codes.Quantum.TransversalInstances`.

## The model

Seven noisy input states `|0⟩ + i|1⟩`, each twirled to carry a `Z` error independently with
probability `p`, are decoded with the 7-qubit code and its `X` syndrome is measured. The run is
accepted when the `Z`-error pattern has trivial `X` syndrome (a word of `C_X^⊥`, the `[7, 4, 3]`
Hamming code), and the output carries a logical error when the accepted pattern is not a `Z`
stabilizer (not in `C_Z`, the `[7, 3, 4]` simplex code). Fault paths are sets of qubits with the
independent weights `faultWeight`.

## Main statements

* `Steane713.image_card_yLogicalErr`, `Steane713.card_yLogicalErr_three`,
  `Steane713.card_yLogicalErr_seven`: the undetected logical errors are the `7` weight-`3` words
  and the all-ones word.
* `Steane713.yLogicalErrProb_eq`: output error `7 p³ (1 - p)⁴ + p⁷`.
* `Steane713.yAcceptProb_eq`: acceptance `(1 - p)⁷ + 7 p³ (1 - p)⁴ + 7 p⁴ (1 - p)³ + p⁷`.
* `Steane713.yLogicalErrProb_le` (`≤ 8 p³`, cubic suppression) and
  `Steane713.yDistillation_improves` (the accepted output error rate is below `p` for
  `0 < p ≤ 1/10`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.7.2 (and Section 13.5 for the 15-qubit analogue).
-/

open Finset Matrix

namespace Steane713

/-- The binary indicator vector of a set `Φ` of input states carrying a `Z` error. -/
def yFaultVec (Φ : Finset (Fin 7)) : Fin 7 → F2 := fun i => if i ∈ Φ then 1 else 0

/-- The `Z`-error pattern has trivial `X` syndrome exactly when it is a word of the `[7, 4, 3]`
Hamming code `C_X^⊥`. -/
theorem mem_dual_C_X_iff (x : Fin 7 → F2) :
    x ∈ css.C_X.dual ↔ Hamming743.checkMatrix *ᵥ x = 0 := by
  rw [css, CSSCode.ofWeaklySelfDual_C_X, LinearCode.dual_dual, Hamming743.code,
    LinearCode.mem_ofCheck]

/-- The `Z` stabilizers of the 7-qubit code are the words of the `[7, 3, 4]` simplex code spanned
by the rows of the Hamming check matrix. -/
theorem mem_C_Z_iff (x : Fin 7 → F2) :
    x ∈ css.C_Z ↔ ∃ c : Fin 3 → F2, c ᵥ* Hamming743.checkMatrix = x := by
  rw [css, CSSCode.ofWeaklySelfDual_C_Z, Hamming743.dual_code, LinearCode.mem_ofGenerator]

/-- The decidable form of "accepted": trivial `X` syndrome. -/
def YAccepted (Φ : Finset (Fin 7)) : Prop := Hamming743.checkMatrix *ᵥ yFaultVec Φ = 0

/-- The decidable form of "accepted with a logical error": trivial `X` syndrome and not a `Z`
stabilizer. -/
def YLogicalErr (Φ : Finset (Fin 7)) : Prop :=
  YAccepted Φ ∧ ¬ ∃ c : Fin 3 → F2, c ᵥ* Hamming743.checkMatrix = yFaultVec Φ

instance : DecidablePred YAccepted := fun Φ => by
  unfold YAccepted
  infer_instance

instance : DecidablePred YLogicalErr := fun Φ => by
  unfold YLogicalErr
  infer_instance

theorem yAccepted_iff (Φ : Finset (Fin 7)) : YAccepted Φ ↔ yFaultVec Φ ∈ css.C_X.dual :=
  (mem_dual_C_X_iff _).symm

theorem yLogicalErr_iff (Φ : Finset (Fin 7)) :
    YLogicalErr Φ ↔ yFaultVec Φ ∈ css.C_X.dual ∧ yFaultVec Φ ∉ css.C_Z := by
  rw [YLogicalErr, yAccepted_iff, mem_C_Z_iff]

/-! ### Counting the error patterns -/

/-- The accepted error patterns have weights `0`, `3`, `4` and `7`. -/
theorem image_card_yAccepted :
    (univ.filter YAccepted).image Finset.card = {0, 3, 4, 7} := by
  decide

/-- **The undetected logical errors of `|Y⟩` distillation have weight `3` or `7`.** -/
theorem image_card_yLogicalErr :
    (univ.filter YLogicalErr).image Finset.card = {3, 7} := by
  decide

/-- There are exactly `7` undetected logical errors of weight `3` (the weight-`3` words of the
Hamming code, the lines of the Fano plane). -/
theorem card_yLogicalErr_three :
    #((univ.filter YLogicalErr).filter fun Φ => #Φ = 3) = 7 := by
  decide

theorem card_yLogicalErr_seven :
    #((univ.filter YLogicalErr).filter fun Φ => #Φ = 7) = 1 := by
  decide

theorem card_yAccepted_zero : #((univ.filter YAccepted).filter fun Φ => #Φ = 0) = 1 := by
  decide

theorem card_yAccepted_three : #((univ.filter YAccepted).filter fun Φ => #Φ = 3) = 7 := by
  decide

theorem card_yAccepted_four : #((univ.filter YAccepted).filter fun Φ => #Φ = 4) = 7 := by
  decide

theorem card_yAccepted_seven : #((univ.filter YAccepted).filter fun Φ => #Φ = 7) = 1 := by
  decide

/-! ### Acceptance probability, output error and error suppression -/

open Classical in
/-- The acceptance probability of `|Y⟩` distillation with the 7-qubit code when each of the
`7` input states independently carries a `Z` error with probability `p`: the probability of an
error pattern with trivial `X` syndrome (a word of `C_X^⊥`). -/
noncomputable def yAcceptProb (p : ℝ) : ℝ :=
  ∑ Φ with yFaultVec Φ ∈ css.C_X.dual, faultWeight (fun _ => p) Φ

open Classical in
/-- The unnormalized probability that `|Y⟩` distillation accepts with a logical error on the
output: an error pattern in `C_X^⊥ \ C_Z` (an undetected logical `Z`, which turns the output
into the orthogonal state). -/
noncomputable def yLogicalErrProb (p : ℝ) : ℝ :=
  ∑ Φ with yFaultVec Φ ∈ css.C_X.dual ∧ yFaultVec Φ ∉ css.C_Z, faultWeight (fun _ => p) Φ

theorem faultWeight_const_seven (p : ℝ) (Φ : Finset (Fin 7)) :
    faultWeight (fun _ => p) Φ = p ^ #Φ * (1 - p) ^ (7 - #Φ) := by
  rw [faultWeight, Finset.prod_const, Finset.prod_const, Finset.card_compl, Fintype.card_fin]

/-- **The output error of `|Y⟩` distillation, exactly**: `7 p³ (1 - p)⁴ + p⁷`. -/
theorem yLogicalErrProb_eq (p : ℝ) :
    yLogicalErrProb p = 7 * p ^ 3 * (1 - p) ^ 4 + p ^ 7 := by
  classical
  rw [yLogicalErrProb, Finset.filter_congr (q := YLogicalErr) fun Φ _ => (yLogicalErr_iff Φ).symm]
  simp only [faultWeight_const_seven]
  rw [Finset.sum_comp (fun k => p ^ k * (1 - p) ^ (7 - k)) Finset.card, image_card_yLogicalErr,
    Finset.sum_insert (by decide), Finset.sum_singleton, card_yLogicalErr_three,
    card_yLogicalErr_seven]
  norm_num
  ring

/-- **The acceptance probability of `|Y⟩` distillation, exactly**:
`(1 - p)⁷ + 7 p³ (1 - p)⁴ + 7 p⁴ (1 - p)³ + p⁷`. -/
theorem yAcceptProb_eq (p : ℝ) :
    yAcceptProb p = (1 - p) ^ 7 + 7 * p ^ 3 * (1 - p) ^ 4 + 7 * p ^ 4 * (1 - p) ^ 3 + p ^ 7 := by
  classical
  rw [yAcceptProb, Finset.filter_congr (q := YAccepted) fun Φ _ => (yAccepted_iff Φ).symm]
  simp only [faultWeight_const_seven]
  rw [Finset.sum_comp (fun k => p ^ k * (1 - p) ^ (7 - k)) Finset.card, image_card_yAccepted,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, card_yAccepted_zero, card_yAccepted_three, card_yAccepted_four,
    card_yAccepted_seven]
  norm_num
  ring

/-- **Cubic error suppression of `|Y⟩` distillation with the 7-qubit code**: the output error is
at most `8 p³`. -/
theorem yLogicalErrProb_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : yLogicalErrProb p ≤ 8 * p ^ 3 := by
  rw [yLogicalErrProb_eq]
  have h4 : (1 - p) ^ 4 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hp3 : 0 ≤ p ^ 3 := pow_nonneg hp0 3
  have h7 : p ^ 7 ≤ p ^ 3 := pow_le_pow_of_le_one hp0 hp1 (by norm_num)
  nlinarith

/-- **`|Y⟩` distillation with the 7-qubit code improves the input** (Gottesman, Section 15.7):
for `0 < p ≤ 1/10`, the error rate of the accepted output, `yLogicalErrProb p / yAcceptProb p`,
is smaller than the input error rate `p`. -/
theorem yDistillation_improves {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 10) :
    yLogicalErrProb p / yAcceptProb p < p := by
  have hp1 : p ≤ 1 := by linarith
  have hacc : (1 - p) ^ 7 ≤ yAcceptProb p := by
    rw [yAcceptProb_eq]
    have h1 : 0 ≤ 1 - p := by linarith
    have : 0 ≤ 7 * p ^ 3 * (1 - p) ^ 4 + 7 * p ^ 4 * (1 - p) ^ 3 + p ^ 7 := by positivity
    linarith
  have hbern : (9 / 10 : ℝ) ^ 7 ≤ (1 - p) ^ 7 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 7
  have hacc' : (3 : ℝ) / 10 ≤ yAcceptProb p := by
    have : (3 : ℝ) / 10 ≤ (9 / 10) ^ 7 := by norm_num
    linarith
  rw [div_lt_iff₀ (by linarith)]
  have hle := yLogicalErrProb_le hp0.le hp1
  have hp2 : p ^ 2 ≤ 1 / 100 := by nlinarith
  have : 8 * p ^ 3 < p * yAcceptProb p := by
    have h8 : 8 * p ^ 2 < yAcceptProb p := by linarith
    nlinarith
  linarith

end Steane713
