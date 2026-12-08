/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.MagicFactories

/-!
# A lower bound on the input cost of distillation

Bravyi–Haah, *Magic state distillation with low overhead* (arXiv:1209.2426), §6, the argument
behind the conjecture `γ ≥ 1`: a distillation protocol that consumes `C` noisy inputs, each
bad independently with probability `p`, cannot have output error below `p^C`, because the
event "all inputs are bad" occurs with probability `p^C` and is accepted with a bad output. Hence
`C ≥ log(1/ε_out) / log(1/p)`.

The paper derives `γ ≥ 1` from this together with the unsupported claim "`α ≥ d`"; only the
sound part is formalized here (`docs/coverage/magic_surgery.md`, §8, row "B–Haah, §6").

The protocol is modelled combinatorially, as in `CSSCode.acceptProb` and
`CSSCode.logicalZErrProb`: the set `Φ` of bad inputs determines whether the protocol accepts
(`acc Φ`) and whether its output is bad (`bad Φ`), and `Φ` has the independent law
`faultWeight (fun _ ↦ p)`. The output error is the conditional probability
`ε_out = P(acc ∧ bad) / P(acc)`.

**Scope restriction (deterministic post-selection):** acceptance and badness are functions of
the set of bad inputs, as in the CSS-code model of the library; the hypothesis "the all-bad
input is accepted with a bad output with probability 1" becomes `acc univ ∧ bad univ`. See
`docs/paper-gaps/bravyi_haah_cost_lower_bound.tex`.

## Main statements

* `DistillationCost.pow_card_le_mass`: `p^C ≤ P(acc ∧ bad)`.
* `DistillationCost.pow_card_div_le_errRate`: `p^C / P_acc ≤ ε_out`, and
  `DistillationCost.pow_card_le_errRate`: `p^C ≤ ε_out`.
* `DistillationCost.log_div_log_le_card`: `log(1/ε_out) / log(1/p) ≤ C`.
* `CSSCode.pow_card_le_logicalZErrRate`: the same bound for CSS-code distillation blocks.
-/

open Finset

namespace DistillationCost

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The probability that the set of bad inputs satisfies `S`, when each input is bad
independently with probability `p`. -/
noncomputable def mass (p : ℝ) (S : Finset ι → Prop) [DecidablePred S] : ℝ :=
  ∑ Φ with S Φ, faultWeight (fun _ ↦ p) Φ

theorem faultWeight_univ (p : ℝ) : faultWeight (fun _ : ι ↦ p) univ = p ^ Fintype.card ι := by
  simp [faultWeight]

theorem mass_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset ι → Prop)
    [DecidablePred S] : 0 ≤ mass p S :=
  Finset.sum_nonneg fun Φ _ ↦ faultWeight_nonneg (fun _ ↦ hp0) (fun _ ↦ hp1) Φ

theorem mass_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset ι → Prop)
    [DecidablePred S] : mass p S ≤ 1 := by
  rw [← sum_faultWeight (fun _ : ι ↦ p), mass]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun Φ _ _ ↦ faultWeight_nonneg (fun _ ↦ hp0) (fun _ ↦ hp1) Φ

/-- If the all-bad input satisfies `S`, then `P(S) ≥ p^C`. -/
theorem pow_card_le_mass {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset ι → Prop)
    [DecidablePred S] (hS : S univ) : p ^ Fintype.card ι ≤ mass p S := by
  rw [← faultWeight_univ, mass]
  exact Finset.single_le_sum (fun Φ _ ↦ faultWeight_nonneg (fun _ ↦ hp0) (fun _ ↦ hp1) Φ)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩)

/-- **Bravyi–Haah, §6 (sound part).** If the protocol accepts the all-bad input with a bad
output, its output error rate `ε_out = P(acc ∧ bad) / P(acc)` is at least `p^C / P(acc)`. -/
theorem pow_card_div_le_errRate {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (acc bad : Finset ι → Prop) [DecidablePred acc] [DecidablePred bad]
    (hall : acc univ ∧ bad univ) :
    p ^ Fintype.card ι / mass p acc ≤ mass p (fun Φ ↦ acc Φ ∧ bad Φ) / mass p acc :=
  div_le_div_of_nonneg_right (pow_card_le_mass hp0 hp1 _ hall) (mass_nonneg hp0 hp1 acc)

/-- **Bravyi–Haah, §6 (sound part).** Under the same hypothesis, `ε_out ≥ p^C`. -/
theorem pow_card_le_errRate {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (acc bad : Finset ι → Prop) [DecidablePred acc] [DecidablePred bad]
    (hall : acc univ ∧ bad univ) :
    p ^ Fintype.card ι ≤ mass p (fun Φ ↦ acc Φ ∧ bad Φ) / mass p acc := by
  have hacc : 0 < mass p acc := (pow_pos hp _).trans_le (pow_card_le_mass hp.le hp1 _ hall.1)
  rw [le_div_iff₀ hacc]
  calc p ^ Fintype.card ι * mass p acc ≤ p ^ Fintype.card ι * 1 :=
        mul_le_mul_of_nonneg_left (mass_le_one hp.le hp1 acc) (pow_nonneg hp.le _)
    _ ≤ mass p (fun Φ ↦ acc Φ ∧ bad Φ) := by
        rw [mul_one]; exact pow_card_le_mass hp.le hp1 _ hall

/-- An output error `ε ≥ p^C` with `0 < p < 1` forces `C ≥ log(1/ε) / log(1/p)`. -/
theorem log_div_log_le_of_pow_le {p ε : ℝ} {C : ℕ} (hp : 0 < p) (hp1 : p < 1)
    (h : p ^ C ≤ ε) : Real.log (1 / ε) / Real.log (1 / p) ≤ C := by
  have hε : 0 < ε := (pow_pos hp C).trans_le h
  have hinv : 1 < 1 / p := by
    rw [one_div]
    exact one_lt_inv_iff₀.mpr ⟨hp, hp1⟩
  have hlp : 0 < Real.log (1 / p) := Real.log_pos hinv
  rw [div_le_iff₀ hlp]
  have hlog := Real.log_le_log (pow_pos hp C) h
  rw [Real.log_pow] at hlog
  rw [one_div, Real.log_inv, one_div, Real.log_inv]
  linarith

/-- **Bravyi–Haah, §6 (sound part).** A protocol that accepts the all-bad input with a bad
output uses at least `log(1/ε_out) / log(1/p)` inputs. -/
theorem log_div_log_le_card {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (acc bad : Finset ι → Prop) [DecidablePred acc] [DecidablePred bad]
    (hall : acc univ ∧ bad univ) :
    Real.log (1 / (mass p (fun Φ ↦ acc Φ ∧ bad Φ) / mass p acc)) / Real.log (1 / p) ≤
      Fintype.card ι :=
  log_div_log_le_of_pow_le hp hp1 (pow_card_le_errRate hp hp1.le acc bad hall)

end DistillationCost

namespace CSSCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
/-- **Bravyi–Haah, §6 (sound part), for CSS distillation blocks.** If the all-`Z`-error
pattern has trivial `X`-syndrome and is a logical error, the post-selected logical error rate
under independent `Z` errors of rate `p` is at least `p^n / P_acc ≥ p^n`, and so
`n ≥ log(1/ε_out) / log(1/p)`. -/
theorem pow_card_le_logicalZErrRate (C : CSSCode ι) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hall : faultVec (univ : Finset ι) ∈ C.C_X.dual ∧ faultVec (univ : Finset ι) ∉ C.C_Z) :
    p ^ Fintype.card ι / C.acceptProb p ≤ C.logicalZErrProb p / C.acceptProb p ∧
      p ^ Fintype.card ι ≤ C.logicalZErrProb p / C.acceptProb p ∧
      Real.log (1 / (C.logicalZErrProb p / C.acceptProb p)) / Real.log (1 / p) ≤
        Fintype.card ι := by
  have e1 : C.acceptProb p = DistillationCost.mass p (fun Φ ↦ faultVec Φ ∈ C.C_X.dual) := rfl
  have e2 : C.logicalZErrProb p = DistillationCost.mass p
      (fun Φ ↦ faultVec Φ ∈ C.C_X.dual ∧ faultVec Φ ∉ C.C_Z) := rfl
  rw [e1, e2]
  exact ⟨DistillationCost.pow_card_div_le_errRate hp.le hp1.le _ _ hall,
    DistillationCost.pow_card_le_errRate hp hp1.le _ _ hall,
    DistillationCost.log_div_log_le_card hp hp1 _ _ hall⟩

end CSSCode
