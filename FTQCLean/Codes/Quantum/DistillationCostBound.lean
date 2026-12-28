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
sound part is proved here.

The protocol is modelled both in the general randomized form — where each bad-input set `Φ`
induces an acceptance probability `accProb Φ ∈ [0, 1]` and a joint accept-and-bad probability
`badProb Φ ∈ [0, accProb Φ]` (including averaging over any finite internal randomness space `Ω`) —
and in the deterministic combinatorial special case (`acc Φ`, `bad Φ`) used by `CSSCode.acceptProb`
and `CSSCode.logicalZErrProb`. In every case `Φ` follows the independent law
`faultWeight (fun _ ↦ p)`, and the output error is `ε_out = P(acc ∧ bad) / P(acc)`.

## Main statements

* `DistillationCost.pow_card_le_expect`, `DistillationCost.pow_card_div_le_errRate_rand`,
  `DistillationCost.pow_card_le_errRate_rand`, `DistillationCost.log_div_log_le_card_rand`:
  the general randomized-protocol lower bounds (`p^C / P_acc ≤ ε_out`, `p^C ≤ ε_out`,
  `log(1/ε_out) / log(1/p) ≤ C`) whenever the all-bad input is accepted with a bad output with
  probability `1`.
* `DistillationCost.pow_card_le_errRate_of_internalRandomness`,
  `DistillationCost.log_div_log_le_card_of_internalRandomness`: averaging over arbitrary finite
  internal randomness `(Ω, μ)`.
* `DistillationCost.pow_card_le_mass`, `DistillationCost.pow_card_div_le_errRate`,
  `DistillationCost.pow_card_le_errRate`, `DistillationCost.log_div_log_le_card`:
  deterministic combinatorial specializations.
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

/-! ### Randomized protocols and internal-randomness averaging -/

/-- Expected value of a conditional probability `f : Finset ι → ℝ` under the independent
bad-input law `faultWeight (fun _ ↦ p)`. -/
noncomputable def expect (p : ℝ) (f : Finset ι → ℝ) : ℝ :=
  ∑ Φ : Finset ι, faultWeight (fun _ ↦ p) Φ * f Φ

theorem expect_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f : Finset ι → ℝ}
    (hf0 : ∀ Φ, 0 ≤ f Φ) : 0 ≤ expect p f :=
  Finset.sum_nonneg fun Φ _ ↦
    mul_nonneg (faultWeight_nonneg (fun _ ↦ hp0) (fun _ ↦ hp1) Φ) (hf0 Φ)

theorem expect_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f : Finset ι → ℝ}
    (hf1 : ∀ Φ, f Φ ≤ 1) : expect p f ≤ 1 := by
  rw [← sum_faultWeight (fun _ : ι ↦ p), expect]
  refine Finset.sum_le_sum fun Φ _ ↦ ?_
  calc faultWeight (fun _ ↦ p) Φ * f Φ
      ≤ faultWeight (fun _ ↦ p) Φ * 1 :=
        mul_le_mul_of_nonneg_left (hf1 Φ) (faultWeight_nonneg (fun _ ↦ hp0) (fun _ ↦ hp1) Φ)
    _ = faultWeight (fun _ ↦ p) Φ := mul_one _

/-- If `f univ = 1` and `f ≥ 0`, then `p^C ≤ E[f]`. -/
theorem pow_card_le_expect {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f : Finset ι → ℝ}
    (hf0 : ∀ Φ, 0 ≤ f Φ) (hall : f univ = 1) : p ^ Fintype.card ι ≤ expect p f := by
  have huniv : faultWeight (fun _ : ι ↦ p) univ * f univ = p ^ Fintype.card ι := by
    rw [faultWeight_univ, hall, mul_one]
  rw [← huniv, expect]
  exact Finset.single_le_sum
    (f := fun Φ => faultWeight (fun _ ↦ p) Φ * f Φ)
    (fun Φ _ ↦ mul_nonneg (faultWeight_nonneg (fun _ ↦ hp0) (fun _ ↦ hp1) Φ) (hf0 Φ))
    (Finset.mem_univ univ)

/-- **Bravyi–Haah, §6 (sound part), randomized protocols.** If a randomized distillation protocol
accepts each input pattern `Φ` with probability `accProb Φ ∈ [0, 1]` and produces an accepted bad
output with joint probability `badProb Φ ∈ [0, accProb Φ]`, and accepts the all-bad input with a
bad output with probability `1` (`badProb univ = 1`), then `p^C / P_acc ≤ ε_out`. -/
theorem pow_card_div_le_errRate_rand {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {accProb badProb : Finset ι → ℝ}
    (hacc0 : ∀ Φ, 0 ≤ accProb Φ) (hbad0 : ∀ Φ, 0 ≤ badProb Φ)
    (hall : badProb univ = 1) :
    p ^ Fintype.card ι / expect p accProb ≤ expect p badProb / expect p accProb :=
  div_le_div_of_nonneg_right (pow_card_le_expect hp0 hp1 hbad0 hall) (expect_nonneg hp0 hp1 hacc0)

/-- **Bravyi–Haah, §6 (sound part), randomized protocols.** Under the same hypotheses with
`badProb Φ ≤ accProb Φ ≤ 1`, the output error rate satisfies `p^C ≤ ε_out`. -/
theorem pow_card_le_errRate_rand {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    {accProb badProb : Finset ι → ℝ}
    (hbad0 : ∀ Φ, 0 ≤ badProb Φ) (hle : ∀ Φ, badProb Φ ≤ accProb Φ)
    (hacc1 : ∀ Φ, accProb Φ ≤ 1) (hall : badProb univ = 1) :
    p ^ Fintype.card ι ≤ expect p badProb / expect p accProb := by
  have hacc0 : ∀ Φ, 0 ≤ accProb Φ := fun Φ ↦ (hbad0 Φ).trans (hle Φ)
  have hall_acc : accProb univ = 1 := le_antisymm (hacc1 univ) (hall ▸ hle univ)
  have hacc_pos : 0 < expect p accProb :=
    (pow_pos hp _).trans_le (pow_card_le_expect hp.le hp1 hacc0 hall_acc)
  rw [le_div_iff₀ hacc_pos]
  calc p ^ Fintype.card ι * expect p accProb
      ≤ p ^ Fintype.card ι * 1 :=
        mul_le_mul_of_nonneg_left (expect_le_one hp.le hp1 hacc1) (pow_nonneg hp.le _)
    _ ≤ expect p badProb := by
        rw [mul_one]; exact pow_card_le_expect hp.le hp1 hbad0 hall

/-- **Bravyi–Haah, §6 (sound part), randomized protocols.** A randomized distillation protocol
that accepts the all-bad input with a bad output with probability `1` uses at least
`log(1/ε_out) / log(1/p)` inputs. -/
theorem log_div_log_le_card_rand {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    {accProb badProb : Finset ι → ℝ}
    (hbad0 : ∀ Φ, 0 ≤ badProb Φ) (hle : ∀ Φ, badProb Φ ≤ accProb Φ)
    (hacc1 : ∀ Φ, accProb Φ ≤ 1) (hall : badProb univ = 1) :
    Real.log (1 / (expect p badProb / expect p accProb)) / Real.log (1 / p) ≤ Fintype.card ι :=
  log_div_log_le_of_pow_le hp hp1 (pow_card_le_errRate_rand hp hp1.le hbad0 hle hacc1 hall)

/-- Averaging a protocol with finite internal randomness `(Ω, μ)` over `Ω` reduces directly to
`expect`. If every internal-randomness outcome with nonzero probability accepts the all-bad input
with a bad output, then the joint-law output error satisfies `ε_out ≥ p^C` and
`C ≥ log(1/ε_out) / log(1/p)`. -/
theorem pow_card_le_errRate_of_internalRandomness {Ω : Type*} [Fintype Ω] {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) {μ : Ω → ℝ} (hμ0 : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω : Ω, μ ω = 1)
    (acc bad : Finset ι → Ω → Prop) [∀ Φ, DecidablePred (acc Φ)] [∀ Φ, DecidablePred (bad Φ)]
    (hall : ∀ ω, μ ω ≠ 0 → acc univ ω ∧ bad univ ω) :
    let pAcc : ℝ := ∑ Φ : Finset ι, ∑ ω with acc Φ ω, faultWeight (fun _ ↦ p) Φ * μ ω
    let pBad : ℝ := ∑ Φ : Finset ι, ∑ ω with acc Φ ω ∧ bad Φ ω, faultWeight (fun _ ↦ p) Φ * μ ω
    p ^ Fintype.card ι / pAcc ≤ pBad / pAcc ∧
      p ^ Fintype.card ι ≤ pBad / pAcc ∧
      Real.log (1 / (pBad / pAcc)) / Real.log (1 / p) ≤ Fintype.card ι := by
  let accProb : Finset ι → ℝ := fun Φ ↦ ∑ ω with acc Φ ω, μ ω
  let badProb : Finset ι → ℝ := fun Φ ↦ ∑ ω with acc Φ ω ∧ bad Φ ω, μ ω
  have hacc_eq :
      (∑ Φ : Finset ι, ∑ ω with acc Φ ω, faultWeight (fun _ ↦ p) Φ * μ ω) = expect p accProb := by
    unfold expect accProb
    refine Finset.sum_congr rfl fun Φ _ ↦ ?_
    rw [Finset.mul_sum]
  have hbad_eq :
      (∑ Φ : Finset ι, ∑ ω with acc Φ ω ∧ bad Φ ω, faultWeight (fun _ ↦ p) Φ * μ ω) =
        expect p badProb := by
    unfold expect badProb
    refine Finset.sum_congr rfl fun Φ _ ↦ ?_
    rw [Finset.mul_sum]
  have hbad0 : ∀ Φ, 0 ≤ badProb Φ := fun Φ ↦ Finset.sum_nonneg fun ω _ ↦ hμ0 ω
  have hacc0 : ∀ Φ, 0 ≤ accProb Φ := fun Φ ↦ Finset.sum_nonneg fun ω _ ↦ hμ0 ω
  have hle : ∀ Φ, badProb Φ ≤ accProb Φ := fun Φ ↦
    Finset.sum_le_sum_of_subset_of_nonneg (fun ω hω ↦ by
      simp only [mem_filter, mem_univ, true_and] at hω ⊢; exact hω.1) fun ω _ _ ↦ hμ0 ω
  have hacc1 : ∀ Φ, accProb Φ ≤ 1 := fun Φ ↦ by
    rw [← hμ1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ω _ _ ↦ hμ0 ω
  have hall_bad : badProb univ = 1 := by
    rw [← hμ1]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun ω _ hω ↦ ?_
    by_contra hne
    exact hω (Finset.mem_filter.2 ⟨Finset.mem_univ _, hall ω hne⟩)
  dsimp only
  rw [hacc_eq, hbad_eq]
  exact ⟨pow_card_div_le_errRate_rand hp.le hp1.le hacc0 hbad0 hall_bad,
    pow_card_le_errRate_rand hp hp1.le hbad0 hle hacc1 hall_bad,
    log_div_log_le_card_rand hp hp1 hbad0 hle hacc1 hall_bad⟩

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
