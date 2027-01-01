/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic.Distillation.FiveToOneDistillation

/-!
# Bravyi–Kitaev Theorems 1 and 2: the distillation thresholds, assembled

Bravyi–Kitaev (quant-ph/0403025v2, Theorems 1 and 2) state that Clifford operations together
with copies of a state `ρ` are universal once the fidelity of `ρ` with the `T`-type state exceeds
`[(1 + √(3/7))/2]^{1/2} ≈ 0.910`, or the fidelity with the `H`-type state exceeds `≈ 0.927`. The
proof iterates a distillation subroutine whose output error `ε_out(ε)` is below `ε` exactly when
`ε` is below the threshold, so that the iterated error tends to zero. This file assembles that
argument from the one-round analyses of `FTQCLean.Codes.Quantum.Distillation` and
`FTQCLean.FT.Magic.Distillation.FiveToOneDistillation`.

* `tendsto_iterate_zero_of_lt_self`: a continuous map `f` of `[0, x]` with `f ≥ 0`, `f 0 = 0` and
  `f y < y` on `(0, x]` has iterates `fⁿ x → 0`. Proved once, used for both protocols.
* `T`-type (Theorem 1): `tendsto_iterate_err5` (the iterated 5-to-1 error tends to zero below
  `ε₀ = (1 - √(3/7))/2`), `iterate_err5_bkThreshold` (at `ε₀` it does not move), and at the level
  of density matrices `roundIter_succ_eq`, `trace_protocol135Output_roundIter_pos` and
  `tendsto_roundIter`: the normalized output of `r` rounds is
  `(1 - ε_r) |T₀⟩⟨T₀| + ε_r |T₁⟩⟨T₁|`, every round accepts with positive probability, and the
  outputs converge to `|T₀⟩⟨T₀|`.
* `H`-type (Theorem 2): the threshold `bk15Threshold` is *defined* as the unique fixed point of
  the exact 15-to-1 output map in `(0, 1/2)` (`distill15Step_eq_self_iff`), lies in
  `(0.141, 0.142)` (`bk15Threshold_mem`), separates improvement from deterioration
  (`distill15Step_lt_self_iff`, `lt_distill15Step_of_bk15Threshold_lt`), and below it the
  iterated error tends to zero (`tendsto_distill15Err`). The fidelity form is
  `sqrt_one_sub_bk15Threshold_mem`: `√(1 - ε_H) ∈ (0.926, 0.927)`, the "`F_H ≈ 0.927`" of §6.

**Scope restriction (assembly):** what is proved and what is assumed. For the `T`-type
protocol each round is the full density-matrix computation (twirl, projection onto the
five-qubit code, decoding, correction); the iteration feeds each round five independent
copies of the previous round's normalized output, which is how `roundIter` is defined, and is
the Bravyi–Kitaev recursion. For the
`H`-type protocol the round is the exact post-selected logical error of the twirled
independent-`Z`-error model (`Distillation.distill15Step_eq`); no density-matrix statement for
the decoded 15-to-1 output is made here. Neither half composes the rounds into a single Clifford
circuit on `ρ^{⊗N}`, and the final step "distilled states plus Cliffords are universal" is the
separate density theorem `cliffordT_dense_specialUnitaryGroup`
(`FT/Synthesis/Universality/CliffordT.lean`), not combined with the above into one statement.
-/

open Filter Topology

namespace BravyiKitaevThresholds

/-! ### Iterating a map below its threshold -/

/-- **Iteration below threshold.** If `f` is continuous on `[0, x]`, nonnegative there, fixes
`0`, and strictly lowers every `y ∈ (0, x]`, then the iterates `fⁿ x` tend to `0`. -/
theorem tendsto_iterate_zero_of_lt_self {f : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hf : ContinuousOn f (Set.Icc 0 x)) (hnn : ∀ y ∈ Set.Icc 0 x, 0 ≤ f y) (hf0 : f 0 = 0)
    (hlt : ∀ y ∈ Set.Ioc 0 x, f y < y) :
    Tendsto (fun n ↦ f^[n] x) atTop (𝓝 0) := by
  have hle : ∀ y ∈ Set.Icc 0 x, f y ≤ y := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with h | h
    · rw [← h, hf0]
    · exact (hlt y ⟨h, hy.2⟩).le
  have hmem : ∀ n, f^[n] x ∈ Set.Icc 0 x := by
    intro n
    induction n with
    | zero => exact ⟨hx, le_rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨hnn _ ih, (hle _ ih).trans ih.2⟩
  have hanti : Antitone fun n ↦ f^[n] x := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    rw [Function.iterate_succ_apply']
    exact hle _ (hmem n)
  set u := fun n ↦ f^[n] x with hu
  have hT : Tendsto u atTop (𝓝 (⨅ n, u n)) :=
    tendsto_atTop_ciInf hanti ⟨0, fun _ ⟨n, hn⟩ ↦ hn ▸ (hmem n).1⟩
  set L := ⨅ n, u n
  have hL : L ∈ Set.Icc 0 x := isClosed_Icc.mem_of_tendsto hT (Eventually.of_forall hmem)
  have hT' : Tendsto u atTop (𝓝[Set.Icc 0 x] L) :=
    tendsto_nhdsWithin_iff.2 ⟨hT, Eventually.of_forall hmem⟩
  have h1 : Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f L)) := (hf L hL).tendsto.comp hT'
  have h2 : Tendsto (fun n ↦ f (u n)) atTop (𝓝 L) := by
    have := hT.comp (tendsto_add_atTop_nat 1)
    refine this.congr fun n ↦ ?_
    simp only [Function.comp_apply, hu, Function.iterate_succ_apply']
  have hfix : f L = L := tendsto_nhds_unique h1 h2
  rcases eq_or_lt_of_le hL.1 with h | h
  · rw [h]; exact hT
  · exact absurd hfix (hlt L ⟨h, hL.2⟩).ne

/-! ### Theorem 1: the `T`-type (5-to-1) threshold -/

section TType

open FaceDistillation MagicTwirl FiveQubit513

/-- The Bravyi–Kitaev fidelity condition `F_T(ρ)² > (1 + √(3/7))/2` is `ε < ε₀` for the input
error `ε = 1 - F_T(ρ)²` (quant-ph/0403025v2, Theorem 1). -/
theorem lt_bkThreshold_iff {ε : ℝ} : ε < bkThreshold ↔ (1 + Real.sqrt (3 / 7)) / 2 < 1 - ε := by
  rw [bkThreshold]; constructor <;> intro h <;> linarith

theorem continuous_err5 : Continuous err5 := by
  unfold err5
  have hd : ∀ ε : ℝ, 2 * (3 + 5 * (1 - 2 * ε) ^ 4) ≠ 0 := fun ε ↦ by positivity
  fun_prop (disch := exact hd _)

theorem err5_nonneg {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : 0 ≤ err5 ε := by
  rw [err5_eq_sq_mul]
  have hc : 5 - 15 * ε + 15 * ε ^ 2 - 4 * ε ^ 3 = 5 * (1 - ε) ^ 3 + ε ^ 3 := by ring
  have h1' : 0 ≤ 1 - ε := by linarith
  rw [hc]
  positivity

/-- **Bravyi–Kitaev Theorem 1, error recursion**: for an input error `0 ≤ ε < ε₀`, the
`r`-fold iterated 5-to-1 output error tends to `0` (quant-ph/0403025v2, §IV). -/
theorem tendsto_iterate_err5 {ε : ℝ} (h0 : 0 ≤ ε) (h : ε < bkThreshold) :
    Tendsto (fun r ↦ err5^[r] ε) atTop (𝓝 0) := by
  have hhalf := bkThreshold_lt_half
  refine tendsto_iterate_zero_of_lt_self h0 continuous_err5.continuousOn
    (fun y hy ↦ err5_nonneg hy.1 (by linarith [hy.2])) err5_zero fun y hy ↦ ?_
  rw [err5_lt_self_iff_lt_threshold hy.1 (by linarith [hy.2]), ← bkThreshold_eq]
  linarith [hy.2]

/-- At the threshold the recursion does not move: `ε₀` is sharp. -/
theorem iterate_err5_bkThreshold (r : ℕ) : err5^[r] bkThreshold = bkThreshold :=
  Function.iterate_fixed err5_bkThreshold r

/-- The normalized accepted output of one round of the 5-to-1 protocol. -/
noncomputable def roundOutput (z : cyclicTransversalFrame.ZeroState) (ρ : Matrix F2 F2 ℂ) :
    Matrix F2 F2 ℂ :=
  ((protocol135Output z ρ).trace)⁻¹ • protocol135Output z ρ

/-- The Bravyi–Kitaev recursion: round `r + 1` is run on five independent copies of the
normalized output of round `r` (quant-ph/0403025v2, §IV). -/
noncomputable def roundIter (z : cyclicTransversalFrame.ZeroState) (ρ : Matrix F2 F2 ℂ) :
    ℕ → Matrix F2 F2 ℂ
  | 0 => ρ
  | r + 1 => roundOutput z (roundIter z ρ r)

theorem roundOutput_eq (z : cyclicTransversalFrame.ZeroState) {ρ : Matrix F2 F2 ℂ}
    (hρ : ρ.trace = 1) {ε : ℝ} (hε : (projRPlus * ρ).trace = 1 - ε) :
    roundOutput z ρ =
      (1 - (err5 ε : ℂ)) • projRPlus + (err5 ε : ℂ) • projRMinus := by
  rw [roundOutput, trace_protocol135Output z hρ hε, protocol135Output_eq z hρ hε, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast (acc5_pos ε).ne'), one_smul]

private theorem trace_mix (e : ℂ) :
    ((1 - e) • projRPlus + e • projRMinus).trace = 1 ∧
      (projRPlus * ((1 - e) • projRPlus + e • projRMinus)).trace = 1 - e := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, trace_projRPlus,
      trace_projRMinus]
    simp
  · rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, projRPlus_mul_self,
      projRPlus_mul_projRMinus, smul_zero, add_zero, Matrix.trace_smul, trace_projRPlus]
    simp

private theorem roundIter_inv (z : cyclicTransversalFrame.ZeroState) {ρ : Matrix F2 F2 ℂ}
    (hρ : ρ.trace = 1) {ε : ℝ} (hε : (projRPlus * ρ).trace = 1 - ε) (r : ℕ) :
    (roundIter z ρ r).trace = 1 ∧
      (projRPlus * roundIter z ρ r).trace = 1 - (err5^[r] ε : ℝ) := by
  induction r with
  | zero => exact ⟨hρ, by rw [Function.iterate_zero_apply]; exact hε⟩
  | succ r ih =>
    have h := roundOutput_eq z ih.1 ih.2
    simp only [roundIter, h]
    rw [Function.iterate_succ_apply']
    exact trace_mix _

/-- **Bravyi–Kitaev Theorem 1, state after `r + 1` rounds**: for any single-qubit `ρ` of trace `1`
with `⟨T₀|ρ|T₀⟩ = 1 - ε`, the normalized output of `r + 1` rounds is
`(1 - ε_{r+1}) |T₀⟩⟨T₀| + ε_{r+1} |T₁⟩⟨T₁|` with `ε_{r+1} = ε_out^{r+1}(ε)`. -/
theorem roundIter_succ_eq (z : cyclicTransversalFrame.ZeroState) {ρ : Matrix F2 F2 ℂ}
    (hρ : ρ.trace = 1) {ε : ℝ} (hε : (projRPlus * ρ).trace = 1 - ε) (r : ℕ) :
    roundIter z ρ (r + 1) =
      (1 - (err5^[r + 1] ε : ℂ)) • projRPlus + (err5^[r + 1] ε : ℂ) • projRMinus := by
  have hI := roundIter_inv z hρ hε r
  simp only [roundIter, roundOutput_eq z hI.1 hI.2, Function.iterate_succ_apply']

/-- Every round of the recursion is accepted with positive probability `acc5 ε_r ≥ 1/16`. -/
theorem trace_protocol135Output_roundIter_pos (z : cyclicTransversalFrame.ZeroState)
    {ρ : Matrix F2 F2 ℂ} (hρ : ρ.trace = 1) {ε : ℝ} (hε : (projRPlus * ρ).trace = 1 - ε)
    (r : ℕ) :
    (protocol135Output z (roundIter z ρ r)).trace = acc5 (err5^[r] ε) ∧
      0 < acc5 (err5^[r] ε) := by
  have hI := roundIter_inv z hρ hε r
  exact ⟨trace_protocol135Output z hI.1 hI.2, acc5_pos _⟩

/-- **Bravyi–Kitaev Theorem 1, convergence**: if `F_T(ρ)² = 1 - ε > (1 + √(3/7))/2` (with
`0 ≤ ε`), the normalized outputs of the recursion converge to the `T`-type state `|T₀⟩⟨T₀|`
(quant-ph/0403025v2, Theorem 1 and §IV). -/
theorem tendsto_roundIter (z : cyclicTransversalFrame.ZeroState) {ρ : Matrix F2 F2 ℂ}
    (hρ : ρ.trace = 1) {ε : ℝ} (hε : (projRPlus * ρ).trace = 1 - ε) (h0 : 0 ≤ ε)
    (hF : (1 + Real.sqrt (3 / 7)) / 2 < 1 - ε) :
    Tendsto (roundIter z ρ) atTop (𝓝 projRPlus) := by
  have he := tendsto_iterate_err5 h0 (lt_bkThreshold_iff.2 hF)
  have he' : Tendsto (fun r ↦ (err5^[r + 1] ε : ℂ)) atTop (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp (he.comp (tendsto_add_atTop_nat 1))
    rw [Complex.ofReal_zero] at this
    exact this
  have hlim : Tendsto (fun r ↦ (1 - (err5^[r + 1] ε : ℂ)) • projRPlus +
      (err5^[r + 1] ε : ℂ) • projRMinus) atTop (𝓝 projRPlus) := by
    have := (((tendsto_const_nhds (x := (1 : ℂ))).sub he').smul_const projRPlus).add
      (he'.smul_const projRMinus)
    simpa using this
  refine (tendsto_add_atTop_iff_nat 1).1 (hlim.congr fun r ↦ ?_)
  exact (roundIter_succ_eq z hρ hε r).symm

end TType

/-! ### Theorem 2: the `H`-type (15-to-1) threshold -/

section HType

open Distillation

/-- The sign function of one round of 15-to-1 distillation: `p(t) = t³ + t² - 2t - 16` at
`t = u + 1/u`, `u = (1 - 2ε)²`. For `0 < ε < 1/2`, `ε_out(ε) - ε` has the sign of
`bk15Sign ε` (`distill15Step_sub_self_eq`). -/
noncomputable def bk15Sign (ε : ℝ) : ℝ :=
  let t := (1 - 2 * ε) ^ 2 + ((1 - 2 * ε) ^ 2)⁻¹
  t ^ 3 + t ^ 2 - 2 * t - 16

theorem distill15Step_sub_self_eq {ε : ℝ} (h1 : ε < 1 / 2) :
    distill15Step ε - ε = (1 - 2 * ε) * (1 - (1 - 2 * ε) ^ 2) * ((1 - 2 * ε) ^ 2) ^ 3 /
      (2 * (1 + 15 * (1 - 2 * ε) ^ 8)) * bk15Sign ε := by
  have hu : (1 - 2 * ε) ^ 2 ≠ 0 := by
    have : 0 < 1 - 2 * ε := by linarith
    positivity
  have hg : ((1 - 2 * ε) ^ 2) ^ 6 + ((1 - 2 * ε) ^ 2) ^ 5 + ((1 - 2 * ε) ^ 2) ^ 4 -
      14 * ((1 - 2 * ε) ^ 2) ^ 3 + ((1 - 2 * ε) ^ 2) ^ 2 + (1 - 2 * ε) ^ 2 + 1 =
      ((1 - 2 * ε) ^ 2) ^ 3 * bk15Sign ε := by
    simp only [bk15Sign]
    generalize (1 - 2 * ε) ^ 2 = u at hu ⊢
    field_simp
    ring
  rw [distill15Step_sub_self, hg]
  ring

private theorem sign_factor_pos {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    0 < (1 - 2 * ε) * (1 - (1 - 2 * ε) ^ 2) * ((1 - 2 * ε) ^ 2) ^ 3 /
      (2 * (1 + 15 * (1 - 2 * ε) ^ 8)) := by
  have hl0 : 0 < 1 - 2 * ε := by linarith
  have hl1 : 0 < 1 - (1 - 2 * ε) ^ 2 := by nlinarith
  have := qrm15_den_pos ε
  positivity

theorem distill15Step_lt_self_iff_bk15Sign {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    distill15Step ε < ε ↔ bk15Sign ε < 0 := by
  have hc := sign_factor_pos h0 h1
  rw [← sub_neg, distill15Step_sub_self_eq h1]
  constructor
  · intro h; by_contra h'; push Not at h'; nlinarith
  · intro h; nlinarith

theorem distill15Step_eq_self_iff_bk15Sign {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    distill15Step ε = ε ↔ bk15Sign ε = 0 := by
  have hc := sign_factor_pos h0 h1
  rw [← sub_eq_zero, distill15Step_sub_self_eq h1, mul_eq_zero, or_iff_right hc.ne']

/-- `bk15Sign` is strictly increasing on `(0, 1/2)`: `t = u + 1/u` increases as `u = (1-2ε)²`
decreases in `(0, 1)`, and `p` increases for `t ≥ 2`. -/
theorem bk15Sign_strictMonoOn : StrictMonoOn bk15Sign (Set.Ioo 0 (1 / 2)) := by
  intro a ha b hb hab
  simp only [bk15Sign]
  set u := (1 - 2 * a) ^ 2 with hu
  set v := (1 - 2 * b) ^ 2 with hv
  have hv0 : 0 < v := by have : 0 < 1 - 2 * b := by linarith [hb.2]
                         positivity
  have hvu : v < u := by rw [hu, hv]; nlinarith [ha.1, hb.2]
  have hu1 : u < 1 := by rw [hu]; nlinarith [ha.1, ha.2]
  have hu0 : 0 < u := hv0.trans hvu
  set s := u + u⁻¹
  set t := v + v⁻¹
  have hst : s < t := by
    have : t - s = (u - v) * (1 - v * u) / (u * v) := by
      simp only [s, t]; field_simp; ring
    have hvu1 : v * u < 1 := by nlinarith
    have : 0 < t - s := by rw [this]; apply div_pos (mul_pos (by linarith) (by linarith))
                                         (mul_pos hu0 hv0)
    linarith
  have hs2 : 2 ≤ s := by
    have : s - 2 = (u - 1) ^ 2 / u := by simp only [s]; field_simp; ring
    have : 0 ≤ s - 2 := by rw [this]; positivity
    linarith
  nlinarith [mul_pos (sub_pos.2 hst) (by nlinarith : (0 : ℝ) < t ^ 2 + t * s + s ^ 2 + t + s - 2)]

theorem continuousOn_bk15Sign : ContinuousOn bk15Sign (Set.Ioo 0 (1 / 2)) := by
  intro ε hε
  have hu : (1 - 2 * ε) ^ 2 ≠ 0 := by
    have : 0 < 1 - 2 * ε := by linarith [hε.2]
    positivity
  unfold bk15Sign
  exact (ContinuousAt.continuousWithinAt (by fun_prop (disch := exact hu)))

theorem bk15Sign_lower : bk15Sign 0.141 < 0 := by norm_num [bk15Sign]

theorem bk15Sign_upper : 0 < bk15Sign 0.142 := by norm_num [bk15Sign]

theorem exists_bk15Sign_eq_zero : ∃ ε ∈ Set.Ioo (0.141 : ℝ) 0.142, bk15Sign ε = 0 := by
  have hsub : Set.Icc (0.141 : ℝ) 0.142 ⊆ Set.Ioo 0 (1 / 2) := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨ε, hε, hz⟩ := intermediate_value_Icc (by norm_num) (continuousOn_bk15Sign.mono hsub)
    (show (0 : ℝ) ∈ Set.Icc (bk15Sign 0.141) (bk15Sign 0.142) from
      ⟨bk15Sign_lower.le, bk15Sign_upper.le⟩)
  refine ⟨ε, ⟨?_, ?_⟩, hz⟩
  · rcases eq_or_lt_of_le hε.1 with h | h
    · rw [← h] at hz; linarith [bk15Sign_lower]
    · exact h
  · rcases eq_or_lt_of_le hε.2 with h | h
    · rw [h] at hz; linarith [bk15Sign_upper]
    · exact h

/-- **The Bravyi–Kitaev `H`-type threshold error** `ε_H ≈ 0.1415` (quant-ph/0403025v2, §6):
the root of `ε_out(ε) = ε` in `(0.141, 0.142)`, which is the unique fixed point of the exact
15-to-1 output map in `(0, 1/2)` (`distill15Step_eq_self_iff`). -/
noncomputable def bk15Threshold : ℝ := Classical.choose exists_bk15Sign_eq_zero

theorem bk15Threshold_mem : bk15Threshold ∈ Set.Ioo (0.141 : ℝ) 0.142 :=
  (Classical.choose_spec exists_bk15Sign_eq_zero).1

theorem bk15Sign_bk15Threshold : bk15Sign bk15Threshold = 0 :=
  (Classical.choose_spec exists_bk15Sign_eq_zero).2

private theorem bk15Threshold_mem_Ioo : bk15Threshold ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
  ⟨by linarith [bk15Threshold_mem.1], by linarith [bk15Threshold_mem.2]⟩

/-- `ε_H` is a fixed point of the 15-to-1 output map. -/
theorem distill15Step_bk15Threshold : distill15Step bk15Threshold = bk15Threshold :=
  (distill15Step_eq_self_iff_bk15Sign bk15Threshold_mem_Ioo.1 bk15Threshold_mem_Ioo.2).2
    bk15Sign_bk15Threshold

/-- **Unique nontrivial fixed point** of the 15-to-1 output map in `(0, 1/2)`. -/
theorem distill15Step_eq_self_iff {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    distill15Step ε = ε ↔ ε = bk15Threshold := by
  rw [distill15Step_eq_self_iff_bk15Sign h0 h1, ← bk15Sign_bk15Threshold]
  exact bk15Sign_strictMonoOn.injOn.eq_iff ⟨h0, h1⟩ bk15Threshold_mem_Ioo

/-- **Below `ε_H` one round improves, and only there** (quant-ph/0403025v2, §6). -/
theorem distill15Step_lt_self_iff {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    distill15Step ε < ε ↔ ε < bk15Threshold := by
  rw [distill15Step_lt_self_iff_bk15Sign h0 h1, ← bk15Sign_bk15Threshold]
  exact bk15Sign_strictMonoOn.lt_iff_lt ⟨h0, h1⟩ bk15Threshold_mem_Ioo

/-- Above `ε_H` one round makes the error worse. -/
theorem lt_distill15Step_of_bk15Threshold_lt {ε : ℝ} (h0 : bk15Threshold < ε) (h1 : ε < 1 / 2) :
    ε < distill15Step ε := by
  have hε0 : 0 < ε := bk15Threshold_mem_Ioo.1.trans h0
  rcases lt_trichotomy (distill15Step ε) ε with h | h | h
  · exact absurd ((distill15Step_lt_self_iff hε0 h1).1 h) (not_lt.2 h0.le)
  · exact absurd ((distill15Step_eq_self_iff hε0 h1).1 h) h0.ne'
  · exact h

/-- The threshold fidelity `F_H = √(1 - ε_H)` lies in `(0.926, 0.927)`: the "`F_H ≈ 0.927`" of
quant-ph/0403025v2, Theorem 2 and §6. -/
theorem sqrt_one_sub_bk15Threshold_mem :
    Real.sqrt (1 - bk15Threshold) ∈ Set.Ioo (0.926 : ℝ) 0.927 := by
  obtain ⟨h1, h2⟩ := bk15Threshold_mem
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num; linarith
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num; linarith

/-- The numerator of the 15-to-1 output error as a sum of squares:
`1 + 15 λ⁸ - 15 λ⁷ - λ¹⁵ = (1 - λ) ∑_{k<7} λ^k (1 - λ^{7-k})²`. -/
theorem qrm15_num_eq_sum_sq (l : ℝ) :
    1 + 15 * l ^ 8 - 15 * l ^ 7 - l ^ 15 = (1 - l) * ((1 - l ^ 7) ^ 2 + l * (1 - l ^ 6) ^ 2 +
      l ^ 2 * (1 - l ^ 5) ^ 2 + l ^ 3 * (1 - l ^ 4) ^ 2 + l ^ 4 * (1 - l ^ 3) ^ 2 +
      l ^ 5 * (1 - l ^ 2) ^ 2 + l ^ 6 * (1 - l) ^ 2) := by
  ring

theorem distill15Step_nonneg' {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2) : 0 ≤ distill15Step ε := by
  rw [distill15Step_eq, qrm15_num_eq_sum_sq]
  have hl0 : 0 ≤ 1 - 2 * ε := by linarith
  have hl1 : 0 ≤ 1 - (1 - 2 * ε) := by linarith
  have := qrm15_den_pos ε
  positivity

theorem continuous_distill15Step : Continuous distill15Step := by
  rw [show distill15Step = fun ε ↦ (1 + 15 * (1 - 2 * ε) ^ 8 - 15 * (1 - 2 * ε) ^ 7 -
      (1 - 2 * ε) ^ 15) / (2 * (1 + 15 * (1 - 2 * ε) ^ 8)) from funext distill15Step_eq]
  have hd : ∀ ε : ℝ, 2 * (1 + 15 * (1 - 2 * ε) ^ 8) ≠ 0 := fun ε ↦ by
    have := qrm15_den_pos ε
    positivity
  fun_prop (disch := exact hd _)

theorem distill15Err_eq_iterate (p : ℝ) (r : ℕ) : distill15Err p r = distill15Step^[r] p := by
  induction r with
  | zero => rfl
  | succ r ih => rw [distill15Err_succ, ih, Function.iterate_succ_apply']

/-- **Bravyi–Kitaev Theorem 2, error recursion**: for an input error `0 ≤ p < ε_H`, the
iterated 15-to-1 output error tends to `0` (quant-ph/0403025v2, §6). This extends
`Distillation.tendsto_zero_distill15Err`, which needs `p ≤ 1/100`, to the whole region below
the threshold. -/
theorem tendsto_distill15Err {p : ℝ} (h0 : 0 ≤ p) (h : p < bk15Threshold) :
    Tendsto (distill15Err p) atTop (𝓝 0) := by
  have hth := bk15Threshold_mem_Ioo
  have hf0 : distill15Step 0 = 0 := by rw [distill15Step_eq]; norm_num
  simp only [funext (distill15Err_eq_iterate p)]
  refine tendsto_iterate_zero_of_lt_self h0 continuous_distill15Step.continuousOn
    (fun y hy ↦ distill15Step_nonneg' hy.1 (by linarith [hy.2, hth.2])) hf0 fun y hy ↦ ?_
  exact (distill15Step_lt_self_iff hy.1 (by linarith [hy.2, hth.2])).2 (by linarith [hy.2])

/-- At `ε_H` the 15-to-1 recursion does not move: the threshold is sharp. -/
theorem distill15Err_bk15Threshold (r : ℕ) : distill15Err bk15Threshold r = bk15Threshold := by
  rw [distill15Err_eq_iterate]
  exact Function.iterate_fixed distill15Step_bk15Threshold r

end HType

end BravyiKitaevThresholds
