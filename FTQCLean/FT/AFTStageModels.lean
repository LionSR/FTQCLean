/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AFTStages

/-!
# The stages of the decoder as decoding problems of truncated record models

Zhou et al., arXiv:2406.17653v2, SI Definition *decoding strategy*: stage `j` decodes the
measurement record of the circuit up to the `j`-th logical measurement with a minimum-weight
decoder, and the consistency step (`AFT.commit`) reconciles the stages. `AFT.tvDist_commit_le`
composes the stages with per-stage failure bounds `ε j` as hypotheses. Here the partial decoding
of stage `j` is the decoded output of the record model of the circuit truncated at stage `j`, and
`ε j` is the bound `|faults| / (4 e c r) · (p/p₀)^{⌈d/t⌉/2}` of SI Theorem 10 for that decoding
problem.

## The setting

* `M`: the record model of the whole non-adaptive circuit, with the `N` logical measurements as
  outputs `Fin N`, frame variables `G` and fault mechanisms `ι`; `Λ = M.frameLogical`.
* For each stage `j`, a record model `Mj j` on the same frame variables and faults and a matrix
  `π j` that reads the records of stage `j` off the full record, with `π j (record g e)` the record
  of `Mj j` and the outputs of `Mj j` equal to those of `M` on the first `j` logical measurements
  (`AFT.RecordModel.IsTruncation`). The detectors of `Mj j` are those of the truncated circuit.
* A shot is a pair `(g, Φ)` of frame variables and a fault set, of weight `w Φ / 2^{|G|}`; stage
  `j` outputs `(Mj j).decodedOut (dec j) (π j z)` for the record `z` of the shot.

## Main results

* `AFT.RecordModel.IsTruncation.agreeBelow_decodedOut`: when stage `j` has no logical failure on
  the fault set, its decoded outputs agree on the first `j` logical measurements with the true
  outputs plus a frame image.
* `AFT.RecordModel.sum_stageBad_le`: the probability that stage `j` is wrong, up to a frame image,
  on its first `j` measurements is at most the logical-failure probability of the decoding problem
  of `Mj j`.
* `AFT.RecordModel.prob_fail_le_zhou`: SI Theorem 10 for one decoding problem: that probability
  is at most `|ι| / (4 e c r) · (p/p₀)^{⌈d/t⌉/2}`.
* `AFT.RecordModel.tvDist_commit_le_zhou`: **the composed `N`-stage theorem**: the law of the
  committed reliable readout (with an abort symbol) is within
  `(N + 1) · |ι| / (4 e c r) · (p/p₀)^{⌈d/t⌉/2}`, `p₀ = (96 e c r)^{-2}`, of the ideal readout
  law in total variation.

**Scope restriction (non-adaptive circuits):** one fixed non-adaptive circuit; the stage models
are its truncations. See `docs/paper-gaps/zhou_aft_adaptivity.tex`.
-/

open Finset Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace AFT

namespace RecordModel

variable {Meas G Det ι : Type*} [Fintype Meas] [Fintype G] [DecidableEq G] [Fintype Det]
  [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- **Truncation at stage `j`.** The record model `M'` (records `Meas'`) is the circuit `M`
truncated at stage `j`: the matrix `π` reads its record off the full record, for every frame
configuration and fault configuration, and its outputs agree with those of `M` on the first `j`
logical measurements. -/
structure IsTruncation {Meas' Det' : Type*} [Fintype Meas'] [Fintype Det']
    (M : RecordModel Meas G Det (Fin N) ι) (M' : RecordModel Meas' G Det' (Fin N) ι)
    (π : Matrix Meas' Meas F2) (j : ℕ) : Prop where
  /-- The truncated record is read off the full record. -/
  record : ∀ g e, π *ᵥ M.record g e = M'.record g e
  /-- The outputs agree on the first `j` logical measurements. -/
  out : ∀ z, AgreeBelow j (M'.out *ᵥ (π *ᵥ z)) (M.out *ᵥ z)

/-- The decoded outputs of stage `j`: the decoded outputs of the truncated record model on the
truncated record. -/
def stageOut {Meas' Det' : Type*} [Fintype Meas'] [Fintype Det']
    (M : RecordModel Meas G Det (Fin N) ι) (M' : RecordModel Meas' G Det' (Fin N) ι)
    (π : Matrix Meas' Meas F2) (dec : (Det' → F2) → ι → F2) (g : G → F2) (Φ : Finset ι) :
    Fin N → F2 :=
  M'.decodedOut dec (π *ᵥ M.record g (F2.indicator Φ))

/-- **A stage without logical failure is correct up to a frame image** (Zhou et al.,
arXiv:2406.17653v2, SI Lemma *logical_error_weight*, the stage-`j` decoding). If the decoder of
the truncated record model leaves a fault configuration that flips no reliable parity, then the
decoded outputs of stage `j` agree, on the first `j` logical measurements, with the true ideal
outputs `out (ref + frame g)` plus a frame image `Λ h`. -/
theorem IsTruncation.agreeBelow_decodedOut {Meas' Det' : Type*} [Fintype Meas'] [Fintype Det']
    {M : RecordModel Meas G Det (Fin N) ι} {M' : RecordModel Meas' G Det' (Fin N) ι}
    {π : Matrix Meas' Meas F2} {j : ℕ} (hT : M.IsTruncation M' π j)
    (dec : (Det' → F2) → ι → F2) (g : G → F2) (Φ : Finset ι)
    (hgood : M'.problem.L *ᵥ (F2.indicator Φ + dec (M'.problem.H *ᵥ F2.indicator Φ)) = 0) :
    ∃ h, AgreeBelow j (stageOut M M' π dec g Φ)
      (M.out *ᵥ (M.ref + M.frame *ᵥ g) + M.frameLogical *ᵥ h) := by
  set e := F2.indicator Φ
  set κ := dec (M'.problem.H *ᵥ e)
  obtain ⟨h, hh⟩ := (M'.problem_L_mulVec_eq_zero_iff _).1 hgood
  refine ⟨h, fun i hi => ?_⟩
  have hdec : stageOut M M' π dec g Φ = M'.out *ᵥ (π *ᵥ M.record (g + h) 0) := by
    simp only [stageOut, hT.record]
    rw [decodedOut, det_record, ← problem_H_mulVec, out_record, out_record,
      out_ref_frame_add, hh]
    simp only [mulVec_zero, add_zero, mulVec_add]
    abel
  rw [hdec, hT.out _ i hi]
  unfold RecordModel.record
  rw [mulVec_zero, add_zero, out_ref_frame_add]

/-- The weight of a shot `(g, Φ)`: the weight `w Φ` of the fault set, with uniform frame
variables. -/
noncomputable def shotWeight (w : Finset ι → ℝ) (ω : (G → F2) × Finset ι) : ℝ :=
  w ω.2 / Fintype.card (G → F2)

theorem shotWeight_nonneg {w : Finset ι → ℝ} (hw0 : ∀ Φ, 0 ≤ w Φ) (ω : (G → F2) × Finset ι) :
    0 ≤ shotWeight w ω :=
  div_nonneg (hw0 _) (Nat.cast_nonneg _)

/-- Summing the shot weights over the frame variables of a set of fault sets. The decidability
instances are implicit, to be unified with those of the statement where the bound is used. -/
theorem sum_shotWeight_le (w : Finset ι → ℝ) (hw0 : ∀ Φ, 0 ≤ w Φ)
    (bad : (G → F2) × Finset ι → Prop) {_ : DecidablePred bad} (fail : Finset ι → Prop)
    {_ : DecidablePred fail} (hbad : ∀ ω, bad ω → fail ω.2) :
    ∑ ω with bad ω, shotWeight w ω ≤ ∑ Φ with fail Φ, w Φ := by
  have hcard : (0 : ℝ) < Fintype.card (G → F2) := Nat.cast_pos.2 Fintype.card_pos
  calc ∑ ω with bad ω, shotWeight w ω
      ≤ ∑ ω with fail ω.2, shotWeight w ω :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun ω hω => Finset.mem_filter.2 ⟨Finset.mem_univ _, hbad ω (Finset.mem_filter.1 hω).2⟩)
          fun ω _ _ => shotWeight_nonneg hw0 ω
    _ = ∑ g : G → F2, ∑ Φ with fail Φ, w Φ / Fintype.card (G → F2) := by
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.sum_filter]
        rfl
    _ = ∑ Φ with fail Φ, w Φ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div,
          mul_div_cancel₀ _ hcard.ne']

open scoped Classical in
/-- **The failure probability of stage `j` is at most the logical-failure probability of the
truncated record model.** The shots on which the decoded outputs of stage `j` disagree with the
true outputs, up to every frame image, on the first `j` logical measurements have total weight at
most the probability that the decoder of `M'` fails on the fault set. -/
theorem sum_stageBad_le {Meas' Det' : Type*} [Fintype Meas'] [Fintype Det']
    {M : RecordModel Meas G Det (Fin N) ι} {M' : RecordModel Meas' G Det' (Fin N) ι}
    {π : Matrix Meas' Meas F2} {j : ℕ} (hT : M.IsTruncation M' π j)
    (dec : (Det' → F2) → ι → F2) {w : Finset ι → ℝ} (hw0 : ∀ Φ, 0 ≤ w Φ) :
    ∑ ω with ¬ ∃ h, AgreeBelow j (stageOut M M' π dec ω.1 ω.2)
        (M.out *ᵥ (M.ref + M.frame *ᵥ ω.1) + M.frameLogical *ᵥ h), shotWeight w ω ≤
      ∑ Φ with M'.problem.L *ᵥ (F2.indicator Φ + dec (M'.problem.H *ᵥ F2.indicator Φ)) ≠ 0,
        w Φ :=
  sum_shotWeight_le w hw0 _ _ fun ω hω hgood => hω (hT.agreeBelow_decodedOut dec ω.1 ω.2 hgood)

/-- **Zhou et al., arXiv:2406.17653v2, SI Theorem 10, for one decoding problem.** With the
transversal distance property `d ≤ t·|f|`, adjacency degree at most `48 c r`, a minimum-weight
decoder and local stochastic noise of rate `p < (121/144) p₀`, the logical-failure probability of
`RecordModel.problem` is at most `|ι| / (4 e c r) · (p/p₀)^{⌈d/t⌉/2}`, `p₀ = (96 e c r)^{-2}`.

**Local fix (exponent):** `⌈d/t⌉/2` in place of the printed `d/(2t)`, a stronger bound; see
`docs/coverage/lukin.md`, errata table. -/
theorem prob_fail_le_zhou {Out : Type*} [Fintype Out] [DecidableEq Out]
    (M : RecordModel Meas G Det Out ι) {d t c r : ℕ} (hc : 1 ≤ c) (hr : 1 ≤ r) (hd : 0 < d)
    (ht : 0 < t) (hspread : ∀ f : ι → F2, M.problem.IsLogical f → d ≤ t * hammingNorm f)
    (hdeg : ∀ v : ι, (M.problem.adjGraph.neighborFinset v).card ≤ 48 * c * r)
    {dec : Decoder M.problem} (hdec : dec.IsMinWeight)
    {w : Finset ι → ℝ} {p : ℝ} (hw : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hp : p < (121 / 144 : ℝ) * zhouThreshold c r) :
    ∑ Φ with M.problem.L *ᵥ (F2.indicator Φ + dec.decode (M.problem.H *ᵥ F2.indicator Φ)) ≠ 0,
        w Φ ≤
      (Fintype.card ι : ℝ) / (4 * Real.exp 1 * (c : ℝ) * (r : ℝ)) *
        (p / zhouThreshold c r) ^ ((((d + t - 1) / t : ℕ) : ℝ) / 2) := by
  have hΔ : 1 ≤ 48 * c * r := by
    calc 1 ≤ 48 * 1 := by decide
      _ ≤ 48 * (c * r) := Nat.mul_le_mul_left 48 (Nat.mul_le_mul hc hr)
      _ = 48 * c * r := by ring
  set A := M.aftModel d t (48 * c * r) hd ht hspread hΔ hdeg
  have hthr : A.threshold = zhouThreshold c r := by
    simp only [A, aftModel, AFTModel.threshold, zhouThreshold]
    congr 2
    push_cast
    ring
  have hb := A.prob_logicalFail_le_twelve_effDist (dec := dec) hdec.isClusterHalving hw hp0
    (hthr.symm ▸ hp)
  rw [hthr] at hb
  have hcoef : (A.V : ℝ) / (Real.exp 1 * (A.Δ : ℝ)) * 12 =
      (Fintype.card ι : ℝ) / (4 * Real.exp 1 * (c : ℝ) * (r : ℝ)) := by
    simp only [A, aftModel]
    push_cast
    have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp
    ring
  rw [hcoef] at hb
  exact hb

open scoped Classical in
/-- **Zhou et al., arXiv:2406.17653v2, SI Theorem 10, composed over the `N + 1` stages
(non-adaptive circuits, total-variation form with an abort symbol).**

Let `M` be the record model of a non-adaptive circuit with `N` logical measurements, and for each
stage `j ≤ N` let `Mj j` be its truncation at stage `j` (`IsTruncation`), decoded by a
minimum-weight decoder `dec j`. Assume every stage problem has the transversal distance property
`d ≤ t·|f|` and adjacency degree at most `48 c r`, and the faults are local stochastic of rate
`p < (121/144) p₀`, `p₀ = (96 e c r)^{-2}`, independent of the uniform frame variables. Then for
reliable parities `W` (`W i ᵥ* Λ = 0`) the law of the committed readout of the staged decoder
(`none` for an abort) is within
`(N + 1) · |ι| / (4 e c r) · (p/p₀)^{⌈d/t⌉/2}`
of the law of the ideal readout in total variation.

**Local fix (exponent):** `⌈d/t⌉/2` in place of the printed `d/(2t)`. -/
theorem tvDist_commit_le_zhou {r₀ : ℕ} (M : RecordModel Meas G Det (Fin N) ι)
    (W : Fin r₀ → Fin N → F2) (hW : ∀ i, W i ᵥ* M.frameLogical = 0)
    {Meas' Det' : ℕ → Type*} [∀ j, Fintype (Meas' j)] [∀ j, Fintype (Det' j)]
    (Mj : ∀ j, RecordModel (Meas' j) G (Det' j) (Fin N) ι) (π : ∀ j, Matrix (Meas' j) Meas F2)
    (hT : ∀ j ≤ N, M.IsTruncation (Mj j) (π j) j)
    {d t c r : ℕ} (hc : 1 ≤ c) (hr : 1 ≤ r) (hd : 0 < d) (ht : 0 < t)
    (hspread : ∀ j ≤ N, ∀ f : ι → F2, (Mj j).problem.IsLogical f → d ≤ t * hammingNorm f)
    (hdeg : ∀ j ≤ N, ∀ v : ι, ((Mj j).problem.adjGraph.neighborFinset v).card ≤ 48 * c * r)
    (dec : ∀ j, Decoder (Mj j).problem) (hdec : ∀ j ≤ N, (dec j).IsMinWeight)
    {w : Finset ι → ℝ} {p : ℝ} (hw : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hp : p < (121 / 144 : ℝ) * zhouThreshold c r) :
    tvDist
        (pushLaw (shotWeight w) fun ω => committedReadout M.frameLogical W
          (fun j => stageOut M (Mj j) (π j) (dec j).decode ω.1 ω.2))
        (pushLaw (shotWeight w) fun ω => idealReadout W (M.out *ᵥ (M.ref + M.frame *ᵥ ω.1))) ≤
      (N + 1) * ((Fintype.card ι : ℝ) / (4 * Real.exp 1 * (c : ℝ) * (r : ℝ)) *
        (p / zhouThreshold c r) ^ ((((d + t - 1) / t : ℕ) : ℝ) / 2)) := by
  set ε := (Fintype.card ι : ℝ) / (4 * Real.exp 1 * (c : ℝ) * (r : ℝ)) *
    (p / zhouThreshold c r) ^ ((((d + t - 1) / t : ℕ) : ℝ) / 2)
  have key : ∀ j ≤ N, ∀ inst : DecidablePred fun ω : (G → F2) × Finset ι =>
      ¬ ∃ h, AgreeBelow j (stageOut M (Mj j) (π j) (dec j).decode ω.1 ω.2)
        (M.out *ᵥ (M.ref + M.frame *ᵥ ω.1) + M.frameLogical *ᵥ h),
      (@Finset.filter _ _ inst Finset.univ).sum (shotWeight w) ≤ ε := fun j hj _ =>
    (sum_shotWeight_le w hw.nonneg _ _ fun ω hω hgood =>
      hω ((hT j hj).agreeBelow_decodedOut (dec j).decode ω.1 ω.2 hgood)).trans
    (prob_fail_le_zhou (Mj j) hc hr hd ht (hspread j hj) (hdeg j hj) (hdec j hj) hw hp0 hp)
  have hs := tvDist_commit_le_uniform M.frameLogical W hW
    (fun ω j => stageOut M (Mj j) (π j) (dec j).decode ω.1 ω.2)
    (fun ω => M.out *ᵥ (M.ref + M.frame *ᵥ ω.1)) (shotWeight_nonneg hw.nonneg) ε ?_
  · exact hs
  · intro j hj
    convert key j hj (Classical.decPred _) using 2
    ext ω
    simp only [Finset.mem_filter]

end RecordModel

end AFT
