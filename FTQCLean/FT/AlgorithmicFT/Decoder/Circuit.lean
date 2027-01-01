/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AlgorithmicFT.Decoder.Consistency
import FTQCLean.FT.Gadget.LogicalCircuits.Law

/-!
# Total-variation form of the algorithmic fault-tolerance theorem (non-adaptive circuits)

Zhou et al., arXiv:2406.17653v2, SI Theorem 10, bound the deviation of the decoded logical output
distribution from the ideal one. For a non-adaptive circuit in the affine record model
(`AFT.RecordModel`) we prove the total-variation form.

The decoder is any syndrome decoder `κ = dec(D z)` of the detector model; the decoded outputs are
`out z + out A κ` (the corrected observable with frame repair `0`, which by SI Lemma
*frame_trivial* has the same distribution as any other frame repair). The syndrome does not depend
on the frame variables, so conditioned on the faults `e` the decoded outputs are the ideal outputs
shifted by `out A (e + κ)`; when this shift is a frame image the conditional distribution is the
ideal one. The decoding problem whose logical failures are exactly the remaining shots is
`RecordModel.problem`: checks `D A`, logical rows the reliable output parities.

## Main results

* `AFT.RecordModel.tvDist_noisyDist_le`: the total-variation distance between the decoded and the
  ideal output distributions is at most the logical-failure probability of `RecordModel.problem`.
* `AFT.RecordModel.tvDist_le_zhou`: **Zhou et al., arXiv:2406.17653v2, SI Theorem 10, in
  total-variation form, for non-adaptive circuits in the affine record model**: under local
  stochastic noise of rate `p < (121/144) p₀`, `p₀ = (96 e c r)^{-2}`, with a minimum-weight
  decoder, the distance is at most `|faults| / (4 e c r) · (p / p₀)^{⌈d/t⌉/2}`.

**Local fix (exponent):** the printed exponent `d/(2t)` is replaced by the stronger `⌈d/t⌉/2`
(the weight of a logical fault cluster is an integer at least `d/t`); see
`docs/coverage/lukin.md`, errata table.
-/

open Finset Matrix
open ComposableFT (tvDist)

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace AFT

namespace RecordModel

variable {Meas G Det Out ι : Type*} [Fintype Meas] [Fintype G] [DecidableEq G] [Fintype Det]
  [Fintype Out] [DecidableEq Out] [Fintype ι] (M : RecordModel Meas G Det Out ι)

/-- The reliable output parities `cᵀ Λ = 0`, as an index type. -/
abbrev ReliableParity := {c : Out → F2 // c ᵥ* M.frameLogical = 0}

/-- **The decoding problem of the record model**: checks `D A` (the detector model) and, as
logical rows, the reliable output parities composed with the fault flips. -/
def problem : DistProblem Det M.ReliableParity ι where
  H := M.det * M.fault
  L := fun c i => (c.val ᵥ* (M.out * M.fault)) i

theorem problem_H_mulVec (v : ι → F2) : M.problem.H *ᵥ v = M.det *ᵥ (M.fault *ᵥ v) :=
  (mulVec_mulVec _ _ _).symm

theorem problem_L_mulVec (v : ι → F2) (c : M.ReliableParity) :
    (M.problem.L *ᵥ v) c = c.val ⬝ᵥ (M.out *ᵥ (M.fault *ᵥ v)) := by
  rw [mulVec_mulVec, dotProduct_mulVec]
  rfl

/-- A fault configuration flips no reliable parity iff its effect on the outputs is a frame
image. -/
theorem problem_L_mulVec_eq_zero_iff (v : ι → F2) :
    M.problem.L *ᵥ v = 0 ↔ ∃ h, M.frameLogical *ᵥ h = M.out *ᵥ (M.fault *ᵥ v) := by
  rw [M.exists_frameLogical_iff]
  constructor
  · intro hv c hc
    have := congrFun hv ⟨c, hc⟩
    rwa [problem_L_mulVec] at this
  · intro H
    funext c
    rw [problem_L_mulVec]
    exact H c.val c.property

/-- The logical faults of `RecordModel.problem` are the undetected fault configurations whose
effect on the outputs is not a frame image. -/
theorem problem_isLogical_iff (v : ι → F2) :
    M.problem.IsLogical v ↔ M.det *ᵥ (M.fault *ᵥ v) = 0 ∧
      ¬ ∃ h, M.frameLogical *ᵥ h = M.out *ᵥ (M.fault *ᵥ v) := by
  rw [DistProblem.IsLogical, problem_H_mulVec, ← problem_L_mulVec_eq_zero_iff]

/-- The decoded outputs of a record `z` with the syndrome decoder `dec`: `out z + out A κ` with
`κ = dec (D z)`. -/
def decodedOut (dec : (Det → F2) → ι → F2) (z : Meas → F2) : Out → F2 :=
  M.out *ᵥ z + M.out *ᵥ (M.fault *ᵥ dec (M.det *ᵥ z))

/-- The decoded output distribution under the fault distribution `w` on fault sets. -/
noncomputable def noisyDist [DecidableEq ι] (w : Finset ι → ℝ) (dec : (Det → F2) → ι → F2)
    (o : Out → F2) : ℝ :=
  ∑ Φ, w Φ * frameLaw (fun g => M.decodedOut dec (M.record g (F2.indicator Φ))) o

theorem sum_idealDist : ∑ o, M.idealDist o = 1 :=
  sum_frameLaw _

/-- **Total-variation bound by the logical-failure probability.** For a non-adaptive circuit in
the affine record model, a fault distribution `w` (nonnegative, of total weight one) and any
syndrome decoder, the decoded output distribution is within the probability of a logical failure
of `RecordModel.problem` of the ideal output distribution. -/
theorem tvDist_noisyDist_le [DecidableEq ι] {w : Finset ι → ℝ} (hw0 : ∀ Φ, 0 ≤ w Φ)
    (hw1 : ∑ Φ, w Φ = 1) (dec : (Det → F2) → ι → F2) :
    tvDist (M.noisyDist w dec) M.idealDist ≤
      ∑ Φ with M.problem.L *ᵥ (F2.indicator Φ + dec (M.problem.H *ᵥ F2.indicator Φ)) ≠ 0,
        w Φ := by
  refine ComposableFT.tvDist_mixture_le_pred hw0 hw1
    (fun Φ => ⟨fun o => frameLaw_nonneg _ o, sum_frameLaw _⟩)
    ⟨fun o => frameLaw_nonneg _ o, M.sum_idealDist⟩ _ ?_
  intro Φ hgood
  rw [not_not, problem_L_mulVec_eq_zero_iff] at hgood
  obtain ⟨h, hh⟩ := hgood
  have hfun : (fun g => M.decodedOut dec (M.record g (F2.indicator Φ))) =
      fun g => M.correctedObs (M.record g (F2.indicator Φ))
        (dec (M.problem.H *ᵥ F2.indicator Φ)) 0 := by
    funext g
    rw [decodedOut, correctedObs, det_record, problem_H_mulVec, mulVec_zero, add_zero]
  rw [hfun]
  exact M.frameLaw_correctedObs_eq_ideal _ _ 0 hh.symm

/-- The `AFTModel` of a record model, with volume the number of fault mechanisms. -/
def aftModel [DecidableEq ι] (d t Δ : ℕ) (hd : 0 < d) (ht : 0 < t)
    (hspread : ∀ f : ι → F2, M.problem.IsLogical f → d ≤ t * hammingNorm f) (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v : ι, (M.problem.adjGraph.neighborFinset v).card ≤ Δ) :
    AFTModel Det M.ReliableParity ι where
  problem := M.problem
  d := d
  hd_pos := hd
  t := t
  ht_pos := ht
  dist_spread := hspread
  Δ := Δ
  hΔ_pos := hΔ
  degree_le := hdeg
  V := Fintype.card ι
  card_le := le_rfl

end RecordModel

/-- `(√x)^n = x^(n/2)` for `0 ≤ x`. -/
theorem sqrt_pow_eq_rpow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Real.sqrt x ^ n = x ^ ((n : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  ring

/-- **The `(121/144) p₀` regime with the exponent `⌈d/t⌉/2`.** For an AFT model and a
cluster-halving decoder, `Pr[fail] ≤ 12 V / (e Δ) · (p/p₀)^{effDist/2}` with `effDist = ⌈d/t⌉`
(real exponent). -/
theorem AFTModel.prob_logicalFail_le_twelve_effDist {Con Obs ι : Type*} [Fintype Con]
    [Fintype Obs] [Fintype ι] [DecidableEq ι] (M : AFTModel Con Obs ι)
    {dec : Decoder M.problem} (hdec : dec.IsClusterHalving)
    {w : Finset ι → ℝ} {p : ℝ} (hw : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hp : p < (121 / 144 : ℝ) * M.threshold) :
    ∑ Φ with M.problem.L *ᵥ (F2.indicator Φ + dec.decode (M.problem.H *ᵥ F2.indicator Φ)) ≠ 0, w Φ ≤
      (M.V : ℝ) / (Real.exp 1 * (M.Δ : ℝ)) * 12 *
        (p / M.threshold) ^ ((M.effDist : ℝ) / 2) := by
  have hp_lt : p < M.threshold := by linarith [M.threshold_pos]
  have h1 := M.prob_logicalFail_le_vol hdec hw hp0 hp_lt
  have ⟨hsq, hinv⟩ := M.sqrt_div_threshold_lt_eleven_twelfths hp0 hp
  have hx0 : 0 ≤ p / M.threshold := div_nonneg hp0 M.threshold_pos.le
  have hV_nonneg : 0 ≤ (M.V : ℝ) / (Real.exp 1 * (M.Δ : ℝ)) := by
    have : (0 : ℝ) < M.Δ := Nat.cast_pos.2 (by have := M.hΔ_pos; omega)
    positivity
  have hpos : 0 < 1 - Real.sqrt (p / M.threshold) := by linarith
  calc ∑ Φ with M.problem.L *ᵥ (F2.indicator Φ + dec.decode (M.problem.H *ᵥ F2.indicator Φ)) ≠ 0,
          w Φ
      ≤ (M.V : ℝ) / (Real.exp 1 * (M.Δ : ℝ)) *
          ((Real.sqrt (p / M.threshold)) ^ M.effDist * (1 - Real.sqrt (p / M.threshold))⁻¹) := by
        simpa [div_eq_mul_inv, mul_assoc] using h1
    _ ≤ (M.V : ℝ) / (Real.exp 1 * (M.Δ : ℝ)) *
          ((p / M.threshold) ^ ((M.effDist : ℝ) / 2) * 12) := by
        refine mul_le_mul_of_nonneg_left ?_ hV_nonneg
        rw [sqrt_pow_eq_rpow hx0]
        exact mul_le_mul_of_nonneg_left hinv.le (Real.rpow_nonneg hx0 _)
    _ = _ := by ring

namespace RecordModel

variable {Meas G Det Out ι : Type*} [Fintype Meas] [Fintype G] [DecidableEq G] [Fintype Det]
  [Fintype Out] [DecidableEq Out] [Fintype ι] [DecidableEq ι] (M : RecordModel Meas G Det Out ι)

/-- **Zhou et al., arXiv:2406.17653v2, SI Theorem 10, total-variation form, non-adaptive
circuits.** Let the decoding problem of a non-adaptive circuit in the affine record model have
the transversal distance property `d ≤ t·|f|` for its logical faults and adjacency degree at most
`48 c r`. Under local stochastic noise of rate `p < (121/144) p₀`, `p₀ = (96 e c r)^{-2}`, with a
minimum-weight decoder, the decoded output distribution is within
`|faults| / (4 e c r) · (p/p₀)^{⌈d/t⌉/2}` of the ideal output distribution in total variation.

**Local fix (exponent):** `⌈d/t⌉/2` in place of the printed `d/(2t)`, a stronger bound. -/
theorem tvDist_le_zhou {d t c r : ℕ} (hc : 1 ≤ c) (hr : 1 ≤ r) (hd : 0 < d) (ht : 0 < t)
    (hspread : ∀ f : ι → F2, M.problem.IsLogical f → d ≤ t * hammingNorm f)
    (hdeg : ∀ v : ι, (M.problem.adjGraph.neighborFinset v).card ≤ 48 * c * r)
    {dec : Decoder M.problem} (hdec : dec.IsMinWeight)
    {w : Finset ι → ℝ} {p : ℝ} (hw : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hp : p < (121 / 144 : ℝ) * zhouThreshold c r) :
    tvDist (M.noisyDist w dec.decode) M.idealDist ≤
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
  exact (M.tvDist_noisyDist_le hw.nonneg hw.sum_eq_one dec.decode).trans hb

end RecordModel

end AFT
