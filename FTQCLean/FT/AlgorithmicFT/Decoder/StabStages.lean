/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AlgorithmicFT.Decoder.StageModels
import FTQCLean.FT.AlgorithmicFT.Decoder.StabRecord

/-!
# The staged decoder for the Born-rule distributions of a stabilizer circuit

Zhou et al., arXiv:2406.17653v2, SI Definition *decoding strategy* and SI Theorem 10: stage `j`
decodes the measurement record up to the `j`-th logical measurement, and the consistency step
commits the outputs. `AFT.RecordModel.tvDist_commit_le_zhou` composes the stages for record
models. Here the record model is the one derived from the stabilizer simulation of a non-adaptive
circuit (`AFT.FOp.StabLaw.recordModel`), the stage models are its restrictions to the part of the
record each stage reads, and the conclusion is stated for the laws computed from the Born-rule
probabilities `probR`.

## Main definitions

* `AFT.RecordModel.restrict`: the record model read through a matrix `π` (the records a stage
  sees), with its own detectors and outputs on those records.
* `AFT.FOp.bornPushLaw`: the law of a function of the record of a noisy circuit, from the
  Born-rule probabilities of the records and the weights of the fault sets.
* `AFT.FOp.StabLaw.stageModel`: the restriction of the derived record model at one stage.

## Main results

* `AFT.RecordModel.isTruncation_restrict`: a restriction whose outputs agree with those of the
  circuit on the first `j` logical measurements is a truncation at stage `j`.
* `AFT.FOp.StabLaw.fiberWeight_shotWeight_eq_bornPushLaw`: the law of a function of the record, over
  uniform frame variables and the fault weights, is its Born-rule law.
* `AFT.FOp.StabLaw.tvDist_commit_born_le_zhou`: **SI Theorem 10 composed over the `N + 1` stages,
  for the Born-rule distributions of a non-adaptive stabilizer circuit**: the Born-rule law of the
  committed reliable readout (with an abort symbol) is within
  `(N + 1) · |faults| / (4 e c r) · (p/p₀)^{⌈d/t⌉/2}` of the ideal Born-rule readout law.

**Scope restriction (non-adaptive circuits):** one fixed non-adaptive circuit; see
`docs/paper-gaps/zhou24_aft_adaptivity.tex` and `docs/paper-gaps/zhou24_aft_frame_model.tex`.
-/

open Finset Matrix
open ComposableFT (tvDist)

namespace AFT

namespace RecordModel

variable {Meas G Det Out ι : Type*} [Fintype Meas] [Fintype G] [DecidableEq G] [Fintype Det]
  [Fintype Out] [Fintype ι] {Meas' Det' Out' : Type*} [Fintype Meas'] [Fintype Det']

/-- **The record model read through `π`** (Zhou et al., arXiv:2406.17653v2, SI Definition
*decoding strategy*, the record of one stage): reference record, frame flips and fault flips are
those of `M` read through `π`; the detectors `det'` and outputs `out'` act on the records read.
The detectors must vanish on every fault-free record of `M` read through `π`. -/
def restrict (M : RecordModel Meas G Det Out ι) (π : Matrix Meas' Meas F2)
    (det' : Matrix Det' Meas' F2) (out' : Matrix Out' Meas' F2)
    (h : ∀ g, det' *ᵥ (π *ᵥ (M.ref + M.frame *ᵥ g)) = 0) : RecordModel Meas' G Det' Out' ι where
  ref := π *ᵥ M.ref
  frame := π * M.frame
  fault := π * M.fault
  det := det'
  out := out'
  det_ref := by simpa using h 0
  det_frame g := by
    have h0 := h 0
    have hg := h g
    rw [mulVec_zero, add_zero] at h0
    rw [mulVec_add, mulVec_add, h0, zero_add] at hg
    rwa [← mulVec_mulVec]

omit [DecidableEq G] [Fintype Det] [Fintype Out] [Fintype Det'] in
/-- The record of the restriction is the record of `M` read through `π`. -/
theorem restrict_record (M : RecordModel Meas G Det Out ι) (π : Matrix Meas' Meas F2)
    (det' : Matrix Det' Meas' F2) (out' : Matrix Out' Meas' F2)
    (h : ∀ g, det' *ᵥ (π *ᵥ (M.ref + M.frame *ᵥ g)) = 0) (g : G → F2) (e : ι → F2) :
    (M.restrict π det' out' h).record g e = π *ᵥ M.record g e := by
  simp only [record, restrict, mulVec_add, mulVec_mulVec]

omit [DecidableEq G] [Fintype Det] in
/-- **A restriction is a truncation** (Zhou et al., arXiv:2406.17653v2, SI Definition *decoding
strategy*): when the outputs read through `π` agree with those of `M` on the first `j` logical
measurements, the restriction is the truncation of `M` at stage `j`. -/
theorem isTruncation_restrict {N : ℕ} (M : RecordModel Meas G Det (Fin N) ι)
    (π : Matrix Meas' Meas F2) (det' : Matrix Det' Meas' F2) (out' : Matrix (Fin N) Meas' F2)
    (h : ∀ g, det' *ᵥ (π *ᵥ (M.ref + M.frame *ᵥ g)) = 0) {j : ℕ}
    (hout : ∀ z, AgreeBelow j (out' *ᵥ (π *ᵥ z)) (M.out *ᵥ z)) :
    M.IsTruncation (M.restrict π det' out' h) π j where
  record g e := (M.restrict_record π det' out' h g e).symm
  out := hout

omit [DecidableEq G] in
/-- The restriction of `M` through the identity, with the same detectors and outputs, has the
same logical faults as `M`. -/
theorem restrict_one_isLogical_iff (M : RecordModel Meas G Det Out ι) [DecidableEq Meas]
    [DecidableEq Out]
    (h : ∀ g, M.det *ᵥ ((1 : Matrix Meas Meas F2) *ᵥ (M.ref + M.frame *ᵥ g)) = 0) (f : ι → F2) :
    (M.restrict 1 M.det M.out h).problem.IsLogical f ↔ M.problem.IsLogical f := by
  rw [problem_isLogical_iff, problem_isLogical_iff]
  simp only [restrict, frameLogical, Matrix.one_mul]

omit [DecidableEq G] in
/-- The restriction of `M` through the identity, with the same detectors, has the adjacency graph
of `M`. -/
theorem restrict_one_adjGraph (M : RecordModel Meas G Det Out ι) [DecidableEq Meas]
    [DecidableEq Out]
    (h : ∀ g, M.det *ᵥ ((1 : Matrix Meas Meas F2) *ᵥ (M.ref + M.frame *ᵥ g)) = 0) :
    (M.restrict 1 M.det M.out h).problem.adjGraph = M.problem.adjGraph := by
  ext i j
  simp only [DistProblem.adjGraph, problem, restrict, Matrix.one_mul]

end RecordModel

namespace FOp

variable {ι Mech : Type*} [Fintype ι] [DecidableEq ι] [Fintype Mech] [DecidableEq Mech]

/-- **The Born-rule law of a function of the record** of a noisy circuit: the fault set `Φ` has
weight `w Φ` and fault configuration `E Φ`, the record `v` has the Born-rule probability
`probR (E Φ) C S v` (`AFT.FOp.born_eq_probR`), and the value is `F v`. -/
noncomputable def bornPushLaw {α : Type*} [DecidableEq α] (C : List (FOp ι Mech))
    (S : Subgroup (Pauli ι)) (w : Finset Mech → ℝ) (E : Finset Mech → Mech → F2)
    (F : (Fin (nMeas C) → F2) → α) (a : α) : ℝ :=
  ∑ Φ, w Φ * ∑ v, probR (E Φ) C S v * if F v = a then 1 else 0

namespace StabLaw

variable {C : List (FOp ι Mech)} {S : Subgroup (Pauli ι)} (L : StabLaw C S)

/-- **The shot law is the Born-rule law.** For the derived record model, the law of a function
`F` of the record over the shots `(g, Φ)` (uniform frame variables, fault set `Φ` of weight
`w Φ`) is the Born-rule law of `F` (Zhou et al., arXiv:2406.17653v2, SI §B, with the Born rule
of `AFT.FOp.born_eq_probR`). -/
theorem fiberWeight_shotWeight_eq_bornPushLaw {Det Out α : Type*} [Fintype Det] [DecidableEq α]
    (det : Matrix Det (Fin (nMeas C)) F2) (hdet : ∀ v, probR 0 C S v ≠ 0 → det *ᵥ v = 0)
    (out : Matrix Out (Fin (nMeas C)) F2) (w : Finset Mech → ℝ) (E : Finset Mech → Mech → F2)
    (F : (Fin (nMeas C) → F2) → α) (a : α) :
    fiberWeight (fun ω => F ((L.recordModel det hdet out).record ω.1 (E ω.2)))
        (RecordModel.shotWeight w) a =
      bornPushLaw C S w E F a := by
  rw [fiberWeight, Finset.sum_filter, bornPushLaw, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun Φ _ => ?_
  have hX := frameLaw_comp (fun g => (L.recordModel det hdet out).record g (E Φ)) F a
  simp_rw [← L.probR_eq_frameLaw_record det hdet out] at hX
  rw [← hX, frameLaw, mul_div_assoc', Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [RecordModel.shotWeight]
  split_ifs <;> ring

/-- **The stage model** (Zhou et al., arXiv:2406.17653v2, SI Definition *decoding strategy*):
the derived record model of the circuit read through `π`, with detectors `det'` that vanish on
every fault-free record of positive probability read through `π`, and outputs `out'`. -/
def stageModel {Det Out Meas' Det' Out' : Type*} [Fintype Det] [Fintype Meas'] [Fintype Det']
    (det : Matrix Det (Fin (nMeas C)) F2) (hdet : ∀ v, probR 0 C S v ≠ 0 → det *ᵥ v = 0)
    (out : Matrix Out (Fin (nMeas C)) F2) (π : Matrix Meas' (Fin (nMeas C)) F2)
    (det' : Matrix Det' Meas' F2) (hdet' : ∀ v, probR 0 C S v ≠ 0 → det' *ᵥ (π *ᵥ v) = 0)
    (out' : Matrix Out' Meas' F2) : RecordModel Meas' (Fin L.k) Det' Out' Mech :=
  (L.recordModel det hdet out).restrict π det' out' fun g => hdet' _ (L.probR_zero_ne_zero g)

open scoped Classical in
/-- **Zhou et al., arXiv:2406.17653v2, SI Theorem 10, composed over the `N + 1` stages, for the
Born-rule distributions of a non-adaptive stabilizer circuit.**

Let `C` be a non-adaptive circuit of Clifford gates, Hermitian Pauli measurements and Pauli faults
started in a stabilizer state, with Born-rule outcome law `L`, detectors `det` that vanish on
every fault-free record of positive probability, and `N` logical outputs `out`. Stage `j` reads
the record through `π j`, has detectors `det' j` with the same property and outputs `out' j` that
agree with `out` on the first `j` logical measurements, and is decoded by a minimum-weight decoder
of its stage model. If every stage problem has the distance property `d ≤ t·|f|` and adjacency
degree at most `48 c r`, and the faults are local stochastic of rate `p < (121/144) p₀`,
`p₀ = (96 e c r)^{-2}`, then for reliable parities `W` (`W i ᵥ* Λ = 0`) the Born-rule law of the
committed readout of the staged decoder (`none` for an abort) is within
`(N + 1) · |faults| / (4 e c r) · (p/p₀)^{⌈d/t⌉/2}` of the Born-rule law of the ideal readout of
the fault-free circuit, in total variation.

**Local fix (exponent):** `⌈d/t⌉/2` in place of the printed `d/(2t)`. -/
theorem tvDist_commit_born_le_zhou {Det : Type*} [Fintype Det] {N r₀ : ℕ}
    (det : Matrix Det (Fin (nMeas C)) F2) (hdet : ∀ v, probR 0 C S v ≠ 0 → det *ᵥ v = 0)
    (out : Matrix (Fin N) (Fin (nMeas C)) F2) (W : Fin r₀ → Fin N → F2)
    (hW : ∀ i, W i ᵥ* (L.recordModel det hdet out).frameLogical = 0)
    {Meas' Det' : ℕ → Type*} [∀ j, Fintype (Meas' j)] [∀ j, Fintype (Det' j)]
    (π : ∀ j, Matrix (Meas' j) (Fin (nMeas C)) F2) (det' : ∀ j, Matrix (Det' j) (Meas' j) F2)
    (hdet' : ∀ j, ∀ v, probR 0 C S v ≠ 0 → det' j *ᵥ (π j *ᵥ v) = 0)
    (out' : ∀ j, Matrix (Fin N) (Meas' j) F2)
    (hout : ∀ j ≤ N, ∀ z, AgreeBelow j (out' j *ᵥ (π j *ᵥ z)) (out *ᵥ z))
    {d t c r : ℕ} (hc : 1 ≤ c) (hr : 1 ≤ r) (hd : 0 < d) (ht : 0 < t)
    (hspread : ∀ j ≤ N, ∀ f : Mech → F2,
      (L.stageModel det hdet out (π j) (det' j) (hdet' j) (out' j)).problem.IsLogical f →
        d ≤ t * hammingNorm f)
    (hdeg : ∀ j ≤ N, ∀ v : Mech,
      ((L.stageModel det hdet out (π j) (det' j) (hdet' j) (out' j)).problem.adjGraph.neighborFinset
        v).card ≤ 48 * c * r)
    (dec : ∀ j, Decoder (L.stageModel det hdet out (π j) (det' j) (hdet' j) (out' j)).problem)
    (hdec : ∀ j ≤ N, (dec j).IsMinWeight)
    {w : Finset Mech → ℝ} {p : ℝ} (hw : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hp : p < (121 / 144 : ℝ) * zhouThreshold c r) :
    tvDist
        (bornPushLaw C S w F2.indicator fun v =>
          committedReadout (L.recordModel det hdet out).frameLogical W fun j =>
            (L.stageModel det hdet out (π j) (det' j) (hdet' j) (out' j)).decodedOut
              (dec j).decode (π j *ᵥ v))
        (bornPushLaw C S w (fun _ => 0) fun v => idealReadout W (out *ᵥ v)) ≤
      (N + 1) * ((Fintype.card Mech : ℝ) / (4 * Real.exp 1 * (c : ℝ) * (r : ℝ)) *
        (p / zhouThreshold c r) ^ ((((d + t - 1) / t : ℕ) : ℝ) / 2)) := by
  set M := L.recordModel det hdet out
  have h := M.tvDist_commit_le_zhou W hW
    (fun j => L.stageModel det hdet out (π j) (det' j) (hdet' j) (out' j)) π
    (fun j hj => M.isTruncation_restrict (π j) (det' j) (out' j) _ (hout j hj))
    hc hr hd ht hspread hdeg dec hdec hw hp0 hp
  have h1 : fiberWeight (fun ω => committedReadout M.frameLogical W
      fun j => RecordModel.stageOut M
        (L.stageModel det hdet out (π j) (det' j) (hdet' j) (out' j)) (π j) (dec j).decode
          ω.1 ω.2) (RecordModel.shotWeight w) =
      bornPushLaw C S w F2.indicator fun v => committedReadout M.frameLogical W fun j =>
        (L.stageModel det hdet out (π j) (det' j) (hdet' j) (out' j)).decodedOut
          (dec j).decode (π j *ᵥ v) := by
    funext a
    exact L.fiberWeight_shotWeight_eq_bornPushLaw det hdet out w F2.indicator
      (fun v => committedReadout M.frameLogical W fun j =>
        (L.stageModel det hdet out (π j) (det' j) (hdet' j) (out' j)).decodedOut
          (dec j).decode (π j *ᵥ v)) a
  have h2 : fiberWeight (fun ω => idealReadout W (M.out *ᵥ (M.ref + M.frame *ᵥ ω.1)))
      (RecordModel.shotWeight w) =
      bornPushLaw C S w (fun _ => 0) fun v => idealReadout W (out *ᵥ v) := by
    funext a
    rw [← L.fiberWeight_shotWeight_eq_bornPushLaw det hdet out w (fun _ => 0)
      (fun v => idealReadout W (out *ᵥ v)) a]
    congr 1
    funext ω
    simp [M, RecordModel.record]
    rfl
  rw [h1, h2] at h
  exact h

section FinalOutputs

variable {Det Out : Type*} [Fintype Det] [Fintype Out] [DecidableEq Out] {N : ℕ}

/-- Reindexing the outputs of the derived record model by an equivalence does not change its
logical faults. -/
theorem recordModel_submatrix_isLogical_iff (det : Matrix Det (Fin (nMeas C)) F2)
    (hdet : ∀ v, probR 0 C S v ≠ 0 → det *ᵥ v = 0) (out : Matrix Out (Fin (nMeas C)) F2)
    (σ : Out ≃ Fin N) (f : Mech → F2) :
    (L.recordModel det hdet (out.submatrix σ.symm id)).problem.IsLogical f ↔
      (L.recordModel det hdet out).problem.IsLogical f := by
  rw [RecordModel.problem_isLogical_iff, RecordModel.problem_isLogical_iff]
  simp only [recordModel, RecordModel.frameLogical]
  refine and_congr Iff.rfl (not_congr (exists_congr fun h => ⟨fun hh => ?_, fun hh => ?_⟩))
  · funext o
    have := congrFun hh (σ o)
    rw [← mulVec_mulVec] at this ⊢
    simpa [mulVec, dotProduct] using this
  · funext i
    have := congrFun hh (σ.symm i)
    rw [← mulVec_mulVec] at this ⊢
    simpa [mulVec, dotProduct] using this

/-- The stage model of the final outputs: the whole record, with the detectors of the circuit
and the outputs reindexed by `σ`. -/
abbrev finalStage (det : Matrix Det (Fin (nMeas C)) F2)
    (hdet : ∀ v, probR 0 C S v ≠ 0 → det *ᵥ v = 0) (out : Matrix Out (Fin (nMeas C)) F2)
    (σ : Out ≃ Fin N) : RecordModel (Fin (nMeas C)) (Fin L.k) Det (Fin N) Mech :=
  L.stageModel det hdet (out.submatrix σ.symm id) 1 det (fun v hv => by simpa using hdet v hv)
    (out.submatrix σ.symm id)

/-- The final stage model has the logical faults of the derived record model. -/
theorem finalStage_isLogical_iff (det : Matrix Det (Fin (nMeas C)) F2)
    (hdet : ∀ v, probR 0 C S v ≠ 0 → det *ᵥ v = 0) (out : Matrix Out (Fin (nMeas C)) F2)
    (σ : Out ≃ Fin N) (f : Mech → F2) :
    (L.finalStage det hdet out σ).problem.IsLogical f ↔
      (L.recordModel det hdet out).problem.IsLogical f :=
  (RecordModel.restrict_one_isLogical_iff _ _ f).trans
    (L.recordModel_submatrix_isLogical_iff det hdet out σ f)

/-- The final stage model has the detector model of the derived record model. -/
theorem finalStage_problem_H (det : Matrix Det (Fin (nMeas C)) F2)
    (hdet : ∀ v, probR 0 C S v ≠ 0 → det *ᵥ v = 0) (out : Matrix Out (Fin (nMeas C)) F2)
    (σ : Out ≃ Fin N) :
    (L.finalStage det hdet out σ).problem.H = (L.recordModel det hdet out).problem.H := by
  simp [stageModel, RecordModel.restrict, RecordModel.problem, recordModel]

/-- The final stage model has the adjacency graph of the derived record model. -/
theorem finalStage_adjGraph (det : Matrix Det (Fin (nMeas C)) F2)
    (hdet : ∀ v, probR 0 C S v ≠ 0 → det *ᵥ v = 0) (out : Matrix Out (Fin (nMeas C)) F2)
    (σ : Out ≃ Fin N) :
    (L.finalStage det hdet out σ).problem.adjGraph =
      (L.recordModel det hdet out).problem.adjGraph := by
  ext i j
  simp only [DistProblem.adjGraph, L.finalStage_problem_H]

/-- A decoder of the derived record model, as a decoder of the final stage model. -/
def finalDecoder (det : Matrix Det (Fin (nMeas C)) F2)
    (hdet : ∀ v, probR 0 C S v ≠ 0 → det *ᵥ v = 0) (out : Matrix Out (Fin (nMeas C)) F2)
    (σ : Out ≃ Fin N) (dec : Decoder (L.recordModel det hdet out).problem) :
    Decoder (L.finalStage det hdet out σ).problem :=
  ⟨dec.decode⟩

/-- A minimum-weight decoder stays minimum-weight on the final stage model. -/
theorem finalDecoder_isMinWeight (det : Matrix Det (Fin (nMeas C)) F2)
    (hdet : ∀ v, probR 0 C S v ≠ 0 → det *ᵥ v = 0) (out : Matrix Out (Fin (nMeas C)) F2)
    (σ : Out ≃ Fin N) {dec : Decoder (L.recordModel det hdet out).problem}
    (hdec : dec.IsMinWeight) : (L.finalDecoder det hdet out σ dec).IsMinWeight := by
  unfold Decoder.IsMinWeight Decoder.IsConsistent
  rw [L.finalStage_problem_H]
  exact hdec

/-- The decoded outputs of the final stage are those of the derived record model, reindexed. -/
theorem finalStage_decodedOut (det : Matrix Det (Fin (nMeas C)) F2)
    (hdet : ∀ v, probR 0 C S v ≠ 0 → det *ᵥ v = 0) (out : Matrix Out (Fin (nMeas C)) F2)
    (σ : Out ≃ Fin N) (dec : Decoder (L.recordModel det hdet out).problem)
    (v : Fin (nMeas C) → F2) :
    (L.finalStage det hdet out σ).decodedOut (L.finalDecoder det hdet out σ dec).decode
        ((1 : Matrix _ _ F2) *ᵥ v) =
      fun i => (L.recordModel det hdet out).decodedOut dec.decode v (σ.symm i) := by
  funext i
  simp [RecordModel.decodedOut, stageModel, RecordModel.restrict, recordModel, finalDecoder]
  rfl

open scoped Classical in
/-- **Zhou et al., arXiv:2406.17653v2, SI Theorem 10, staged form, for a non-adaptive
stabilizer circuit whose logical measurements all lie in its last round.** Every stage then reads
the whole record (the truncation at stage `j ≥ 1` is the whole circuit), with the detectors `det`
and a minimum-weight decoder of the derived record model. With the outputs numbered by
`σ : Out ≃ Fin N`, the distance property `d ≤ t·|f|` and adjacency degree at most `48 c r` for the
derived record model, local stochastic noise of rate `p < (121/144) p₀`, `p₀ = (96 e c r)^{-2}`,
and reliable parities `W` (`(W i ∘ σ) ᵥ* Λ = 0`), the Born-rule law of the committed readout
(`none` for an abort) is within `(N + 1) · |faults| / (4 e c r) · (p/p₀)^{⌈d/t⌉/2}` of the
Born-rule law of the ideal readout, in total variation.

**Local fix (exponent):** `⌈d/t⌉/2` in place of the printed `d/(2t)`. -/
theorem tvDist_commit_born_le_zhou_final {r₀ : ℕ} (det : Matrix Det (Fin (nMeas C)) F2)
    (hdet : ∀ v, probR 0 C S v ≠ 0 → det *ᵥ v = 0) (out : Matrix Out (Fin (nMeas C)) F2)
    (σ : Out ≃ Fin N) (W : Fin r₀ → Fin N → F2)
    (hW : ∀ i, (fun o => W i (σ o)) ᵥ* (L.recordModel det hdet out).frameLogical = 0)
    {d t c r : ℕ} (hc : 1 ≤ c) (hr : 1 ≤ r) (hd : 0 < d) (ht : 0 < t)
    (hspread : ∀ f : Mech → F2, (L.recordModel det hdet out).problem.IsLogical f →
      d ≤ t * hammingNorm f)
    (hdeg : ∀ v : Mech,
      ((L.recordModel det hdet out).problem.adjGraph.neighborFinset v).card ≤ 48 * c * r)
    {dec : Decoder (L.recordModel det hdet out).problem} (hdec : dec.IsMinWeight)
    {w : Finset Mech → ℝ} {p : ℝ} (hw : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hp : p < (121 / 144 : ℝ) * zhouThreshold c r) :
    tvDist
        (bornPushLaw C S w F2.indicator fun v =>
          committedReadout ((L.recordModel det hdet out).frameLogical.submatrix σ.symm id) W
            fun _ i => (L.recordModel det hdet out).decodedOut dec.decode v (σ.symm i))
        (bornPushLaw C S w (fun _ => 0) fun v => idealReadout W fun i => (out *ᵥ v) (σ.symm i)) ≤
      (N + 1) * ((Fintype.card Mech : ℝ) / (4 * Real.exp 1 * (c : ℝ) * (r : ℝ)) *
        (p / zhouThreshold c r) ^ ((((d + t - 1) / t : ℕ) : ℝ) / 2)) := by
  have hΛ : (L.recordModel det hdet (out.submatrix σ.symm id)).frameLogical =
      (L.recordModel det hdet out).frameLogical.submatrix σ.symm id := by
    ext i k
    simp [RecordModel.frameLogical, recordModel, Matrix.mul_apply]
  have hW' : ∀ i, W i ᵥ* (L.recordModel det hdet (out.submatrix σ.symm id)).frameLogical = 0 := by
    intro i
    rw [hΛ]
    funext k
    have := congrFun (hW i) k
    simp only [vecMul, dotProduct, submatrix_apply, id, Pi.zero_apply] at this ⊢
    rw [← this, ← σ.symm.sum_comp]
    simp
  have h := L.tvDist_commit_born_le_zhou det hdet (out.submatrix σ.symm id) W hW'
    (fun _ => 1) (fun _ => det) (fun _ v hv => by simpa using hdet v hv)
    (fun _ => out.submatrix σ.symm id) (fun _ _ z i _ => by simp) hc hr hd ht
    (fun _ _ f hf => hspread f ((L.finalStage_isLogical_iff det hdet out σ f).1 hf))
    (fun _ _ v => by
      have hg := L.finalStage_adjGraph det hdet out σ
      have he : (L.finalStage det hdet out σ).problem.adjGraph.neighborFinset v =
          (L.recordModel det hdet out).problem.adjGraph.neighborFinset v := by
        ext x
        simp only [SimpleGraph.mem_neighborFinset, hg]
      exact he ▸ hdeg v)
    (fun _ => L.finalDecoder det hdet out σ dec)
    (fun _ _ => L.finalDecoder_isMinWeight det hdet out σ hdec) hw hp0 hp
  simp only [L.finalStage_decodedOut det hdet out σ dec, hΛ] at h
  convert h using 3
  funext v
  rfl

end FinalOutputs

end StabLaw

end FOp

end AFT
