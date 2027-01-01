/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AlgorithmicFT.Adaptive.MidCircuit
import FTQCLean.FT.AlgorithmicFT.Adaptive.BranchStages

/-!
# Adaptive circuits with mid-circuit transversal measurements: the staged decoder

Zhou et al., arXiv:2406.17653v2, SI Theorem 10 with feed-forward, SI Definition *decoding
strategy*, SI Lemma *transversal* and Lemma *trivial_action*. A schedule of blocks with
preparation and measurement times (`AFT.MidSchedule`, `FT/AlgorithmicFT/Adaptive/MidCircuit.lean`)
is run with layers chosen adaptively: the layer at time `n` is a function of the logical outcomes of
the blocks measured before `n` (`AFT.MidSchedule.MidProgram`). The `N` logical outcomes are listed
in the order of their measurement times.

## The construction

* The record model of the circuit at stage `τ` (`AFT.MidSchedule.recordModelAt`) is the
  truncation of the record model of the whole circuit by the diagonal matrix that keeps the
  syndrome rounds up to `τ` and the transversal measurements up to `τ`
  (`AFT.MidSchedule.truncMat`, `AFT.MidSchedule.faultFunAt_eq_keep`).
* The record model at stage `τ` depends on the layers up to time `τ` only
  (`AFT.MidSchedule.recordModelAt_congr`).
* Stage `j` of the decoder decodes the record model at the measurement time of outcome `j - 1`;
  its model is therefore determined by the outcomes before `j - 1`, and the staged record models
  of the branches form an `AFT.StagedBranches` (`AFT.MidSchedule.MidProgram.stagedBranches`).

## Main results

* `AFT.MidSchedule.MidProgram.tvDist_le`: **SI Theorem 10 with feed-forward for adaptive
  circuits with mid-circuit measurements and fresh blocks**: if the code has distance `d` for the
  measured logical representatives, these are linearly independent, the checks have row weight
  `r` and column weight `c`, and the layers row and column weight `a`, then under local
  stochastic noise of rate `p < 121/144 · p₀(c', r')` with `(r + a) · max c (a + 1) ≤ 48 c' r'`,
  the committed law is within `N · |faults| / (4 e c' r') · (p/p₀)^{d/2}` of the ideal law.

**Scope restriction (frame model, noise model):** the outcome law of each branch is the affine
record model of the transversal sector of the circuit (`FT/AlgorithmicFT/Adaptive/MidCircuit.lean`):
one sector of Pauli errors propagated by the layers, with every block a code block of the same code.
See `docs/paper-gaps/zhou24_aft_frame_model.tex` and `docs/paper-gaps/zhou24_aft_adaptivity.tex`.
-/

open Finset Matrix
open ComposableFT (tvDist)

namespace AFT

namespace RecordModel

variable {Meas G Det Out ι : Type*} [Fintype Meas] [Fintype G] [DecidableEq G] [Fintype Det]
  [Fintype Out] [DecidableEq Out] [Fintype ι] {N : ℕ}

/-- The record model with the outputs `sel i`, `i < N`, listed in the order of the stages.
(2406.17653 SI Definition *decoding strategy*: the logical measurements in order) -/
def selectOut (M : RecordModel Meas G Det Out ι) (sel : Fin N → Out) :
    RecordModel Meas G Det (Fin N) ι where
  ref := M.ref
  frame := M.frame
  fault := M.fault
  det := M.det
  out := M.out.submatrix sel id
  det_ref := M.det_ref
  det_frame := M.det_frame

omit [DecidableEq G] in
/-- A logical fault configuration for some of the outputs is logical for all of them.
(2406.17653 SI Lemma *logical_error_weight*) -/
theorem isLogical_of_selectOut (M : RecordModel Meas G Det Out ι) (sel : Fin N → Out)
    {f : ι → F2} (hf : (M.selectOut sel).problem.IsLogical f) : M.problem.IsLogical f := by
  rw [problem_isLogical_iff] at hf ⊢
  refine ⟨hf.1, fun ⟨h, hh⟩ => hf.2 ⟨h, ?_⟩⟩
  funext i
  exact congrFun hh (sel i)

end RecordModel

namespace MidSchedule

variable {β ι κ Lg : Type*} [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] (S : MidSchedule β ι κ Lg)

/-! ### Truncation of the record at a stage -/

/-- The record entries kept at stage `τ`: the syndrome rounds up to `τ` and the transversal
measurements up to `τ`. (2406.17653 SI Definition *decoding strategy*) -/
def KeepAt (τ : ℕ) : S.Meas → Prop
  | .inl p => (p.1 : ℕ) ≤ τ
  | .inr p => S.death p.1 ≤ τ

instance (τ : ℕ) : DecidablePred (S.KeepAt τ) := fun μ => by
  rcases μ with p | p <;> unfold KeepAt <;> infer_instance

/-- The diagonal matrix that keeps the record of stage `τ`. (2406.17653 SI Definition *decoding
strategy*) -/
def truncMat (τ : ℕ) : Matrix S.Meas S.Meas F2 :=
  Matrix.diagonal fun μ => if S.KeepAt τ μ then 1 else 0

theorem truncMat_mulVec (τ : ℕ) (z : S.Meas → F2) (μ : S.Meas) :
    (S.truncMat τ *ᵥ z) μ = if S.KeepAt τ μ then z μ else 0 := by
  simp only [truncMat, mulVec_diagonal, ite_mul, one_mul, zero_mul]

variable (lay : Fin S.T → Matrix β β F2)

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- **The record of stage `τ` is the kept part of the record of the whole circuit.**
(2406.17653 SI Definition *decoding strategy*) -/
theorem faultFunAt_eq_keep (τ : ℕ) (f : S.Mech → F2) (μ : S.Meas) :
    S.faultFunAt lay τ f μ = if S.KeepAt τ μ then S.faultFunAt lay S.T f μ else 0 := by
  rcases μ with p | p
  · have := p.1.isLt
    simp only [faultFunAt, Sum.elim_inl, KeepAt]
    split_ifs <;> first | rfl | omega
  · have := S.death_le p.1
    simp only [faultFunAt, Sum.elim_inr, KeepAt]
    split_ifs <;> rfl

variable {S lay}

/-- The record of a shot at stage `τ`. (2406.17653 SI §B) -/
theorem record_recordModelAt (hL : S.IsLive lay) (τ : ℕ) (g : S.Frame → F2) (e : S.Mech → F2) :
    (S.recordModelAt lay hL τ).record g e = S.faultFunAt lay τ (S.frameEmbed g + e) := by
  simp only [RecordModel.record, recordModelAt, zero_add, LinearMap.toMatrix'_mulVec,
    LinearMap.comp_apply]
  rw [← map_add]
  rfl

variable (S) in
/-- The outputs measured by stage `τ` are read off the kept record. (2406.17653 SI §B) -/
theorem outLinAt_truncMat (τ : ℕ) (z : S.Meas → F2) {o : β × Lg} (ho : S.death o.1 ≤ τ) :
    S.outLinAt τ (S.truncMat τ *ᵥ z) o = S.outLinAt S.T z o := by
  simp only [outLinAt, LinearMap.coe_mk, AddHom.coe_mk, truncMat_mulVec]
  by_cases hm : S.measBlk o.1 = true
  · rw [ite_eq_left ⟨hm, ho⟩, ite_eq_left ⟨hm, S.death_le _⟩]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [ite_eq_left (show S.KeepAt τ (.inr (o.1, q)) from ho)]
  · rw [ite_eq_right (fun h => hm h.1), ite_eq_right (fun h => hm h.1)]

/-! ### The record model at stage `τ` depends on the layers up to `τ` -/

variable {lay' : Fin S.T → Matrix β β F2}

omit [Fintype β] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem sectorLay_congr {τ : ℕ} (hlay : ∀ n : Fin S.T, (n : ℕ) ≤ τ → lay n = lay' n) {n : ℕ}
    (hn : n ≤ τ) : (S.sector lay).lay n = (S.sector lay').lay n := by
  simp only [SectorCircuit.lay]
  split_ifs with h
  · exact hlay ⟨n, h⟩ hn
  · rfl

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem xErr_congr {τ : ℕ} (hlay : ∀ n : Fin S.T, (n : ℕ) ≤ τ → lay n = lay' n)
    (f : S.Mech → F2) : ∀ n ≤ τ + 1, (S.sector lay).xErr f n = (S.sector lay').xErr f n
  | 0, _ => rfl
  | n + 1, hn => by
    simp only [SectorCircuit.xErr]
    rw [xErr_congr hlay f n (by omega), sectorLay_congr hlay (by omega)]
    rfl

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem faultFunAt_congr {τ : ℕ} (hlay : ∀ n : Fin S.T, (n : ℕ) ≤ τ → lay n = lay' n) :
    S.faultFunAt lay τ = S.faultFunAt lay' τ := by
  funext f μ
  rcases μ with p | p
  · simp only [faultFunAt, Sum.elim_inl]
    split_ifs with h
    · rw [xErr_congr hlay _ p.1 (by omega)]
      rfl
    · rfl
  · simp only [faultFunAt, Sum.elim_inr]
    split_ifs with h
    · rw [xErr_congr hlay _ (S.death p.1 + 1) (by omega)]
    · rfl

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem detFunAt_congr {τ : ℕ} (hlay : ∀ n : Fin S.T, (n : ℕ) ≤ τ → lay n = lay' n) :
    S.detFunAt lay τ = S.detFunAt lay' τ := by
  funext z d
  simp only [detFunAt]
  split_ifs with ha h0
  · rfl
  · rw [sectorLay_congr hlay (by have := ha.2.2.2.2; omega)]
  · rfl

/-- **The record model at stage `τ` depends only on the layers up to time `τ`.**
(2406.17653 SI Theorem 10 with feed-forward: the circuit up to time `τ`) -/
theorem recordModelAt_congr (hL : S.IsLive lay) (hL' : S.IsLive lay') {τ : ℕ}
    (hlay : ∀ n : Fin S.T, (n : ℕ) ≤ τ → lay n = lay' n) :
    S.recordModelAt lay hL τ = S.recordModelAt lay' hL' τ := by
  have h1 : S.faultLinAt lay τ = S.faultLinAt lay' τ :=
    LinearMap.ext fun f => congrFun (faultFunAt_congr hlay) f
  have h2 : S.detLinAt lay τ = S.detLinAt lay' τ :=
    LinearMap.ext fun z => congrFun (detFunAt_congr hlay) z
  simp only [recordModelAt, h1, h2]

/-! ### Adaptive programs -/

/-- **An adaptive program on a schedule of blocks** (Zhou et al., arXiv:2406.17653v2, SI
Theorem 10 with feed-forward): the `N` logical outcomes `sel i` (a measured block and a logical
representative), listed in the order of their measurement times, and for every outcome sequence
`h` the layers `lay h`, alive on the lifetimes of the blocks. The layer at time `n` is determined
by the outcomes measured before `n`. -/
structure MidProgram (S : MidSchedule β ι κ Lg) (N : ℕ) where
  /-- The logical outcomes: a block and a logical representative. -/
  sel : Fin N → β × Lg
  /-- The outcomes are listed in the order of their measurement times. -/
  death_mono : Monotone fun i => S.death (sel i).1
  /-- The layers of the circuit of branch `h`. -/
  lay : (Fin N → F2) → Fin S.T → Matrix β β F2
  /-- The layers act on live blocks only. -/
  live : ∀ h, S.IsLive (lay h)
  /-- The layer at time `n` is determined by the outcomes measured before `n`. -/
  causal : ∀ h h' (n : Fin S.T), (∀ i, S.death (sel i).1 < n → h i = h' i) → lay h n = lay h' n

namespace MidProgram

variable {N : ℕ} (P : MidProgram S N)

/-- The time of stage `j`: the measurement time of outcome `j - 1`. (2406.17653 SI Definition
*decoding strategy*) -/
def horizon (j : ℕ) : ℕ :=
  if h : 0 < j ∧ j - 1 < N then S.death (P.sel ⟨j - 1, h.2⟩).1 else if j = 0 then 0 else S.T

omit [Fintype β] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem death_le_horizon {j : ℕ} (hj : j ≤ N) (i : Fin N) (hi : i.val < j) :
    S.death (P.sel i).1 ≤ P.horizon j := by
  have h : 0 < j ∧ j - 1 < N := ⟨by omega, by omega⟩
  rw [horizon, dite_eq_left_of_eq_true (eq_true h)]
  exact P.death_mono (show i ≤ ⟨j - 1, h.2⟩ from Fin.mk_le_mk.2 (by omega))

/-- **The staged record models of the branches of the program** (Zhou et al.,
arXiv:2406.17653v2, SI Theorem 10 with feed-forward and SI Definition *decoding strategy*). -/
def stagedBranches : StagedBranches S.Meas S.Frame S.Det S.Mech N where
  M h := (S.recordModelAt (P.lay h) (P.live h) S.T).selectOut P.sel
  Ms j h := (S.recordModelAt (P.lay h) (P.live h) (P.horizon j)).selectOut P.sel
  π j := S.truncMat (P.horizon j)
  trunc h j hj :=
    { record := fun g e => by
        change S.truncMat _ *ᵥ (S.recordModelAt _ (P.live h) S.T).record g e =
          (S.recordModelAt _ (P.live h) _).record g e
        rw [record_recordModelAt, record_recordModelAt]
        funext μ
        rw [truncMat_mulVec, faultFunAt_eq_keep _ _ (P.horizon j)]
      out := fun z i hi => by
        change (LinearMap.toMatrix' (S.outLinAt _) *ᵥ _) (P.sel i) =
          (LinearMap.toMatrix' (S.outLinAt S.T) *ᵥ z) (P.sel i)
        rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
        exact S.outLinAt_truncMat _ z (P.death_le_horizon hj i hi) }
  causal j h h' hp := by
    have hlay : ∀ n : Fin S.T, (n : ℕ) ≤ P.horizon j → P.lay h n = P.lay h' n := by
      intro n hn
      refine P.causal h h' n fun i hi => hp i ?_
      by_contra hij
      push Not at hij
      simp only [horizon] at hn
      split_ifs at hn with h1 h2
      · have := P.death_mono (show (⟨j - 1, h1.2⟩ : Fin N) ≤ i from Fin.mk_le_mk.2 hij)
        simp only at this
        omega
      · omega
      · have := i.isLt
        omega
    rw [S.recordModelAt_congr (P.live h) (P.live h') hlay]

/-- The adjacency of the decoding graph of a stage of a branch is decidable. -/
instance (j : ℕ) (h : Fin N → F2) :
    DecidableRel (P.stagedBranches.Ms j h).problem.adjGraph.Adj :=
  DistProblem.instDecidableRelAdjGraph _

variable {P} [Finite Lg]

/-- **The distance property of every stage of every branch** (Zhou et al., arXiv:2406.17653v2,
SI Lemma *transversal* with `t = 1` and Lemma *trivial_action*). -/
theorem spread {d : ℕ}
    (hdist : ∀ x : ι → F2, S.check *ᵥ x = 0 → ∀ ℓ, S.logical ℓ ⬝ᵥ x ≠ 0 → d ≤ hammingNorm x)
    (hind : LinearIndependent F2 fun ℓ => S.logical ℓ) (j : ℕ) (h : Fin N → F2)
    (f : S.Mech → F2) (hf : (P.stagedBranches.Ms j h).problem.IsLogical f) :
    d ≤ 1 * hammingNorm f := by
  have := Fintype.ofFinite Lg
  classical
  exact dist_spread_at (P.live h) _ hdist hind f (RecordModel.isLogical_of_selectOut _ _ hf)

/-- **The degree of every stage of every branch** (Zhou et al., arXiv:2406.17653v2, SI Lemma
*decoding_graph_degree*). -/
theorem degree {r c a : ℕ} (ha : 1 ≤ a) (hrow : S.check.RowWeightLe r)
    (hcol : S.check.ColWeightLe c) (hlr : ∀ h n, (P.lay h n).RowWeightLe a)
    (hlc : ∀ h n, (P.lay h n).ColWeightLe a) (j : ℕ) (h : Fin N → F2) (μ : S.Mech) :
    ((P.stagedBranches.Ms j h).problem.adjGraph.neighborFinset μ).card ≤
      (r + a) * max c (a + 1) := by
  have := Fintype.ofFinite Lg
  classical
  have := (P.stagedBranches.Ms j h).problem.degree_adjGraph_le
    (hammingNorm_row_le_at (P.live h) (P.horizon j) ha hrow (hlr h))
    (hammingNorm_col_le_at (P.live h) (P.horizon j) ha hcol (hlc h)) μ
  simpa [show r + 1 + a - 1 = r + a by omega] using this

/-- **SI Theorem 10 with feed-forward for adaptive circuits with mid-circuit measurements and
fresh blocks** (Zhou et al., arXiv:2406.17653v2, SI Theorem 10 with SI Definition *decoding
strategy*, SI Lemma *transversal* with `t = 1`, Lemma *trivial_action* and Lemma
*decoding_graph_degree*): for a code of distance `d` for the measured logical representatives,
linearly independent, with checks of row weight `r` and column weight `c` and layers of row and
column weight `a`, under local stochastic noise of rate `p < 121/144 · p₀(c', r')` with
`(r + a) · max c (a + 1) ≤ 48 c' r'`, the law of the outcomes committed by the staged decoder of
the adaptive circuit is within `N · |faults| / (4 e c' r') · (p/p₀)^{d/2}` of the ideal law in
total variation. -/
theorem tvDist_le {d r c a c' r' : ℕ} (hd : 0 < d)
    (hdist : ∀ x : ι → F2, S.check *ᵥ x = 0 → ∀ ℓ, S.logical ℓ ⬝ᵥ x ≠ 0 → d ≤ hammingNorm x)
    (hind : LinearIndependent F2 fun ℓ => S.logical ℓ) (ha : 1 ≤ a)
    (hrow : S.check.RowWeightLe r) (hcol : S.check.ColWeightLe c)
    (hlr : ∀ h n, (P.lay h n).RowWeightLe a) (hlc : ∀ h n, (P.lay h n).ColWeightLe a)
    (hc' : 1 ≤ c') (hr' : 1 ≤ r') (hdeg : (r + a) * max c (a + 1) ≤ 48 * c' * r')
    {w : Finset S.Mech → ℝ} {p : ℝ} (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p)
    (hp : p < (121 / 144 : ℝ) * zhouThreshold c' r') :
    tvDist (P.stagedBranches.branchRuns.noisyLaw w) P.stagedBranches.branchRuns.idealLaw ≤
      N * ((Fintype.card S.Mech : ℝ) / (4 * Real.exp 1 * (c' : ℝ) * (r' : ℝ)) *
        (p / zhouThreshold c' r') ^ ((d : ℝ) / 2)) := by
  have := P.stagedBranches.tvDist_le_zhou hc' hr' hd one_pos (spread hdist hind)
    (fun j h μ => (degree ha hrow hcol hlr hlc j h μ).trans hdeg) hw hp0 hp
  simpa using this

end MidProgram

end MidSchedule

end AFT
