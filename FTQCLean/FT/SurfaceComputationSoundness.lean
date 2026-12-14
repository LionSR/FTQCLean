/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceInjectionSoundness
import FTQCLean.Codes.Quantum.DistillationHilbert

/-!
# Semantic soundness of surface-code computations and factories

`SurfaceComputation.surface_threshold` (§17.3.5) bounds the failure probability of a
`SurfaceComputation.Computation` and of the magic states of `SurfaceComputation.IsFactorySlot`
factories, given two deterministic soundness statements as data:

* `Computation.sound`: a run on which no gadget fails and every magic state is good gives the
  right answer;
* `IsFactorySlot.step`'s `round`: a distillation round whose Clifford gadgets do not fail acts as
  the ideal round `Distillation.combine`.

This file derives both from Hilbert-space statements: the outgoing-state laws of the gadgets
composed as operators, and the Hilbert-space analysis of 15-to-1 distillation.

## Gadgets composed as operators

A `SurfaceComputation.Step` is a gadget acting on a register `V` with a code space `S`: on run
`ω` it applies the operator `op ω`; `ideal ω` is the ideal logical operation selected by the
classical record of the run (e.g. the projector onto the decoded outcome of a merge). Its **law**
says that on every run on which it does not fail (and its prerequisite holds, e.g. the magic state
it consumes is good) it acts on `S` as a scalar multiple of `ideal ω`, and `ideal ω` maps `S` into
itself.

* `SurfaceComputation.Step.run_law`: a sequence of steps none of which fails acts on `S` as a
  scalar multiple of the composite ideal operation.
* `SurfaceComputation.Computation.ofSteps`: a `Computation` whose `wrong` event is semantic — the
  operator applied by the run is not, on the code space, a scalar multiple of the ideal operation
  selected by its record — and whose `sound` field is **proved** by `run_law`.
* `SurfaceComputation.steps_threshold`: `surface_threshold` for such computations: the
  probability that the run does not implement the ideal operation is at most `ε`.
* `SurfaceComputation.Step.prob_runWrong_le`: when the failure of each step is covered by a
  witnessed event or a residual event `R` without a witness, the run is wrong with probability at
  most `G β + nT u + Prob(R)`: the unwitnessed part of a failure appears as an explicit term.

## Memory and merge sequences on two surface-code patches

On the two `surfaceCode m` patches of the `LatticeSurgery.Seam` modules:

* `SurfaceComputation.memoryStep`: `X` errors `e ω` followed by the ideal decoder (inherited
  syndrome measurement and minimum-weight correction); ideal operation the identity; it fails
  when the decoder does not correct `e ω` (`SurfaceComputation.Corrects`).
  `SurfaceComputation.witnessed_memoryStep`: when `e ω` sits on the faulty qubits of the run
  (code-capacity noise), this failure has a cluster witness: the code-capacity decoding problem
  `SurfaceComputation.capProblem` has distance `m + 1` (`cap_distGE`), degree `≤ 6`
  (`cap_degree_le`) and the ideal decoder is minimum weight (`capDecoder_isMinWeight`).
* `SurfaceComputation.mergeStep`: the noisy `Z̄ Z̄` merge-and-split of
  `LatticeSurgery.Seam.Time.finished` with `T + 1` noisy rounds, followed by the ideal decoder;
  ideal operation the Lüders projector for the **decoded** outcome; it fails when some
  attainable seam word is decoded with the wrong parity (the cluster-witnessed event
  `Detector.Bad`, `SurfaceComputation.witnessed_mergeZZ`) or the decoder does not correct the
  outgoing frame. The law is `LatticeSurgery.Seam.Time.good_branch` composed with the decoder.
* `SurfaceComputation.seam_sequence_law`: for any interleaving of memory and merge steps none of
  which fails, every branch of the whole sequence, on every encoded input, is a scalar times the
  product of the ideal projectors for the decoded outcomes.

## Distillation rounds

* `SurfaceComputation.hilbertRound`: the outcome of a 15-to-1 round read off from the
  Hilbert-space output of its Kraus operators on the input `Z^{badVec o} |T⟩^{⊗ 15}` (good inputs
  `|T⟩`, bad inputs `Z|T⟩`, the twirled input model `Distillation.piKronecker_twirlT_eq_sum`):
  rejected
  if every branch vanishes, good if every branch is a multiple of `|T⟩`, bad otherwise.
* `SurfaceComputation.hilbertRound_protocol132`: for the Kraus operators of Protocol 13.2
  (`DistillationHilbert.protocol132Kraus`) this is **exactly** `Distillation.combine QRM15`.
* `SurfaceComputation.IsFactorySlot.stepHilbert`: the constructor of level-`k + 1` factory
  slots in which `round` is replaced by a Hilbert-space law: when its Clifford gadgets do not
  fail, the noisy round is a nonzero multiple of the Protocol 13.2 circuit, and the candidate is
  the outcome read off from its output.

## What remains

The cluster witness of the outgoing-frame part of `mergeStep`'s failure (the frame is decided by
the syndrome history after the split, which the `Seam` modules do not model; the decoder here
reads only the final syndrome, so its failure is not a bounded-degree cluster event) and of
`memoryStep`'s failure under phenomenological (noisy-measurement) noise; the identification of
the Protocol 13.2 circuit with a sequence of lattice-surgery steps (its register is not square,
so it is taken as the law of `stepHilbert`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.3.5, §17.3.3–§17.3.4, §13.5.1 (Protocol 13.2) and Theorem 10.4.
-/

open Finset Matrix

namespace SurfaceComputation

/-! ### Gadgets composed as operators -/

section Steps

variable {Ω V : Type*} [Fintype V] [DecidableEq V]

/-- **A gadget with an outgoing-state law** on the register `V` with code space `S`. -/
structure Step (Ω V : Type*) [Fintype V] [DecidableEq V] (S : Submodule ℂ (V → ℂ)) where
  /-- The operator applied on run `ω` (a Kraus operator selected by the outcomes of the run). -/
  op : Ω → Matrix V V ℂ
  /-- The ideal logical operation selected by the classical record of run `ω`. -/
  ideal : Ω → Matrix V V ℂ
  /-- The failure event of the gadget. -/
  fails : Ω → Prop
  /-- A prerequisite of the gadget, e.g. that the magic state it consumes is good. -/
  needs : Ω → Prop
  /-- **The law**: if the gadget does not fail and its prerequisite holds, it acts on the code
  space as a scalar multiple of its ideal operation. -/
  law : ∀ ω, ¬ fails ω → needs ω → ∃ κ : ℂ, ∀ ψ ∈ S, op ω *ᵥ ψ = κ • (ideal ω *ᵥ ψ)
  /-- The ideal operation maps the code space into itself. -/
  maps : ∀ ω, ∀ ψ ∈ S, ideal ω *ᵥ ψ ∈ S

variable {S : Submodule ℂ (V → ℂ)}

namespace Step

/-- The operator applied by a sequence of steps, the head of the list first. -/
def runOp : List (Step Ω V S) → Ω → Matrix V V ℂ
  | [], _ => 1
  | g :: l, ω => runOp l ω * g.op ω

/-- The composite ideal operation, the head of the list first. -/
def runIdeal : List (Step Ω V S) → Ω → Matrix V V ℂ
  | [], _ => 1
  | g :: l, ω => runIdeal l ω * g.ideal ω

theorem runIdeal_maps : ∀ (l : List (Step Ω V S)) (ω : Ω), ∀ ψ ∈ S, runIdeal l ω *ᵥ ψ ∈ S
  | [], _, ψ, hψ => by simpa [runIdeal] using hψ
  | g :: l, ω, ψ, hψ => by
    rw [runIdeal, ← Matrix.mulVec_mulVec]
    exact runIdeal_maps l ω _ (g.maps ω ψ hψ)

/-- **Composition of outgoing-state laws.** If no step of the sequence fails and every
prerequisite holds, the sequence acts on the code space as a scalar multiple of the composite
ideal operation. -/
theorem run_law : ∀ (l : List (Step Ω V S)) (ω : Ω), (∀ g ∈ l, ¬ g.fails ω ∧ g.needs ω) →
    ∃ κ : ℂ, ∀ ψ ∈ S, runOp l ω *ᵥ ψ = κ • (runIdeal l ω *ᵥ ψ)
  | [], _, _ => ⟨1, fun ψ _ => by simp [runOp, runIdeal]⟩
  | g :: l, ω, h => by
    obtain ⟨κ₁, h₁⟩ := g.law ω (h g List.mem_cons_self).1 (h g List.mem_cons_self).2
    obtain ⟨κ₂, h₂⟩ := run_law l ω fun g' hg' => h g' (List.mem_cons_of_mem _ hg')
    refine ⟨κ₁ * κ₂, fun ψ hψ => ?_⟩
    rw [runOp, runIdeal, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h₁ ψ hψ,
      Matrix.mulVec_smul, h₂ _ (g.maps ω ψ hψ), smul_smul]

end Step

/-- **A wrong run**: the operator applied by the sequence is not, on the code space, a scalar
multiple of the ideal operation selected by the record of the run. -/
def RunWrong (l : List (Step Ω V S)) (ω : Ω) : Prop :=
  ¬ ∃ κ : ℂ, ∀ ψ ∈ S, Step.runOp l ω *ᵥ ψ = κ • (Step.runIdeal l ω *ᵥ ψ)

variable {Loc : Type*}

/-- **A computation built from gadgets with outgoing-state laws.** Its gadgets are the steps of
`l`, its magic slots deliver the states the steps need, and its `wrong` event is `RunWrong l`.
The soundness field of `Computation` is a theorem here: by `Step.run_law`, a run on which no step
fails and every slot is good implements the ideal operation. -/
def Computation.ofSteps (l : List (Step Ω V S)) (region : Fin l.length → Finset Loc) (nT : ℕ)
    (slotRegion : Fin nT → Finset Loc) (slot : Fin nT → Ω → Distillation.Outcome)
    (hneeds : ∀ g ∈ l, ∀ ω, (∀ j, slot j ω = .good) → g.needs ω) : Computation Loc Ω where
  G := l.length
  region := region
  fails i := (l.get i).fails
  nT := nT
  slotRegion := slotRegion
  slot := slot
  wrong := RunWrong l
  sound ω hw := by
    by_contra hno
    push Not at hno
    obtain ⟨hg, hs⟩ := hno
    apply hw
    refine Step.run_law l ω fun g hgl => ⟨?_, hneeds g hgl ω hs⟩
    obtain ⟨i, rfl⟩ := List.get_of_mem hgl
    exact hg i

open scoped Classical in
/-- **The threshold theorem for computations built from gadget laws.** Under the hypotheses of
`surface_threshold`, for every computation assembled from steps with outgoing-state laws whose
failure events are witnessed with the uniform bound and whose magic states come from level-`r`
factories, the probability that the run does **not** implement the ideal operation selected by
its record is at most `ε`. -/
theorem steps_threshold {Δ : ℕ} (hΔ : 1 ≤ Δ) {c cG cR ε₀ p : ℝ} (hc : 0 ≤ c) (hcG : 0 ≤ cG)
    (hcR : 0 ≤ cR) (hp : 0 < p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) (hε₀ : 0 < ε₀)
    (hq : 4 * 14865 * ε₀ ^ 2 < 1) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ d r : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ a * Real.log (N / ε) + b ∧
        (3 : ℝ) ^ r ≤ a * Real.log (N / ε) + b ∧
        ∀ {Loc Ω V : Type} [Fintype Loc] [DecidableEq Loc] [Fintype Ω] [Fintype V]
          [DecidableEq V] {S : Submodule ℂ (V → ℂ)} (path : Ω → Finset Loc) (μ : Ω → ℝ),
          (∀ ω, 0 ≤ μ ω) → IsLocalStochastic (pathLaw path μ) (fun _ => p) →
          ∀ (l : List (Step Ω V S)) (region : Fin l.length → Finset Loc) (nT : ℕ)
            (slotRegion : Fin nT → Finset Loc) (slot : Fin nT → Ω → Distillation.Outcome),
          (∀ g ∈ l, ∀ ω, (∀ j, slot j ω = .good) → g.needs ω) →
          (l.length : ℝ) ≤ cG * N → nT ≤ N →
          (∀ i, Witnessed path (fun _ => p) (region i) (l.get i).fails (uniformBound c Δ p d)) →
          (∀ j, IsFactorySlot path (fun _ => p) QRM15 3 ε₀
            (cR * uniformBound c Δ p d) r (slotRegion j) (slot j)) →
          ∑ ω with RunWrong l ω, μ ω ≤ ε := by
  obtain ⟨a, b, h⟩ := surface_threshold hΔ hc hcG hcR hp hr hε₀ hq
  refine ⟨a, b, fun N ε hN hε hε1 => ?_⟩
  obtain ⟨d, r, hd, hda, hra, hall⟩ := h N ε hN hε hε1
  refine ⟨d, r, hd, hda, hra, ?_⟩
  intro Loc Ω V _ _ _ _ _ S path μ hμ noise l region nT slotRegion slot hneeds hG hT hgad hslot
  have := hall path μ hμ noise (Computation.ofSteps l region nT slotRegion slot hneeds) hG hT
    hgad hslot
  convert this

open scoped Classical in
/-- **Isolating unwitnessed failures.** If the failure of every step is covered by a witnessed
event `W i` (weight `β`) or by a residual event `R` without a witness, and the magic slots have
slot bound `u`, then the run fails to implement the ideal operation with probability at most
`G β + nT u + Prob(R)`. With `R` empty this is the union bound of `Computation.prob_wrong_le`;
for merge steps `W i` is `mergeZZFails` and `R` the miscorrection of an outgoing frame
(`mergeStep_fails_iff`). -/
theorem Step.prob_runWrong_le [Fintype Loc] [DecidableEq Loc] [Fintype Ω] {ρ : Loc → ℝ}
    {path : Ω → Finset Loc} (hρ : ∀ l, 0 ≤ ρ l) {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    (noise : IsLocalStochastic (pathLaw path μ) ρ) (l : List (Step Ω V S)) {nT : ℕ}
    (slotRegion : Fin nT → Finset Loc) (slot : Fin nT → Ω → Distillation.Outcome)
    (hneeds : ∀ g ∈ l, ∀ ω, (∀ j, slot j ω = .good) → g.needs ω)
    (region : Fin l.length → Finset Loc) (W : Fin l.length → Ω → Prop) {β u : ℝ}
    (hW : ∀ i, Witnessed path ρ (region i) (W i) β) (R : Ω → Prop)
    (hsplit : ∀ i ω, (l.get i).fails ω → W i ω ∨ R ω)
    (hslot : ∀ j, SlotBound path ρ (slotRegion j) (slot j) u) :
    ∑ ω with RunWrong l ω, μ ω ≤ l.length * β + nT * u + ∑ ω with R ω, μ ω := by
  set P := Computation.ofSteps l region nT slotRegion slot hneeds
  have hG := Witnessed.biUnion hρ univ fun i _ => hW i
  have hS := Witnessed.biUnion hρ univ fun j _ => (hslot j).2
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hG hS
  have hA := (hG.or hρ hS).prob_le hμ noise
  have hsub : (univ.filter fun ω => RunWrong l ω) ⊆
      (univ.filter fun ω => (∃ i ∈ univ, W i ω) ∨ ∃ j ∈ univ, slot j ω ≠ .good) ∪
        univ.filter fun ω => R ω := by
    intro ω hω
    have hw := (mem_filter.mp hω).2
    simp only [mem_union, mem_filter, mem_univ, true_and]
    rcases P.sound ω hw with ⟨i, hi⟩ | ⟨j, hj⟩
    · rcases hsplit i ω hi with h | h
      · exact Or.inl (Or.inl ⟨i, h⟩)
      · exact Or.inr h
    · exact Or.inl (Or.inr ⟨j, hj⟩)
  calc ∑ ω with RunWrong l ω, μ ω
      ≤ ∑ ω ∈ (univ.filter fun ω => (∃ i ∈ univ, W i ω) ∨ ∃ j ∈ univ, slot j ω ≠ .good) ∪
          univ.filter fun ω => R ω, μ ω :=
        sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ => hμ ω
    _ ≤ ∑ ω with (∃ i ∈ univ, W i ω) ∨ ∃ j ∈ univ, slot j ω ≠ .good, μ ω +
          ∑ ω with R ω, μ ω := by
        have h := sum_union_inter (f := μ) (s₁ := univ.filter fun ω =>
          (∃ i ∈ univ, W i ω) ∨ ∃ j ∈ univ, slot j ω ≠ .good) (s₂ := univ.filter fun ω => R ω)
        have : 0 ≤ ∑ ω ∈ (univ.filter fun ω => (∃ i ∈ univ, W i ω) ∨
            ∃ j ∈ univ, slot j ω ≠ .good) ∩ univ.filter fun ω => R ω, μ ω :=
          sum_nonneg fun ω _ => hμ ω
        linarith
    _ ≤ l.length * β + nT * u + ∑ ω with R ω, μ ω := by linarith

end Steps

/-! ### Memory and merge steps on two surface-code patches -/

section Seam

open LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Noise LatticeSurgery.Seam.Time
  LatticeSurgery.Seam.Time.Detector
open LatticeSurgery.Seam.Persistent (shift)

variable {m T : ℕ} {Ω : Type*}

/-- The ideal decoder (inherited syndrome measurement and minimum-weight `X` correction from the
syndrome alone) corrects the `X` error `e` of the two patches: the correction times `e` is a
stabilizer. -/
def Corrects (e : Early.Word m) : Prop :=
  Pauli.ofX (Early.correction (Early.oldWord e) + e) ∈ incoming m

/-- Every error lighter than half the patch distance is corrected. -/
theorem corrects_of_small (e : Early.Word m) (small : 2 * hammingNorm e < m + 1) : Corrects e :=
  (Early.bounded_residual e _ (Early.correction_spec e).1 (Early.correction_spec e).2 small).1

/-- **The ideal decoder on an encoded state with a correctable `X` error.** On the branch of
the measured syndrome `w` it returns the encoded state if `w` is the syndrome of `e`, and `0`
otherwise. -/
theorem decodeKraus_shift (w : Early.OldWord m) {e : Early.Word m} (hc : Corrects e)
    {φ : Early.Word m → ℂ} (hφ : φ ∈ (incoming m).codeSpace) :
    decodeKraus w *ᵥ (shift e *ᵥ φ) = (if Early.oldWord e = w then (1 : ℂ) else 0) • φ := by
  rw [decodeKraus, ← Matrix.mulVec_mulVec, synProj_shift hφ]
  split_ifs with hw
  · rw [← hw, Matrix.mulVec_mulVec, ← map_mul, ← GenPauli.ofX_add, one_smul]
    exact StabCode.mem_codeSpace.mp hφ _ hc
  · simp

/-- **A memory step**: `X` errors `e ω` on the two patches, then the ideal decoder with measured
syndrome `w ω`. Its ideal operation is the identity; it fails when the decoder does not correct
`e ω`. -/
noncomputable def memoryStep (e : Ω → Early.Word m) (w : Ω → Early.OldWord m) :
    Step Ω (Early.Word m) (incoming m).codeSpace where
  op ω := decodeKraus (w ω) * shift (e ω)
  ideal _ := 1
  fails ω := ¬ Corrects (e ω)
  needs _ := True
  law ω hf _ := ⟨if Early.oldWord (e ω) = w ω then 1 else 0, fun ψ hψ => by
    rw [← Matrix.mulVec_mulVec, decodeKraus_shift _ (not_not.mp hf) hψ, Matrix.one_mulVec]⟩
  maps _ ψ hψ := by simpa using hψ

/-- **A `Z̄ Z̄` merge step**: the noisy merge-and-split with fault history `h ω`, transcript
`o ω` and bridge word `t ω`, then the ideal decoder with measured syndrome `w ω`. Its ideal
operation is the Lüders projector onto the eigenvalue of `Z̄_L Z̄_R` **decoded** from the
transcript by the selector `alg`; it fails when the decoded parity can be wrong
(`Detector.Bad`) or the decoder does not correct the outgoing frame. -/
noncomputable def mergeStep (alg : Selection) (h : Ω → History m T) (o : Ω → Tape m T)
    (t : Ω → Fin m → F2) (w : Ω → Early.OldWord m) :
    Step Ω (Early.Word m) (incoming m).codeSpace where
  op ω := decodeKraus (w ω) * finished (h ω) (o ω) (t ω)
  ideal ω := Split.parityProj m (alg.label (o ω))
  fails ω := Bad alg (h ω) ∨ ¬ Corrects (outgoing (h ω))
  needs _ := True
  law ω hf _ := by
    push Not at hf
    obtain ⟨hgood, hcorr⟩ := hf
    refine ⟨(if o ω = tape (h ω) (seed (h ω) (o ω)) then
        Split.scalar (seed (h ω) (o ω) + syndrome (lastData (h ω))) (t ω) else 0) *
        (if Early.oldWord (outgoing (h ω)) = w ω then 1 else 0), fun ψ hψ => ?_⟩
    rw [← Matrix.mulVec_mulVec, good_branch alg _ hgood _ _ hψ, Matrix.mulVec_smul,
      decodeKraus_shift _ hcorr (Split.projected_mem _ hψ), smul_smul]
  maps _ ψ hψ := Split.projected_mem _ hψ

/-- A merge step whose fault history comes from the local fault set `loc ω` fails only if the
cluster-witnessed event `mergeZZFails` occurs or the outgoing frame is not corrected. -/
theorem mergeStep_fails_iff (alg : Selection) (loc : Ω → Finset (Detector.Slot m T))
    (o : Ω → Tape m T) (t : Ω → Fin m → F2) (w : Ω → Early.OldWord m) (ω : Ω) :
    (mergeStep alg (fun ω => by classical exact history (F2.indicator (loc ω))) o t w).fails ω ↔
      mergeZZFails alg loc ω ∨
        ¬ Corrects (outgoing (by classical exact history (F2.indicator (loc ω)) : History m T))
    := by
  classical
  rfl

/-! #### A witnessed memory step (code capacity) -/

/-- The inherited `Z` checks of the two patches, as one block-diagonal check matrix. -/
def capH (m : ℕ) : Matrix (OldZ m) (Patches m) F2 :=
  Matrix.fromBlocks (hgpHZ (openRepCheck m) (openRepCheck m)) 0 0
    (hgpHZ (openRepCheck m) (openRepCheck m))

/-- The observables: their product vanishes exactly on `X` stabilizers of both patches. -/
noncomputable def capL (m : ℕ) :
    Matrix (Fin (Module.finrank F2 (surfaceCode m).C_X.dual) ⊕
      Fin (Module.finrank F2 (surfaceCode m).C_X.dual)) (Patches m) F2 :=
  Matrix.fromBlocks (surfaceCode m).xLogicalMatrix 0 0 (surfaceCode m).xLogicalMatrix

/-- **The code-capacity decoding problem of the two patches** for `X` errors. -/
noncomputable def capProblem (m : ℕ) :
    DistProblem (OldZ m) (Fin (Module.finrank F2 (surfaceCode m).C_X.dual) ⊕
      Fin (Module.finrank F2 (surfaceCode m).C_X.dual)) (Patches m) :=
  ⟨capH m, capL m⟩

noncomputable instance (m : ℕ) : DecidableRel (capProblem m).adjGraph.Adj :=
  DistProblem.instDecidableRelAdjGraph _

theorem capH_mulVec (e : Early.Word m) : capH m *ᵥ e = Early.oldWord e := by
  rw [Early.oldWord_blocks]
  funext j
  rcases j with j | j <;>
    simp [capH, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks]

private theorem halves (x : Early.Word m) : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by
  funext q
  cases q <;> rfl

theorem capL_mulVec_eq_zero_iff (x : Early.Word m) :
    capL m *ᵥ x = 0 ↔ x ∘ Sum.inl ∈ (surfaceCode m).C_X ∧ x ∘ Sum.inr ∈ (surfaceCode m).C_X := by
  rw [← CSSCode.xLogicalMatrix_mulVec_eq_zero_iff, ← CSSCode.xLogicalMatrix_mulVec_eq_zero_iff]
  have e : capL m *ᵥ x = Sum.elim ((surfaceCode m).xLogicalMatrix *ᵥ (x ∘ Sum.inl))
      ((surfaceCode m).xLogicalMatrix *ᵥ (x ∘ Sum.inr)) := by
    funext j
    rcases j with j | j <;>
      simp [capL, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks]
  rw [e]
  constructor
  · intro h
    exact ⟨funext fun j => congrFun h (.inl j), funext fun j => congrFun h (.inr j)⟩
  · rintro ⟨h1, h2⟩
    funext j
    rcases j with j | j
    · exact congrFun h1 j
    · exact congrFun h2 j

/-- An `X` error whose two halves are `X` stabilizers is a stabilizer of the two patches. -/
theorem ofX_mem_incoming {x : Early.Word m} (h1 : x ∘ Sum.inl ∈ (surfaceCode m).C_X)
    (h2 : x ∘ Sum.inr ∈ (surfaceCode m).C_X) : Pauli.ofX x ∈ incoming m := by
  refine StabCode.mem_sumBlock.mpr ⟨_, CSSCode.ofX_mem_toStabCode h1, _,
    CSSCode.ofX_mem_toStabCode h2, ?_⟩
  ext1
  · funext q; cases q <;> rfl
  · funext q; cases q <;> rfl
  · rfl

/-- The code-capacity problem has distance `m + 1`: an `X` error invisible to the inherited
checks that is not a stabilizer of both patches has weight at least `m + 1`. -/
theorem cap_distGE (m : ℕ) : (capProblem m).DistGE (m + 1) := by
  intro x ⟨hH, hL⟩
  change capH m *ᵥ x = 0 at hH
  change capL m *ᵥ x ≠ 0 at hL
  rw [capH_mulVec, Early.oldWord_blocks] at hH
  have hd : (surfaceCode m).XDistGE (m + 1) :=
    CSSCode.le_xDistance_iff.mp (by rw [xDistance_surfaceCode])
  have dual (y : SurfaceQubit m → F2) (hy : hgpHZ (openRepCheck m) (openRepCheck m) *ᵥ y = 0) :
      y ∈ (surfaceCode m).C_Z.dual := by
    rwa [surfaceCode, CSSCode.hgp, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator,
      LinearCode.mem_ofCheck]
  have hw : hammingNorm x = hammingNorm (x ∘ Sum.inl) + hammingNorm (x ∘ Sum.inr) := by
    simp [hammingNorm, Finset.card_filter, Fintype.sum_sum_type]
  by_contra hsmall
  push Not at hsmall
  apply hL
  rw [capL_mulVec_eq_zero_iff]
  exact ⟨hd _ (dual _ (funext fun j => congrFun hH (.inl j))) (by omega),
    hd _ (dual _ (funext fun j => congrFun hH (.inr j))) (by omega)⟩

/-- The ideal decoder `Early.correction` as a decoder of the code-capacity problem. -/
noncomputable def capDecoder (m : ℕ) : Decoder (capProblem m) := ⟨Early.correction⟩

theorem capDecoder_isMinWeight (m : ℕ) : (capDecoder m).IsMinWeight := by
  refine ⟨fun f => ?_, fun f e he => ?_⟩
  · change capH m *ᵥ Early.correction (capH m *ᵥ f) = capH m *ᵥ f
    rw [capH_mulVec, capH_mulVec]
    exact (Early.correction_spec f).1
  · change capH m *ᵥ e = capH m *ᵥ f at he
    change hammingNorm (Early.correction (capH m *ᵥ f)) ≤ _
    rw [← he, capH_mulVec]
    exact (Early.correction_spec e).2

private theorem hammingNorm_sumElim {α β : Type*} [Fintype α] [Fintype β] (a : α → F2)
    (b : β → F2) : hammingNorm (Sum.elim a b) = hammingNorm a + hammingNorm b := by
  simp only [hammingNorm, Finset.card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  congr 1

/-- The code-capacity graph has degree at most `6`. -/
theorem cap_degree_le (m : ℕ) (v : Patches m) :
    ((capProblem m).adjGraph.neighborFinset v).card ≤ 6 := by
  have hrow : ∀ k, hammingNorm ((capProblem m).H.row k) ≤ 4 := by
    intro k
    rcases k with k | k
    · have : (capProblem m).H.row (.inl k) =
          Sum.elim ((hgpHZ (openRepCheck m) (openRepCheck m)).row k) (0 : SurfaceQubit m → F2) := by
        funext q; rcases q with q | q <;> rfl
      rw [this, hammingNorm_sumElim, hammingNorm_zero, add_zero]
      exact rowWeightLe_hgpHZ_openRepCheck m k
    · have : (capProblem m).H.row (.inr k) =
          Sum.elim (0 : SurfaceQubit m → F2) ((hgpHZ (openRepCheck m) (openRepCheck m)).row k) := by
        funext q; rcases q with q | q <;> rfl
      rw [this, hammingNorm_sumElim, hammingNorm_zero, zero_add]
      exact rowWeightLe_hgpHZ_openRepCheck m k
  have hcol : ∀ q, hammingNorm ((capProblem m).H.col q) ≤ 2 := by
    intro q
    rcases q with q | q
    · have : (capProblem m).H.col (.inl q) =
          Sum.elim ((hgpHZ (openRepCheck m) (openRepCheck m)).col q)
            (0 : Fin (m + 1) × Fin m → F2) := by
        funext k; rcases k with k | k <;> rfl
      rw [this, hammingNorm_sumElim, hammingNorm_zero, add_zero]
      exact colWeightLe_hgpHZ_openRepCheck m q
    · have : (capProblem m).H.col (.inr q) =
          Sum.elim (0 : Fin (m + 1) × Fin m → F2)
            ((hgpHZ (openRepCheck m) (openRepCheck m)).col q) := by
        funext k; rcases k with k | k <;> rfl
      rw [this, hammingNorm_sumElim, hammingNorm_zero, zero_add]
      exact colWeightLe_hgpHZ_openRepCheck m q
  simpa using (capProblem m).degree_adjGraph_le hrow hcol v

variable {Loc : Type*} {path : Ω → Finset Loc}

/-- **The memory step has a cluster witness** in the code-capacity model: if the `X` errors of
run `ω` sit on the faulty qubits `loc ω`, the ideal decoder fails to correct them with weight
`clusterBound (2 |SurfaceQubit m|) 6 (m + 1) p`. -/
theorem witnessed_memoryStep (emb : Patches m ↪ Loc) {p : ℝ} (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * 6 * Real.sqrt p < 1) (loc : Ω → Finset (Patches m))
    (hloc : ∀ ω, (loc ω).map emb ⊆ path ω) :
    Witnessed path (fun _ => p) (univ.map emb) (fun ω => ¬ Corrects (F2.indicator (loc ω)))
      (clusterBound (Fintype.card (Patches m)) 6 (m + 1) p) := by
  classical
  refine Witnessed.ofCluster (Δ := 6) emb (capProblem m).adjGraph (cap_degree_le m)
    (by norm_num) (by omega) hp (by exact_mod_cast hr) loc hloc ?_
  intro ω hω
  have hfail : (capProblem m).L *ᵥ (F2.indicator (loc ω) + (capDecoder m).decode
      ((capProblem m).H *ᵥ F2.indicator (loc ω))) ≠ 0 := by
    intro h0
    apply hω
    change capL m *ᵥ _ = 0 at h0
    rw [capL_mulVec_eq_zero_iff] at h0
    have h := ofX_mem_incoming h0.1 h0.2
    unfold Corrects
    have e : Early.correction (Early.oldWord (F2.indicator (loc ω))) + F2.indicator (loc ω) =
        F2.indicator (loc ω) +
          (capDecoder m).decode ((capProblem m).H *ᵥ F2.indicator (loc ω)) := by
      rw [add_comm (Early.correction _)]
      change _ = _ + Early.correction (capH m *ᵥ _)
      rw [capH_mulVec]
    rw [e]
    exact h
  obtain ⟨C, hdC, hconn, hhalf⟩ := (capDecoder_isMinWeight m).isClusterHalving
    |>.exists_halfFaulty_cluster_of_fail (cap_distGE m) hfail
  exact ⟨C, hdC, hconn, by rwa [F2.support_indicator] at hhalf⟩

/-- **Soundness of memory and merge sequences.** For any sequence of memory and `Z̄ Z̄` merge
steps on the two patches none of which fails, the operator applied by the whole sequence on run
`ω` is, on every encoded input, a scalar multiple of the product of the Lüders projectors for the
decoded merge outcomes (the identity for memory steps). -/
theorem seam_sequence_law (l : List (Step Ω (Early.Word m) (incoming m).codeSpace)) (ω : Ω)
    (hl : ∀ g ∈ l, ¬ g.fails ω ∧ g.needs ω) :
    ∃ κ : ℂ, ∀ ψ ∈ (incoming m).codeSpace,
      Step.runOp l ω *ᵥ ψ = κ • (Step.runIdeal l ω *ᵥ ψ) :=
  Step.run_law l ω hl

/-- Example: a merge followed by a memory step implements, when neither fails, the projector onto
the decoded parity. -/
theorem merge_then_memory (alg : Selection) (h : Ω → History m T) (o : Ω → Tape m T)
    (t : Ω → Fin m → F2) (w w' : Ω → Early.OldWord m) (e : Ω → Early.Word m) (ω : Ω)
    (hm : ¬ (mergeStep alg h o t w).fails ω) (he : ¬ (memoryStep e w').fails ω) :
    ∃ κ : ℂ, ∀ ψ ∈ (incoming m).codeSpace,
      decodeKraus (w' ω) *ᵥ (shift (e ω) *ᵥ (decodeKraus (w ω) *ᵥ
        (finished (h ω) (o ω) (t ω) *ᵥ ψ))) =
        κ • (Split.parityProj m (alg.label (o ω)) *ᵥ ψ) := by
  obtain ⟨κ, hκ⟩ := seam_sequence_law [mergeStep alg h o t w, memoryStep e w'] ω (by
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact ⟨hm, trivial⟩
    · exact ⟨he, trivial⟩)
  refine ⟨κ, fun ψ hψ => ?_⟩
  have := hκ ψ hψ
  simp only [Step.runOp, Step.runIdeal, Matrix.one_mul, mergeStep, memoryStep, Matrix.mul_one,
    ← Matrix.mulVec_mulVec] at this
  exact this

end Seam

/-! ### Distillation rounds in Hilbert space -/

section Round

open Distillation DistillationHilbert GateTeleportation MagicTwirl

local notation "Q15" => {x : Fin 4 → ZMod 2 // x ≠ 0}

open Classical in
/-- The outcome read off from the output of a round with Kraus operators `K b` (`b` the
teleportation outcomes) on the input `φ`: rejected if every branch vanishes, good if every
branch is a multiple of `|T⟩`, bad otherwise. -/
noncomputable def classify (K : (Q15 → F2) → Matrix F2 (Q15 → F2) ℂ)
    (φ : (Q15 → F2) → ℂ) : Outcome :=
  if ∀ b, K b *ᵥ φ = 0 then .reject
  else if ∀ b, ∃ c : ℂ, K b *ᵥ φ = c • magicStateT then .good else .bad

/-- The input of a round: `|T⟩` from every good child, `Z|T⟩` from every bad child. -/
noncomputable def roundInput (o : Q15 → Outcome) : (Q15 → F2) → ℂ :=
  Pauli.toMatrix (Pauli.ofZ (badVec o)) *ᵥ magicState (Clifford.transversalT Q15)

open Classical in
/-- **The outcome of a round in Hilbert space.** Rejected if a child was rejected (no input),
otherwise the outcome read off from the output of `K` on the children's states. -/
noncomputable def hilbertRound (K : (Q15 → F2) → Matrix F2 (Q15 → F2) ℂ)
    (o : Q15 → Outcome) : Outcome :=
  if ∃ q, o q = .reject then .reject else classify K (roundInput o)

theorem magicStateT_ne_zero : magicStateT ≠ 0 := by
  intro h
  have := congrFun h 0
  rw [magicStateT_zero, Pi.zero_apply] at this
  exact mul_ne_zero (inv_ne_zero tPhase_ne_zero) (by simp [invSqrt2]) this

/-- `Z|T⟩` is not a multiple of `|T⟩`. -/
theorem magicStateTPerp_ne_smul (c : ℂ) : magicStateTPerp ≠ c • magicStateT := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Pi.smul_apply, smul_eq_mul, magicStateTPerp_zero, magicStateTPerp_one,
    magicStateT_zero, magicStateT_one] at h0 h1
  have hs : invSqrt2 ≠ 0 := by simp [invSqrt2]
  have ht := tPhase_ne_zero
  have hc : c = 1 := by
    have : (c - 1) * (tPhase⁻¹ * invSqrt2) = 0 := by linear_combination -h0
    rcases mul_eq_zero.mp this with h | h
    · linear_combination h
    · exact absurd h (mul_ne_zero (inv_ne_zero ht) hs)
  rw [hc, one_mul] at h1
  have : (2 : ℂ) * (tPhase * invSqrt2) = 0 := by linear_combination -h1
  exact mul_ne_zero two_ne_zero (mul_ne_zero ht hs) this

/-- **Protocol 13.2 in Hilbert space is the ideal round.** For every assignment of outcomes to
the 15 children, the outcome read off from the output of the Protocol 13.2 circuit
(`DistillationHilbert.protocol132Kraus`) is `Distillation.combine QRM15`: rejected when the bad
inputs have a nontrivial `X` syndrome, good when they form a `Z` stabilizer, bad when they form an
undetected logical `Z`. -/
theorem hilbertRound_protocol132 (o : Q15 → Outcome) :
    hilbertRound protocol132Kraus o = combine QRM15 o := by
  classical
  unfold hilbertRound combine classify roundInput
  by_cases hrej : ∃ q, o q = .reject
  · rw [ite_eq_left hrej, ite_eq_left hrej]
  rw [ite_eq_right hrej, ite_eq_right hrej]
  set e := badVec o
  have hout (b : Q15 → F2) := protocol132Kraus_mulVec_ofZ b e
  have hκ (b : Q15 → F2) : ((-1 : ℂ) ^ (e ⬝ᵥ b).val * telNorm Q15) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (by simp [telNorm])
  by_cases hX : e ∈ QRM15.C_X.dual
  · have hnz : ¬ ∀ b, protocol132Kraus b *ᵥ (Pauli.toMatrix (Pauli.ofZ e) *ᵥ
        magicState (Clifford.transversalT Q15)) = 0 := by
      intro hall
      have h0 := hall 0
      rw [hout, ite_eq_left hX] at h0
      rcases smul_eq_zero.mp h0 with h | h
      · exact hκ 0 h
      · rcases F2.eq_zero_or_eq_one (e ⬝ᵥ 1) with h1 | h1
        · rw [h1, xzMat_zero_zero, Matrix.one_mulVec] at h
          exact magicStateT_ne_zero h
        · rw [h1] at h
          exact magicStateTPerp_ne_smul 0 (by rw [zero_smul]; exact h)
    rw [ite_eq_right hnz, ite_eq_left hX]
    rcases F2.eq_zero_or_eq_one (e ⬝ᵥ 1) with h1 | h1
    · have hZ : e ∈ QRM15.C_Z := QRM15.mem_C_Z_iff.mpr ⟨hX, h1⟩
      have hall : ∀ b, ∃ c : ℂ, protocol132Kraus b *ᵥ (Pauli.toMatrix (Pauli.ofZ e) *ᵥ
          magicState (Clifford.transversalT Q15)) = c • magicStateT := by
        intro b
        rw [hout, ite_eq_left hX, h1, xzMat_zero_zero, Matrix.one_mulVec]
        exact ⟨_, rfl⟩
      rw [ite_eq_left hZ, ite_eq_left hall]
    · have hZ : e ∉ QRM15.C_Z := fun h => by
        have := (QRM15.mem_C_Z_iff.mp h).2
        rw [h1] at this
        exact one_ne_zero this
      have hall : ¬ ∀ b, ∃ c : ℂ, protocol132Kraus b *ᵥ (Pauli.toMatrix (Pauli.ofZ e) *ᵥ
          magicState (Clifford.transversalT Q15)) = c • magicStateT := by
        intro hall
        obtain ⟨c, hc⟩ := hall 0
        rw [hout, ite_eq_left hX, h1] at hc
        apply magicStateTPerp_ne_smul (c / ((-1 : ℂ) ^ (e ⬝ᵥ 0).val * telNorm Q15))
        rw [div_eq_inv_mul, mul_smul, ← hc, smul_smul, inv_mul_cancel₀ (hκ 0), one_smul]
        rfl
      rw [ite_eq_right hZ, ite_eq_right hall]
  · have hz : ∀ b, protocol132Kraus b *ᵥ (Pauli.toMatrix (Pauli.ofZ e) *ᵥ
        magicState (Clifford.transversalT Q15)) = 0 := fun b => by
      rw [hout, ite_eq_right hX]
    rw [ite_eq_left hz, ite_eq_right hX]

/-- The outcome is unchanged when every Kraus operator is multiplied by the same nonzero
scalar. -/
theorem hilbertRound_smul (K : (Q15 → F2) → Matrix F2 (Q15 → F2) ℂ) {κ : ℂ} (hκ : κ ≠ 0)
    (o : Q15 → Outcome) : hilbertRound (fun b => κ • K b) o = hilbertRound K o := by
  classical
  unfold hilbertRound classify
  simp only [Matrix.smul_mulVec, smul_eq_zero, hκ, false_or]
  have h : (∀ b, ∃ c : ℂ, κ • K b *ᵥ roundInput o = c • magicStateT) ↔
      ∀ b, ∃ c : ℂ, K b *ᵥ roundInput o = c • magicStateT := by
    refine forall_congr' fun b => ⟨fun ⟨c, hc⟩ => ⟨κ⁻¹ * c, ?_⟩, fun ⟨c, hc⟩ => ⟨κ * c, ?_⟩⟩
    · rw [mul_smul, ← hc, smul_smul, inv_mul_cancel₀ hκ, one_smul]
    · rw [hc, smul_smul]
  simp only [h]

variable {Loc : Type*} [DecidableEq Loc] {Ω : Type*} {path : Ω → Finset Loc} {ρ : Loc → ℝ}

/-- **A factory step with a Hilbert-space round.** The constructor `IsFactorySlot.step` with its
semantic hypothesis `round` replaced by Hilbert-space data: candidate `c` runs a noisy round with
Kraus operators `noisy c ω`, which, when its Clifford gadgets do not fail, is a nonzero multiple
of the Protocol 13.2 circuit, and the candidate's outcome is read off from its output on the
children's states. The hypothesis `round` is derived from `hilbertRound_protocol132`. -/
theorem IsFactorySlot.stepHilbert {K : ℕ} {ε₀ δ : ℝ} {k : ℕ}
    {child : Fin K → Q15 → Ω → Outcome} {Rc : Fin K → Q15 → Finset Loc}
    {nodeFail : Fin K → Ω → Prop} {Rn : Fin K → Finset Loc} {cand : Fin K → Ω → Outcome}
    {out : Ω → Outcome}
    (hchild : ∀ c i, IsFactorySlot path ρ QRM15 K ε₀ δ k (Rc c i) (child c i))
    (hnode : ∀ c, Witnessed path ρ (Rn c) (nodeFail c) δ)
    (disjChild : ∀ c i j, i ≠ j → Disjoint (Rc c i) (Rc c j))
    (disjCand : ∀ c c', c ≠ c' →
      Disjoint (Rn c ∪ univ.biUnion (Rc c)) (Rn c' ∪ univ.biUnion (Rc c')))
    (noisy : Fin K → Ω → (Q15 → F2) → Matrix F2 (Q15 → F2) ℂ)
    (law : ∀ c ω, ¬ nodeFail c ω → ∃ κ : ℂ, κ ≠ 0 ∧ noisy c ω = fun b => κ • protocol132Kraus b)
    (hcand : ∀ c ω, cand c ω = hilbertRound (noisy c ω) fun i => child c i ω)
    (first : ∀ ω, out ω = firstAccepted (List.ofFn fun c => cand c ω)) :
    IsFactorySlot path ρ QRM15 K ε₀ δ (k + 1)
      (univ.biUnion fun c => Rn c ∪ univ.biUnion (Rc c)) out := by
  refine IsFactorySlot.step hchild hnode disjChild disjCand (fun c ω hf => ?_) first
  obtain ⟨κ, hκ, hn⟩ := law c ω hf
  rw [hcand, hn, hilbertRound_smul _ hκ, hilbertRound_protocol132]

end Round

end SurfaceComputation
