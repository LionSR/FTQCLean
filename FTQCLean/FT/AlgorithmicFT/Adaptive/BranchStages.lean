/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AlgorithmicFT.Adaptive.Coupling
import FTQCLean.FT.AlgorithmicFT.Decoder.StageModels

/-!
# Branch runs of an adaptive circuit from the truncated record models of its branches

Zhou et al., arXiv:2406.17653v2, SI Theorem 10 with feed-forward and SI Definition *decoding
strategy*. `FT/AlgorithmicFT/Adaptive/Coupling.lean` proves the total-variation bound of an adaptive
circuit from its **branch runs** (`AFT.Adaptive.BranchRuns`). Here the branch runs are constructed
from record models: for every outcome sequence `h`, the record model `M h` of the non-adaptive
circuit that `h` dictates, and its truncations `Ms j h` at the stages `j ≤ N`
(`AFT.StagedBranches`). The truncation at stage `j` may depend only on the outcomes before `j - 1`,
the outcomes measured strictly before the last measurement of stage `j`.

## The construction

* the ideal outcome `i` of branch `h` is the ideal output `i` of the truncation at stage `i + 1`;
* the partial decoding of stage `j` is the decoded output of the truncation at stage `j` with the
  minimum-weight decoder of its decoding problem, and the committed outcomes are those of the
  consistency step (`AFT.commit`) with the frame matrix read off the truncations;
* stage `k` fails when the minimum-weight decoder of the truncation at stage `k + 1` leaves a
  logical fault configuration;
* the frame repair after the stages before `k` is a frame `r` with the committed outcomes of the
  zero frame equal below `k` to the ideal outcomes of `r`.

## Main results

* `AFT.commit_shift`: the consistency step commutes with a frame shift, and depends on the frame
  matrix only through its rows below the stage.
* `AFT.StagedBranches.branchRuns`: the branch runs; their coupling (`BranchRuns.couple`) is
  derived from `AFT.RecordModel.IsTruncation.agreeBelow_decodedOut` and `AFT.commit_spec`.
* `AFT.StagedBranches.tvDist_le_zhou`: **SI Theorem 10 with feed-forward for staged record
  models**: the committed law of the adaptive circuit is within
  `N · |ι| / (4 e c r) · (p/p₀)^{⌈d/t⌉/2}` of the ideal law.

**Scope restriction (frame model):** the frame variables of all branches are one uniform vector,
and the outcome law of each branch is the affine record model of
`FT/AlgorithmicFT/Decoder/Frame.lean`. See `docs/paper-gaps/zhou24_aft_frame_model.tex` and
`docs/paper-gaps/zhou24_aft_adaptivity.tex`.
-/

open Finset Matrix
open ComposableFT (tvDist)

namespace AFT

section CommitShift

variable {G : Type*} [Fintype G] {N : ℕ}

/-- One step of the consistency step that does not abort. (2406.17653 SI Definition *decoding
strategy*) -/
theorem commit_succ_eq_some (Λ : Matrix (Fin N) G F2) (b1 : ℕ → Fin N → F2) {n : ℕ}
    {v : Fin N → F2} (hv : commit Λ b1 n = some v)
    (hex : ∃ g, AgreeBelow n (Λ *ᵥ g) (b1 (n + 1) + v)) :
    commit Λ b1 (n + 1) = some (b1 (n + 1) + Λ *ᵥ hex.choose) := by
  simp only [commit, hv, Option.bind_some]
  rw [dite_eq_left_of_eq_true (eq_true hex)]

/-- One step of the consistency step that aborts. (2406.17653 SI Definition *decoding
strategy*) -/
theorem commit_succ_eq_none (Λ : Matrix (Fin N) G F2) (b1 : ℕ → Fin N → F2) {n : ℕ}
    {v : Fin N → F2} (hv : commit Λ b1 n = some v)
    (hex : ¬ ∃ g, AgreeBelow n (Λ *ᵥ g) (b1 (n + 1) + v)) : commit Λ b1 (n + 1) = none := by
  simp only [commit, hv, Option.bind_some]
  rw [dite_eq_right_of_eq_false (eq_false hex)]

/-- An aborted consistency step stays aborted. (2406.17653 SI Definition *decoding strategy*) -/
theorem commit_succ_eq_none_of_none (Λ : Matrix (Fin N) G F2) (b1 : ℕ → Fin N → F2) {n : ℕ}
    (hv : commit Λ b1 n = none) : commit Λ b1 (n + 1) = none := by
  simp [commit, hv]

/-- **The committed values do not change at later stages** (Zhou et al., arXiv:2406.17653v2, SI
Definition *decoding strategy*): the outcomes committed at stage `m ≥ n` agree below `n` with
those committed at stage `n`. -/
theorem commit_agree_of_le (Λ : Matrix (Fin N) G F2) (b1 : ℕ → Fin N → F2) {n m : ℕ}
    (hnm : n ≤ m) {vn vm : Fin N → F2} (hn : commit Λ b1 n = some vn)
    (hm : commit Λ b1 m = some vm) : AgreeBelow n vm vn := by
  induction m generalizing vm with
  | zero =>
    obtain rfl : n = 0 := by omega
    rw [hn] at hm
    cases hm
    exact fun _ _ => rfl
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hnm with rfl | hlt
    · rw [hn] at hm
      cases hm
      exact fun _ _ => rfl
    · cases hc : commit Λ b1 m with
      | none => rw [commit_succ_eq_none_of_none Λ b1 hc] at hm; cases hm
      | some v =>
        have h1 := commit_succ_agree Λ b1 m hc hm
        have h2 := ih (by omega) hc
        exact fun i hi => (h1 i (by omega)).trans (h2 i hi)

/-- **The consistency step commutes with a frame shift** (Zhou et al., arXiv:2406.17653v2, SI
Definition *decoding strategy*): if the partial decodings `b1'` agree with `b1 + Λ x` below each
stage, and the frame matrices `Λ'` and `Λ` have the same rows below `n`, then the consistency step
aborts at stage `n` for both or for neither, and the committed values agree below `n` up to the
frame image `Λ x`. -/
theorem commit_shift (Λ Λ' : Matrix (Fin N) G F2) (b1 b1' : ℕ → Fin N → F2) (x : G → F2)
    (n : ℕ) (hΛ : ∀ i : Fin N, i.val < n → Λ' i = Λ i)
    (hb : ∀ j ≤ n, AgreeBelow j (b1' j) (b1 j + Λ *ᵥ x)) :
    (commit Λ b1 n = none ↔ commit Λ' b1' n = none) ∧
      ∀ v v', commit Λ b1 n = some v → commit Λ' b1' n = some v' →
        AgreeBelow n v' (v + Λ *ᵥ x) := by
  induction n with
  | zero =>
    refine ⟨by simp [commit], fun _ _ _ _ i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun i hi => hΛ i (by omega)) (fun j hj => hb j (by omega))
    cases h1 : commit Λ b1 n with
    | none =>
      have h2 : commit Λ' b1' n = none := ih1.1 h1
      rw [commit_succ_eq_none_of_none Λ b1 h1, commit_succ_eq_none_of_none Λ' b1' h2]
      exact ⟨Iff.rfl, fun _ _ h => by cases h⟩
    | some v =>
      cases h2 : commit Λ' b1' n with
      | none => exact absurd (ih1.2 h2) (by simp [h1])
      | some v' =>
        have hv := ih2 v v' h1 h2
        have e1 : ∀ g : G → F2, ∀ i : Fin N, i.val < n + 1 → (Λ' *ᵥ g) i = (Λ *ᵥ g) i :=
          fun g i hi => by simp only [mulVec, hΛ i hi]
        have e2 : ∀ i : Fin N, i.val < n → (b1' (n + 1) + v') i = (b1 (n + 1) + v) i := by
          intro i hi
          simp only [Pi.add_apply]
          rw [hb (n + 1) le_rfl i (by omega), hv i hi]
          simp only [Pi.add_apply]
          linear_combination F2.add_self ((Λ *ᵥ x) i)
        have hP : (fun g => AgreeBelow n (Λ' *ᵥ g) (b1' (n + 1) + v')) =
            fun g => AgreeBelow n (Λ *ᵥ g) (b1 (n + 1) + v) := by
          funext g
          apply propext
          constructor
          · intro h i hi
            rw [← e1 g i (by omega), ← e2 i hi]
            exact h i hi
          · intro h i hi
            rw [e1 g i (by omega), e2 i hi]
            exact h i hi
        by_cases hex : ∃ g, AgreeBelow n (Λ *ᵥ g) (b1 (n + 1) + v)
        · have hex' : ∃ g, AgreeBelow n (Λ' *ᵥ g) (b1' (n + 1) + v') := by
            rw [show (∃ g, AgreeBelow n (Λ' *ᵥ g) (b1' (n + 1) + v')) =
              ∃ g, (fun g => AgreeBelow n (Λ' *ᵥ g) (b1' (n + 1) + v')) g from rfl, hP]
            exact hex
          have hch : hex'.choose = hex.choose := by
            have key : ∀ (P Q : (G → F2) → Prop) (hp : ∃ g, P g) (hq : ∃ g, Q g), P = Q →
                hp.choose = hq.choose := by
              intro P Q hp hq hPQ
              subst hPQ
              rfl
            exact key _ _ hex' hex hP
          rw [commit_succ_eq_some Λ b1 h1 hex, commit_succ_eq_some Λ' b1' h2 hex']
          refine ⟨by simp, fun w w' hw hw' => ?_⟩
          cases hw
          cases hw'
          intro i hi
          simp only [Pi.add_apply]
          rw [hch, e1 _ i hi, hb (n + 1) le_rfl i hi]
          simp only [Pi.add_apply]
          ring
        · have hex' : ¬ ∃ g, AgreeBelow n (Λ' *ᵥ g) (b1' (n + 1) + v') := by
            rw [show (∃ g, AgreeBelow n (Λ' *ᵥ g) (b1' (n + 1) + v')) =
              ∃ g, (fun g => AgreeBelow n (Λ' *ᵥ g) (b1' (n + 1) + v')) g from rfl, hP]
            exact hex
          rw [commit_succ_eq_none Λ b1 h1 hex, commit_succ_eq_none Λ' b1' h2 hex']
          exact ⟨Iff.rfl, fun _ _ h => by cases h⟩

end CommitShift

open Adaptive

/-- **The staged record models of the branches of an adaptive circuit** (Zhou et al.,
arXiv:2406.17653v2, SI Theorem 10 with feed-forward and SI Definition *decoding strategy*): for
every outcome sequence `h` of the `N` logical measurements, the record model `M h` of the
non-adaptive circuit that `h` dictates, and record models `Ms j h` with matrices `π j` that
truncate it at the stages `j ≤ N`. The truncation at stage `j` is determined by the outcomes
before `j - 1`. -/
structure StagedBranches (Meas G Det ι : Type*) [Fintype Meas] [Fintype G] [Fintype Det]
    [Fintype ι] (N : ℕ) where
  /-- The record model of the circuit of branch `h`. -/
  M : (Fin N → F2) → RecordModel Meas G Det (Fin N) ι
  /-- The truncation at stage `j` of the circuit of branch `h`. -/
  Ms : ℕ → (Fin N → F2) → RecordModel Meas G Det (Fin N) ι
  /-- The matrices reading the records of the stages off the full record. -/
  π : ℕ → Matrix Meas Meas F2
  /-- `Ms j h` is the truncation of `M h` at stage `j`. -/
  trunc : ∀ h, ∀ j ≤ N, (M h).IsTruncation (Ms j h) (π j) j
  /-- The truncation at stage `j` is determined by the outcomes before `j - 1`. -/
  causal : ∀ j h h', PrefixEq (j - 1) h h' → Ms j h = Ms j h'

open Classical in
/-- A witness of a predicate if there is one, and `0` otherwise. (2406.17653 SI, proof of
Theorem 10: the frame repair) -/
noncomputable def chooseOr {α : Type*} [Zero α] (P : α → Prop) : α :=
  if hr : ∃ r, P r then hr.choose else 0

/-- The witness chosen by `AFT.chooseOr` satisfies the predicate. (2406.17653 SI, proof of
Theorem 10) -/
theorem chooseOr_spec {α : Type*} [Zero α] {P : α → Prop} (hex : ∃ r, P r) : P (chooseOr P) := by
  rw [chooseOr, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec

namespace StagedBranches

variable {Meas G Det ι : Type*} [Fintype Meas] [Fintype G] [DecidableEq G] [Fintype Det]
  [Fintype ι] [DecidableEq ι] {N : ℕ} (S : StagedBranches Meas G Det ι N)

/-- The frame matrix of branch `h`, row `i` read off the truncation at stage `i + 1`.
(2406.17653 SI, the matrix `Λ`) -/
def frameMat (h : Fin N → F2) : Matrix (Fin N) G F2 :=
  Matrix.of fun i g => (S.Ms (i.val + 1) h).frameLogical i g

/-- The partial decoding of stage `j` of branch `h`: the decoded output of the truncation at
stage `j` with its minimum-weight decoder. (2406.17653 SI Definition *decoding strategy*) -/
noncomputable def stagePartial (h : Fin N → F2) (e : Finset ι) (g : G → F2) (j : ℕ) : Fin N → F2 :=
  (S.Ms j h).decodedOut (S.Ms j h).problem.minWeightDecoder.decode
    ((S.Ms j h).record g (F2.indicator e))

/-- The ideal outcomes of branch `h`. (2406.17653 SI Theorem 10) -/
def ideal (h : Fin N → F2) (g : G → F2) (i : Fin N) : F2 :=
  ((S.Ms (i.val + 1) h).out *ᵥ ((S.Ms (i.val + 1) h).ref + (S.Ms (i.val + 1) h).frame *ᵥ g)) i

/-- The committed outcomes of branch `h`: outcome `i` is the value committed at stage `i + 1`,
and `0` if the consistency step aborts. (2406.17653 SI Definition *decoding strategy*) -/
noncomputable def dec (h : Fin N → F2) (e : Finset ι) (g : G → F2) (i : Fin N) : F2 :=
  ((commit (S.frameMat h) (S.stagePartial h e g) (i.val + 1)).map fun v => v i).getD 0

/-- Stage `k` of branch `h` fails: the minimum-weight decoder of the truncation at stage `k + 1`
leaves a logical fault configuration. (2406.17653 SI Lemma *logical_error_weight*) -/
def fail (k : ℕ) (h : Fin N → F2) (e : Finset ι) : Prop :=
  (S.Ms (k + 1) h).problem.L *ᵥ (F2.indicator e + (S.Ms (k + 1) h).problem.minWeightDecoder.decode
    ((S.Ms (k + 1) h).problem.H *ᵥ F2.indicator e)) ≠ 0

/-- The frame repair after the stages before `k`: a frame whose ideal outcomes agree below `k`
with the committed outcomes of the zero frame. (2406.17653 SI, proof of Theorem 10) -/
noncomputable def repair (k : ℕ) (e : Finset ι) (h : Fin N → F2) : G → F2 :=
  chooseOr fun r => PrefixEq k (S.dec h e 0) (S.ideal h r)

variable {S}

omit [DecidableEq G] [DecidableEq ι] in
/-- The frame part of the record of a truncation. (2406.17653 SI Definition *decoding
strategy*) -/
theorem π_frame (h : Fin N → F2) {j : ℕ} (hj : j ≤ N) (g : G → F2) :
    S.π j *ᵥ ((S.M h).frame *ᵥ g) = (S.Ms j h).frame *ᵥ g ∧
      S.π j *ᵥ (S.M h).ref = (S.Ms j h).ref := by
  have hr := (S.trunc h j hj).record
  have h0 := hr 0 0
  simp only [RecordModel.record, mulVec_zero, add_zero] at h0
  have hg := hr g 0
  simp only [RecordModel.record, mulVec_zero, add_zero, mulVec_add, h0] at hg
  exact ⟨add_left_cancel hg, h0⟩

omit [DecidableEq G] [DecidableEq ι] in
/-- The outputs of the truncation at stage `j` agree below `j` with those of the circuit on the
ideal records. (2406.17653 SI Definition *decoding strategy*) -/
theorem out_ideal_agree (h : Fin N → F2) {j : ℕ} (hj : j ≤ N) (g : G → F2) :
    AgreeBelow j ((S.Ms j h).out *ᵥ ((S.Ms j h).ref + (S.Ms j h).frame *ᵥ g))
      ((S.M h).out *ᵥ ((S.M h).ref + (S.M h).frame *ᵥ g)) := by
  have ho := (S.trunc h j hj).out ((S.M h).ref + (S.M h).frame *ᵥ g)
  rwa [mulVec_add, (π_frame h hj g).1, (π_frame h hj g).2] at ho

omit [DecidableEq G] [DecidableEq ι] in
/-- The frame images of the truncation at stage `j` agree below `j` with those of the circuit.
(2406.17653 SI, the matrix `Λ`) -/
theorem frameLogical_agree (h : Fin N → F2) {j : ℕ} (hj : j ≤ N) (g : G → F2) :
    AgreeBelow j ((S.Ms j h).frameLogical *ᵥ g) ((S.M h).frameLogical *ᵥ g) := by
  have ho := (S.trunc h j hj).out ((S.M h).frame *ᵥ g)
  rw [(π_frame h hj g).1] at ho
  simpa only [RecordModel.frameLogical, mulVec_mulVec] using ho

omit [DecidableEq G] [DecidableEq ι] in
/-- The frame matrix read off the truncations is the frame matrix of the circuit.
(2406.17653 SI, the matrix `Λ`) -/
theorem frameMat_eq (h : Fin N → F2) : S.frameMat h = (S.M h).frameLogical := by
  classical
  ext i c
  have := frameLogical_agree (S := S) h (j := i.val + 1) (by omega) (Pi.single c (1 : F2)) i
    (by omega)
  simpa only [mulVec_single_one, Matrix.col_apply, frameMat, Matrix.of_apply] using this

omit [DecidableEq G] [DecidableEq ι] in
/-- The ideal outcomes are the ideal outputs of the circuit. (2406.17653 SI Theorem 10) -/
theorem ideal_eq (h : Fin N → F2) (g : G → F2) :
    S.ideal h g = (S.M h).out *ᵥ ((S.M h).ref + (S.M h).frame *ᵥ g) := by
  funext i
  exact out_ideal_agree h (j := i.val + 1) (by omega) g i (by omega)

omit [DecidableEq G] in
/-- The partial decoding of stage `j` depends on the frame through the frame image.
(2406.17653 SI Definition *decoding strategy*) -/
theorem stagePartial_eq (h : Fin N → F2) (e : Finset ι) (g : G → F2) (j : ℕ) :
    S.stagePartial h e g j = S.stagePartial h e 0 j + (S.Ms j h).frameLogical *ᵥ g := by
  simp only [stagePartial, RecordModel.decodedOut, RecordModel.det_record, RecordModel.out_record]
  rw [show g = 0 + g from (zero_add g).symm, RecordModel.out_ref_frame_add, zero_add]
  abel

omit [DecidableEq G] in
/-- A stage that does not fail decodes correctly up to a frame image. (2406.17653 SI Lemma
*logical_error_weight*) -/
theorem stagePartial_agree (h : Fin N → F2) (e : Finset ι) (g : G → F2) {j : ℕ} (hj : j ≤ N)
    (hgood : ∀ j', j = j' + 1 → ¬ S.fail j' h e) :
    ∃ c, AgreeBelow j (S.stagePartial h e g j)
      ((S.M h).out *ᵥ ((S.M h).ref + (S.M h).frame *ᵥ g) + S.frameMat h *ᵥ c) := by
  rcases j with _ | j
  · exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  have hg := hgood j rfl
  simp only [fail, ne_eq, not_not] at hg
  obtain ⟨c, hc⟩ := (S.trunc h (j + 1) hj).agreeBelow_decodedOut _ g e hg
  refine ⟨c, ?_⟩
  rw [frameMat_eq]
  have hs : RecordModel.stageOut (S.M h) (S.Ms (j + 1) h) (S.π (j + 1))
      (S.Ms (j + 1) h).problem.minWeightDecoder.decode g e = S.stagePartial h e g (j + 1) := by
    simp only [RecordModel.stageOut, (S.trunc h (j + 1) hj).record, stagePartial]
  rwa [hs] at hc

omit [DecidableEq G] in
/-- The committed outcomes are causal. (2406.17653 SI Theorem 10, feed-forward) -/
theorem dec_causal (e : Finset ι) (g : G → F2) : IsCausal fun h => S.dec h e g := by
  intro i h h' hp
  have hc := commit_shift (S.frameMat h) (S.frameMat h') (S.stagePartial h e g)
    (S.stagePartial h' e g) 0
    (i.val + 1) (fun r hr => ?_) (fun j hj => ?_)
  · simp only [dec]
    cases h1 : commit (S.frameMat h) (S.stagePartial h e g) (i.val + 1) with
    | none => rw [hc.1.1 h1]
    | some v =>
      cases h2 : commit (S.frameMat h') (S.stagePartial h' e g) (i.val + 1) with
      | none => exact absurd (hc.1.2 h2) (by simp [h1])
      | some v' =>
        have := hc.2 v v' h1 h2 i (by omega)
        simp only [mulVec_zero, add_zero] at this
        simp [this]
  · funext c
    simp only [frameMat, Matrix.of_apply]
    rw [S.causal (r.val + 1) h' h (PrefixEq.mono (by omega) hp.symm)]
  · intro q hq
    simp only [mulVec_zero, add_zero, stagePartial]
    rw [S.causal j h' h (PrefixEq.mono (by omega) hp.symm)]

omit [DecidableEq G] [DecidableEq ι] in
/-- The ideal outcomes are causal. (2406.17653 SI Theorem 10, feed-forward) -/
theorem ideal_causal (g : G → F2) : IsCausal fun h => S.ideal h g := by
  intro i h h' hp
  simp only [ideal]
  rw [S.causal (i.val + 1) h h' (PrefixEq.mono (by omega) hp)]

omit [DecidableEq G] in
/-- The committed outcomes of the frame `g` are those of the zero frame shifted by the frame
image, below a stage `k` before which no stage fails. (2406.17653 SI, proof of Theorem 10) -/
theorem dec_shift {k : ℕ} (hk : k ≤ N) (h : Fin N → F2) (e : Finset ι)
    (hgood : ∀ i < k, ¬ S.fail i h e) (g : G → F2) :
    PrefixEq k (S.dec h e g) (S.dec h e 0 + S.frameMat h *ᵥ g) ∧
      ∃ r, PrefixEq k (S.dec h e 0) (S.ideal h r) := by
  have hstage : ∀ j ≤ k, ∃ c, AgreeBelow j (S.stagePartial h e 0 j)
      ((S.M h).out *ᵥ ((S.M h).ref + (S.M h).frame *ᵥ 0) + S.frameMat h *ᵥ c) := by
    intro j hj
    exact stagePartial_agree h e 0 (by omega) fun j' hj' => hgood j' (by omega)
  obtain ⟨bk, hbk, c, hc⟩ := commit_spec _ _ _ k hstage
  have hsome : ∀ i : Fin N, i.val < k → ∃ v, commit (S.frameMat h) (S.stagePartial h e 0)
      (i.val + 1) = some v ∧ v i = bk i := by
    intro i hi
    obtain ⟨v, hv, -⟩ := commit_spec _ _ _ (i.val + 1) fun j hj => hstage j (by omega)
    exact ⟨v, hv, (commit_agree_of_le _ _ (by omega) hv hbk i (by omega)).symm⟩
  constructor
  · intro i hi
    obtain ⟨v, hv, -⟩ := hsome i hi
    have hc' := commit_shift (S.frameMat h) (S.frameMat h) (S.stagePartial h e 0)
      (S.stagePartial h e g) g
      (i.val + 1) (fun _ _ => rfl) (fun j hj => ?_)
    · cases h2 : commit (S.frameMat h) (S.stagePartial h e g) (i.val + 1) with
      | none => exact absurd (hc'.1.2 h2) (by simp [hv])
      | some v' =>
        have := hc'.2 v v' hv h2 i (by omega)
        simp only [dec, h2, hv, Option.map_some, Option.getD_some, Pi.add_apply]
        simpa using this
    · intro q hq
      rw [stagePartial_eq h e g j, Pi.add_apply, Pi.add_apply, frameMat_eq]
      rw [frameLogical_agree h (by omega) g q hq]
  · refine ⟨c, fun i hi => ?_⟩
    obtain ⟨v, hv, hvb⟩ := hsome i hi
    simp only [dec, hv, Option.map_some, Option.getD_some]
    rw [hvb, hc i hi, ideal_eq, frameMat_eq,
      show c = 0 + c from (zero_add c).symm, RecordModel.out_ref_frame_add, zero_add]

/-- **The branch runs of the staged record models** (Zhou et al., arXiv:2406.17653v2, SI
Theorem 10 with feed-forward and SI Definition *decoding strategy*). -/
noncomputable def branchRuns (S : StagedBranches Meas G Det ι N) :
    BranchRuns N F2 (Finset ι) (G → F2) where
  ideal := S.ideal
  dec := S.dec
  fail := S.fail
  repair := S.repair
  ideal_causal := ideal_causal
  dec_causal := dec_causal
  fail_prefix k h h' e hp hf := by
    simp only [fail] at hf ⊢
    rwa [S.causal (k + 1) h' h (PrefixEq.mono (by omega) hp.symm)]
  repair_prefix k e h h' hp := by
    have hP : (fun r => PrefixEq k (S.dec h e 0) (S.ideal h r)) =
        fun r => PrefixEq k (S.dec h' e 0) (S.ideal h' r) := by
      funext r
      apply propext
      have hd : ∀ i : Fin N, i.val < k → S.dec h e 0 i = S.dec h' e 0 i :=
        fun i hi => dec_causal e 0 i h h' (PrefixEq.mono (by omega) hp)
      have hi : ∀ i : Fin N, i.val < k → S.ideal h r i = S.ideal h' r i :=
        fun i hi => ideal_causal r i h h' (PrefixEq.mono (by omega) hp)
      constructor
      · intro H i hik
        rw [← hd i hik, ← hi i hik]
        exact H i hik
      · intro H i hik
        rw [hd i hik, hi i hik]
        exact H i hik
    simp only [repair]
    rw [hP]
  couple k hk h e hgood g := by
    obtain ⟨hshift, hex⟩ := dec_shift hk h e hgood g
    have hr : PrefixEq k (S.dec h e 0) (S.ideal h (S.repair k e h)) := chooseOr_spec hex
    intro i hi
    rw [hshift i hi, Pi.add_apply, hr i hi, ideal_eq, ideal_eq, add_comm g,
      RecordModel.out_ref_frame_add, frameMat_eq, Pi.add_apply]

/-- **SI Theorem 10 with feed-forward for staged record models** (Zhou et al.,
arXiv:2406.17653v2, SI Theorem 10 with SI Definition *decoding strategy*): if the decoding
problem of every truncation of every branch has distance `d` relative to fault weight `t` and
degree at most `48 c r`, then under local stochastic noise of rate `p` below
`121/144 · p₀`, `p₀ = (96 e c r)^{-2}`, the law of the committed outcomes of the adaptive circuit
is within `N · |ι| / (4 e c r) · (p/p₀)^{⌈d/t⌉/2}` of the ideal law in total variation. -/
theorem tvDist_le_zhou {d t c r : ℕ} (hc : 1 ≤ c) (hr : 1 ≤ r) (hd : 0 < d) (ht : 0 < t)
    (hspread : ∀ j h, ∀ f : ι → F2, (S.Ms j h).problem.IsLogical f → d ≤ t * hammingNorm f)
    (hdeg : ∀ j h, ∀ v : ι, ((S.Ms j h).problem.adjGraph.neighborFinset v).card ≤ 48 * c * r)
    {w : Finset ι → ℝ} {p : ℝ} (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p)
    (hp : p < (121 / 144 : ℝ) * zhouThreshold c r) :
    tvDist (S.branchRuns.noisyLaw w) S.branchRuns.idealLaw ≤
      N * ((Fintype.card ι : ℝ) / (4 * Real.exp 1 * (c : ℝ) * (r : ℝ)) *
        (p / zhouThreshold c r) ^ ((((d + t - 1) / t : ℕ) : ℝ) / 2)) := by
  classical
  refine S.branchRuns.tvDist_le_uniform hw.nonneg hw.sum_eq_one fun k _ h => ?_
  have := RecordModel.prob_fail_le_zhou (S.Ms (k + 1) h) hc hr hd ht (hspread _ h) (hdeg _ h)
    (S.Ms (k + 1) h).problem.isMinWeight_minWeightDecoder hw hp0 hp
  refine le_trans (le_of_eq ?_) this
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext Φ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

end StagedBranches

end AFT
