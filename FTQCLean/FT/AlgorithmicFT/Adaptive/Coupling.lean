/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AlgorithmicFT.Decoder.Stages

/-!
# Adaptive circuits: committed outcomes steer later stages, union bound over the realized branch

Zhou et al., arXiv:2406.17653v2, SI Theorem 10 in its feed-forward form (SI Definition *decoding
strategy* and the proof of SI Theorem 10): the logical outcomes are committed one stage at a time,
and the circuit run after stage `k` (which blocks are measured, which gates follow) depends on the
outcomes committed before. Blocks that are not measured at a stage continue to carry their quantum
state. The proof in the source is a union bound over clusters "of the decoding graph `Ξ|_j` of the
realized branch". This file makes that step precise.

## The model

A run of the adaptive circuit is described through its **branches**: for every sequence
`h : Fin N → O` of stage outcomes, the non-adaptive circuit obtained by making the choices that `h`
dictates. Stage `i` of branch `h` depends only on `h` below `i` (causality). For each branch the
data are those of the non-adaptive staged theory (`FT/AlgorithmicFT/Decoder/Stages.lean`,
`FT/AlgorithmicFT/Decoder/StageModels.lean`):

* `ideal h g`: the ideal outcomes of the branch circuit, for the frame variables `g`;
* `dec h e g`: the outcomes committed by the staged decoder for the faults `e` and the frame `g`;
* `fail k h e`: stage `k` of the branch fails (a logical failure of its truncated decoding
  problem); it depends on the faults only, not on the frame;
* `repair k e h`: the frame repair after the stages before `k`; if no stage before `k` fails, the
  committed outcomes agree below `k` with the ideal outcomes of the repaired frame (`couple`).

The frame variables `g` are uniform on a finite group `G` shared by all branches, the faults have
a distribution `w` independent of `g`. The **adaptive run** chooses the branch from its own
outcomes: the committed outcomes are the fixed point `x = dec x e g`, the ideal outcomes the fixed
point `y = ideal y g` (`AFT.Adaptive.realize`).

## Main results

* `AFT.Adaptive.realize_eq_iff`: the realized outcome sequence is `o` iff branch `o` produces `o`;
  so the law of the adaptive run at `o` is the law of the non-adaptive circuit of branch `o` at `o`
  (`AFT.Adaptive.BranchRuns.noisyLaw_eq_branch`, `AFT.Adaptive.BranchRuns.idealLaw_eq_branch`).
* `AFT.Adaptive.BranchRuns.card_good_le`: **the coupling on the realized branch**: for a fixed
  fault set, the frame repair `g ↦ g + repair k e (dec e g)` is injective on the shots whose stages
  before `k` succeed, although the repair depends on the realized branch.
* `AFT.Adaptive.BranchRuns.stageFailProb_le`: the probability that stage `k` fails **on the
  realized branch** while the stages before it succeed is at most the largest failure probability
  of stage `k` over all fixed branches.
* `AFT.Adaptive.BranchRuns.tvDist_le`: **SI Theorem 10 with feed-forward**: the law of the
  committed outcomes is within `∑_{k < N} ε_k` of the ideal law in total variation, if stage `k`
  fails with probability at most `ε_k` on every fixed branch.
* `AFT.Adaptive.BranchRuns.decRun_const`: without feed-forward the run is the single circuit.

**Scope restriction (branch runs given):** the branch runs are hypotheses of this file. They are
constructed from staged record models in `FT/AlgorithmicFT/Adaptive/BranchStages.lean`, and for
circuits in which some blocks are measured transversally at an intermediate layer while others
continue, in the sector record model, in `FT/AlgorithmicFT/Adaptive/MidStages.lean`; deriving them
from the stabilizer simulation of such a circuit is not done. See
`docs/paper-gaps/zhou24_aft_adaptivity.tex`.
-/

open Finset
open ComposableFT (tvDist)

namespace AFT

namespace Adaptive

variable {N : ℕ} {O : Type*}

/-- Two outcome sequences agree on the stages below `k` (Zhou et al., arXiv:2406.17653v2, SI
Definition *decoding strategy*: the outcomes committed before stage `k`). -/
def PrefixEq (k : ℕ) (h h' : Fin N → O) : Prop :=
  ∀ i : Fin N, i.val < k → h i = h' i

namespace PrefixEq

variable {k : ℕ} {h h' h'' : Fin N → O}

/-- Agreement below `k` is reflexive. (2406.17653 SI, decoding strategy) -/
theorem refl (k : ℕ) (h : Fin N → O) : PrefixEq k h h := fun _ _ => rfl

/-- Agreement below `k` is symmetric. (2406.17653 SI, decoding strategy) -/
theorem symm (H : PrefixEq k h h') : PrefixEq k h' h := fun i hi => (H i hi).symm

/-- Agreement below `k` is transitive. (2406.17653 SI, decoding strategy) -/
theorem trans (H : PrefixEq k h h') (H' : PrefixEq k h' h'') : PrefixEq k h h'' :=
  fun i hi => (H i hi).trans (H' i hi)

/-- Agreement below `k'` implies agreement below `k ≤ k'`. (2406.17653 SI, decoding strategy) -/
theorem mono {k' : ℕ} (hk : k ≤ k') (H : PrefixEq k' h h') : PrefixEq k h h' :=
  fun i hi => H i (lt_of_lt_of_le hi hk)

/-- Agreement below `N` is equality. (2406.17653 SI, decoding strategy) -/
theorem eq (H : PrefixEq N h h') : h = h' := funext fun i => H i i.isLt

end PrefixEq

/-- **Causality of a branch-indexed family of outcomes** (Zhou et al., arXiv:2406.17653v2, SI
Theorem 10 with feed-forward): the outcome of stage `i` of branch `h` depends only on the
outcomes of `h` before stage `i`, which steered the circuit up to stage `i`. -/
def IsCausal (F : (Fin N → O) → Fin N → O) : Prop :=
  ∀ (i : Fin N) (h h' : Fin N → O), PrefixEq i.val h h' → F h i = F h' i

section Realize

variable [Inhabited O] (F : (Fin N → O) → Fin N → O)

/-- The outcomes of the first `n` stages of the realized branch, padded with `default` (Zhou et
al., arXiv:2406.17653v2, SI Theorem 10 with feed-forward): stage `n` is run on the branch chosen by
the outcomes of the stages before it. -/
def pre : ℕ → Fin N → O
  | 0 => fun _ => default
  | n + 1 => fun j => if j.val = n then F (pre n) j else pre n j

/-- **The realized outcome sequence** of an adaptive run whose branch `h` produces `F h` (Zhou et
al., arXiv:2406.17653v2, SI Theorem 10 with feed-forward): every stage is run on the branch chosen
by the outcomes realized before it. -/
def realize : Fin N → O := pre F N

/-- A later stage does not change the earlier entries. (2406.17653 SI Thm 10, feed-forward) -/
theorem pre_succ_of_ne {n : ℕ} {j : Fin N} (h : j.val ≠ n) : pre F (n + 1) j = pre F n j := by
  change (if j.val = n then F (pre F n) j else pre F n j) = _
  simp [h]

/-- Stage `n` is the output of the branch chosen by the first `n` outcomes. (2406.17653 SI Thm 10,
feed-forward) -/
theorem pre_succ_self {n : ℕ} {j : Fin N} (h : j.val = n) :
    pre F (n + 1) j = F (pre F n) j := by
  change (if j.val = n then F (pre F n) j else pre F n j) = _
  simp [h]

/-- The first `n` outcomes are fixed once computed. (2406.17653 SI Thm 10, feed-forward) -/
theorem prefixEq_pre {n m : ℕ} (hnm : n ≤ m) : PrefixEq n (pre F n) (pre F m) := by
  induction m, hnm using Nat.le_induction with
  | base => exact PrefixEq.refl _ _
  | succ m _ ih =>
    intro j hj
    rw [pre_succ_of_ne F (show j.val ≠ m by omega)]
    exact ih j hj

variable {F}

/-- For a causal family the computed outcomes are those of the branch they choose.
(2406.17653 SI Thm 10, feed-forward) -/
theorem pre_apply_of_lt (hF : IsCausal F) {n : ℕ} {j : Fin N} (hj : j.val < n) :
    pre F n j = F (pre F n) j := by
  have h1 : pre F (j.val + 1) j = pre F n j :=
    prefixEq_pre F (show j.val + 1 ≤ n by omega) j (by omega)
  rw [← h1, pre_succ_self F rfl]
  exact hF j _ _ (prefixEq_pre F (show j.val ≤ n by omega))

/-- **The realized sequence is a fixed point**: each stage outcome is the outcome of that stage on
the realized branch (Zhou et al., arXiv:2406.17653v2, SI Theorem 10 with feed-forward). -/
theorem realize_apply (hF : IsCausal F) (i : Fin N) : realize F i = F (realize F) i :=
  pre_apply_of_lt hF i.isLt

/-- A sequence that agrees with its own branch below `k` agrees with the realized sequence below
`k`. (2406.17653 SI Thm 10, feed-forward) -/
theorem prefixEq_realize_of_fixed (hF : IsCausal F) {x : Fin N → O} {k : ℕ}
    (hx : ∀ i : Fin N, i.val < k → x i = F x i) : PrefixEq k (realize F) x := by
  have key : ∀ n, n ≤ k → PrefixEq n (realize F) x := by
    intro n
    induction n with
    | zero => intro _ i hi; exact absurd hi (Nat.not_lt_zero _)
    | succ n ih =>
      intro hn j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
      · exact ih (by omega) j hj
      · have hp : PrefixEq j.val (realize F) x := by rw [hj]; exact ih (by omega)
        rw [realize_apply hF, hF j _ x hp, ← hx j (by omega)]
  exact key k le_rfl

/-- **The realized sequence is `o` iff branch `o` produces `o`** (Zhou et al.,
arXiv:2406.17653v2, SI Theorem 10 with feed-forward): the event that the adaptive run produces
`o` is the event that the non-adaptive circuit of branch `o` produces `o`. -/
theorem realize_eq_iff (hF : IsCausal F) (o : Fin N → O) : realize F = o ↔ F o = o := by
  constructor
  · rintro rfl
    exact funext fun i => (realize_apply hF i).symm
  · intro h
    exact (prefixEq_realize_of_fixed hF (k := N) fun i _ => (congrFun h i).symm).eq

/-- Without feed-forward the realized sequence is the output of the single branch.
(2406.17653 SI Thm 10) -/
theorem realize_const (x : Fin N → O) : realize (fun _ => x) = x :=
  (realize_eq_iff (fun _ _ _ _ => rfl) x).2 rfl

end Realize

/-- **The branch runs of an adaptive circuit** (Zhou et al., arXiv:2406.17653v2, SI Theorem 10
with feed-forward and SI Definition *decoding strategy*): for every outcome sequence `h`, the
non-adaptive circuit run on the choices `h` dictates, with its ideal outcomes `ideal h g`, its
committed outcomes `dec h e g`, the failure events `fail k h e` of its stages and the frame
repairs `repair k e h` of its consistency steps. See the module docstring. -/
structure BranchRuns (N : ℕ) (O E G : Type*) [AddCommGroup G] where
  /-- The ideal outcomes of branch `h` for the frame `g`. -/
  ideal : (Fin N → O) → G → Fin N → O
  /-- The outcomes of branch `h` committed by the staged decoder, for faults `e` and frame `g`. -/
  dec : (Fin N → O) → E → G → Fin N → O
  /-- Stage `k` of branch `h` fails for the faults `e`. -/
  fail : ℕ → (Fin N → O) → E → Prop
  /-- The frame repair after the stages before `k` of branch `h`. -/
  repair : ℕ → E → (Fin N → O) → G
  /-- Stage `i` of the ideal circuit is steered by the outcomes before `i`. -/
  ideal_causal : ∀ g, IsCausal fun h => ideal h g
  /-- Stage `i` of the committed outcomes is steered by the outcomes before `i`. -/
  dec_causal : ∀ e g, IsCausal fun h => dec h e g
  /-- Stage `k` of a branch is determined by the outcomes before `k`. -/
  fail_prefix : ∀ k h h' e, PrefixEq k h h' → fail k h e → fail k h' e
  /-- The repair after the stages before `k` is determined by the outcomes before `k`. -/
  repair_prefix : ∀ k e h h', PrefixEq k h h' → repair k e h = repair k e h'
  /-- **The non-adaptive staged decoder on each branch**: if no stage before `k` fails, the
  committed outcomes agree below `k` with the ideal outcomes of the repaired frame. -/
  couple : ∀ k ≤ N, ∀ h e, (∀ i < k, ¬ fail i h e) → ∀ g,
    PrefixEq k (dec h e g) (ideal h (g + repair k e h))

namespace BranchRuns

variable {E G : Type*} [AddCommGroup G] [Inhabited O] (B : BranchRuns N O E G)

/-- **The ideal adaptive run** (Zhou et al., arXiv:2406.17653v2, SI Theorem 10 with
feed-forward): every stage is chosen by the ideal outcomes before it. -/
def idealRun (g : G) : Fin N → O := realize fun h => B.ideal h g

/-- **The decoded adaptive run** (Zhou et al., arXiv:2406.17653v2, SI Theorem 10 with
feed-forward): every stage is chosen by the outcomes committed before it. -/
def decRun (e : E) (g : G) : Fin N → O := realize fun h => B.dec h e g

/-- The decoded run is `o` iff branch `o` commits `o`. (2406.17653 SI Thm 10, feed-forward) -/
theorem decRun_eq_iff (e : E) (g : G) (o : Fin N → O) : B.decRun e g = o ↔ B.dec o e g = o :=
  realize_eq_iff (B.dec_causal e g) o

/-- The ideal run is `o` iff branch `o` has the ideal outcomes `o`. (2406.17653 SI Thm 10,
feed-forward) -/
theorem idealRun_eq_iff (g : G) (o : Fin N → O) : B.idealRun g = o ↔ B.ideal o g = o :=
  realize_eq_iff (B.ideal_causal g) o

/-- **The coupling on the realized branch** (Zhou et al., arXiv:2406.17653v2, proof of SI
Theorem 10): if no stage before `k ≤ N` of the realized branch fails, the committed outcomes agree
below `k` with the ideal adaptive run on the repaired frame. The ideal run then makes the same
choices as the decoded one before stage `k`. -/
theorem couple_run {k : ℕ} (hk : k ≤ N) (e : E) (g : G)
    (hgood : ∀ i < k, ¬ B.fail i (B.decRun e g) e) :
    PrefixEq k (B.decRun e g) (B.idealRun (g + B.repair k e (B.decRun e g))) := by
  set x := B.decRun e g
  have hx : ∀ i, x i = B.dec x e g i := realize_apply (B.dec_causal e g)
  have hc := B.couple k hk x e hgood g
  refine (prefixEq_realize_of_fixed (B.ideal_causal _) fun i hi => ?_).symm
  rw [hx i]
  exact hc i hi

open Classical in
/-- **The frame repair is injective on the good shots** (Zhou et al., arXiv:2406.17653v2, proof of
SI Theorem 10, the realized branch): for a fixed fault set `e`, the number of frames whose stages
before `k` succeed and whose committed outcomes satisfy a property `Q` of the outcomes before `k`
is at most the number of frames whose ideal run satisfies `Q`. The repair depends on the realized
branch, but two good frames with the same repaired frame realize the same branch. -/
theorem card_good_le [Fintype G] (e : E) {k : ℕ} (hk : k ≤ N) (Q : (Fin N → O) → Prop)
    (hQ : ∀ h h', PrefixEq k h h' → Q h → Q h') :
    #{g | (∀ i < k, ¬ B.fail i (B.decRun e g) e) ∧ Q (B.decRun e g)} ≤
      #{g | Q (B.idealRun g)} := by
  refine Finset.card_le_card_of_injOn (fun g => g + B.repair k e (B.decRun e g)) ?_ ?_
  · intro g hg
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hg ⊢
    exact hQ _ _ (B.couple_run hk e g hg.1) hg.2
  · intro g₁ hg₁ g₂ hg₂ heq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hg₁ hg₂ heq
    have h1 := B.couple_run hk e g₁ hg₁.1
    have h2 := B.couple_run hk e g₂ hg₂.1
    rw [heq] at h1
    have hr := B.repair_prefix k e _ _ (h1.trans h2.symm)
    rw [hr] at heq
    exact add_right_cancel heq

variable [Fintype E] [Fintype G] [Fintype O]

open Classical in
/-- **The law of the ideal outcomes** of the adaptive circuit (Zhou et al., arXiv:2406.17653v2,
SI Theorem 10 with feed-forward), the frame being uniform. -/
noncomputable def idealLaw (o : Fin N → O) : ℝ :=
  (#{g | B.idealRun g = o} : ℝ) / Fintype.card G

open Classical in
/-- **The law of the committed outcomes** of the adaptive circuit (Zhou et al.,
arXiv:2406.17653v2, SI Theorem 10 with feed-forward), under the fault distribution `w`
independent of the uniform frame. -/
noncomputable def noisyLaw (w : E → ℝ) (o : Fin N → O) : ℝ :=
  ∑ e, w e * ((#{g | B.decRun e g = o} : ℝ) / Fintype.card G)

open Classical in
/-- The probability that stage `k` fails on the realized branch while the stages before it
succeed. (2406.17653 SI Thm 10) -/
noncomputable def stageFailProb (w : E → ℝ) (k : ℕ) : ℝ :=
  ∑ e, w e * ((#{g | (∀ i < k, ¬ B.fail i (B.decRun e g) e) ∧ B.fail k (B.decRun e g) e} : ℝ) /
    Fintype.card G)

open Classical in
/-- The probability that some stage fails on the realized branch. (2406.17653 SI Thm 10) -/
noncomputable def failProb (w : E → ℝ) : ℝ :=
  ∑ e, w e * ((#{g | ∃ i < N, B.fail i (B.decRun e g) e} : ℝ) / Fintype.card G)

open Classical in
omit [Fintype E] [Fintype O] in
/-- **The ideal law at `o` is the law of the branch circuit `o` at `o`** (Zhou et al.,
arXiv:2406.17653v2, SI Theorem 10 with feed-forward). -/
theorem idealLaw_eq_branch (o : Fin N → O) :
    B.idealLaw o = (#{g | B.ideal o g = o} : ℝ) / Fintype.card G := by
  simp only [idealLaw, B.idealRun_eq_iff]

open Classical in
omit [Fintype O] in
/-- **The committed law at `o` is the decoded law of the branch circuit `o` at `o`** (Zhou et al.,
arXiv:2406.17653v2, SI Theorem 10 with feed-forward). -/
theorem noisyLaw_eq_branch (w : E → ℝ) (o : Fin N → O) :
    B.noisyLaw w o = ∑ e, w e * ((#{g | B.dec o e g = o} : ℝ) / Fintype.card G) := by
  simp only [noisyLaw, B.decRun_eq_iff]

open Classical in
omit [AddCommGroup G] [Fintype O] in
/-- Counting the frames with a property, weighted by the faults, frame by frame. -/
theorem sum_mul_card (w : E → ℝ) (p : E → G → Prop) :
    ∑ e, w e * (#{g | p e g} : ℝ) = ∑ g, ∑ e with p e g, w e := by
  simp_rw [Finset.natCast_card_filter, Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp only [mul_ite, mul_one, mul_zero]

open Classical in
omit [Fintype O] in
/-- **The stage bound on the realized branch** (Zhou et al., arXiv:2406.17653v2, proof of SI
Theorem 10, "the union bound runs over the graph of the realized branch"): if stage `k ≤ N` fails
with probability at most `ε` on every fixed branch, it fails on the realized branch, with the
stages before it succeeding, with probability at most `ε`. -/
theorem stageFailProb_le {w : E → ℝ} (hw0 : ∀ e, 0 ≤ w e) {k : ℕ} (hk : k ≤ N) {ε : ℝ}
    (hε : ∀ h, ∑ e with B.fail k h e, w e ≤ ε) : B.stageFailProb w k ≤ ε := by
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  calc B.stageFailProb w k
      ≤ ∑ e, w e * ((#{g | B.fail k (B.idealRun g) e} : ℝ) / Fintype.card G) := by
        refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hw0 e)
        refine div_le_div_of_nonneg_right ?_ hG.le
        exact_mod_cast B.card_good_le e hk (fun h => B.fail k h e)
          fun h h' hh => B.fail_prefix k h h' e hh
    _ = (∑ g, ∑ e with B.fail k (B.idealRun g) e, w e) / Fintype.card G := by
        rw [← sum_mul_card w fun e g => B.fail k (B.idealRun g) e, Finset.sum_div]
        simp only [mul_div_assoc]
    _ ≤ (∑ _g : G, ε) / Fintype.card G :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun g _ => hε _) hG.le
    _ = ε := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp

open Classical in
omit [AddCommGroup G] in
/-- First failing stage: the frames on which some stage below `n` fails are counted by the stage
that fails first. -/
theorem card_exists_le (p : ℕ → G → Prop) (n : ℕ) :
    #{g | ∃ i < n, p i g} ≤ ∑ k ∈ range n, #{g | (∀ i < k, ¬ p i g) ∧ p k g} := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    refine (card_le_card ?_).trans ((card_union_le _ _).trans (Nat.add_le_add_right ih _))
    intro g hg
    simp only [mem_filter, mem_univ, true_and, mem_union] at hg ⊢
    by_cases h : ∃ i < n, p i g
    · exact Or.inl h
    · right
      simp only [not_exists, not_and] at h
      obtain ⟨i, hi, hpi⟩ := hg
      have hin : i = n := by
        by_contra hne
        exact h i (by omega) hpi
      exact ⟨h, hin ▸ hpi⟩

open Classical in
omit [Fintype O] in
/-- **Union bound over the stages** (Zhou et al., arXiv:2406.17653v2, proof of SI Theorem 10):
the probability that some stage fails on the realized branch is at most the sum over the stages of
the probability that this stage is the first to fail. -/
theorem failProb_le_sum {w : E → ℝ} (hw0 : ∀ e, 0 ≤ w e) :
    B.failProb w ≤ ∑ k ∈ range N, B.stageFailProb w k := by
  have hG : (0 : ℝ) ≤ Fintype.card G := Nat.cast_nonneg _
  unfold failProb stageFailProb
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [← Finset.mul_sum, ← Finset.sum_div]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hG) (hw0 e)
  exact_mod_cast card_exists_le (fun i g => B.fail i (B.decRun e g) e) N

open Classical in
omit [AddCommGroup G] [Fintype E] [Inhabited O] in
/-- Summing the counts of a property and an output over the outputs gives the count of the
property. -/
theorem sum_card_and_eq (p : G → Prop) [DecidablePred p] (X : G → Fin N → O) :
    ∑ o, (#{g | p g ∧ X g = o} : ℝ) = #{g | p g} := by
  simp_rw [Finset.natCast_card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hp : p g
  · simp [hp]
  · simp [hp]

open Classical in
omit [AddCommGroup G] [Fintype E] [Inhabited O] in
/-- Summing the counts of an output over the outputs gives the number of frames. -/
theorem sum_card_eq (X : G → Fin N → O) :
    ∑ o, (#{g | X g = o} : ℝ) = Fintype.card G := by
  simp_rw [Finset.natCast_card_filter]
  rw [Finset.sum_comm]
  simp

open Classical in
/-- **Coupling bound for the adaptive run** (Zhou et al., arXiv:2406.17653v2, proof of SI
Theorem 10): the committed law is within the probability that some stage fails on the realized
branch of the ideal law, in total variation. -/
theorem tvDist_le_failProb {w : E → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) :
    tvDist (B.noisyLaw w) B.idealLaw ≤ B.failProb w := by
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  set νg : (Fin N → O) → ℝ := fun o =>
    ∑ e, w e * ((#{g | (∀ i < N, ¬ B.fail i (B.decRun e g) e) ∧ B.decRun e g = o} : ℝ) /
      Fintype.card G)
  set νb : (Fin N → O) → ℝ := fun o =>
    ∑ e, w e * ((#{g | (∃ i < N, B.fail i (B.decRun e g) e) ∧ B.decRun e g = o} : ℝ) /
      Fintype.card G)
  have hsplit : ∀ o, B.noisyLaw w o = νg o + νb o := by
    intro o
    simp only [noisyLaw, νg, νb, ← Finset.sum_add_distrib, ← mul_add, ← add_div]
    refine Finset.sum_congr rfl fun e _ => ?_
    congr 2
    simp_rw [Finset.natCast_card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hb : ∃ i < N, B.fail i (B.decRun e g) e
    · have hg : ¬ ∀ i < N, ¬ B.fail i (B.decRun e g) e := fun hg => by
        obtain ⟨i, hi, hf⟩ := hb
        exact hg i hi hf
      by_cases ho : B.decRun e g = o
      · subst ho; simp [hb, hg]
      · simp [ho]
    · have hg : ∀ i < N, ¬ B.fail i (B.decRun e g) e := fun i hi hf => hb ⟨i, hi, hf⟩
      by_cases ho : B.decRun e g = o
      · subst ho; simp [hb]
      · simp [ho]
  have hνg_le : ∀ o, νg o ≤ B.idealLaw o := by
    intro o
    have hI : B.idealLaw o = ∑ e, w e * ((#{g | B.idealRun g = o} : ℝ) / Fintype.card G) := by
      rw [← Finset.sum_mul, hw1, one_mul]
      rfl
    rw [hI]
    refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hw0 e)
    refine div_le_div_of_nonneg_right ?_ hG.le
    have h := B.card_good_le e le_rfl (fun h => h = o) fun h h' hh hho => hho ▸ hh.symm.eq
    have h2 := (Nat.cast_le (α := ℝ)).2 h
    convert h2
  have hνb0 : ∀ o, 0 ≤ νb o := fun o =>
    Finset.sum_nonneg fun e _ => mul_nonneg (hw0 e) (div_nonneg (Nat.cast_nonneg _) hG.le)
  have hsum : ∀ (p : E → G → Prop) [∀ e, DecidablePred (p e)],
      ∑ o, ∑ e, w e * ((#{g | p e g ∧ B.decRun e g = o} : ℝ) / Fintype.card G) =
        ∑ e, w e * ((#{g | p e g} : ℝ) / Fintype.card G) := by
    intro p _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.mul_sum, ← Finset.sum_div, sum_card_and_eq (p e) (B.decRun e)]
  have hνb : ∑ o, νb o = B.failProb w := by
    refine (hsum fun e g => ∃ i < N, B.fail i (B.decRun e g) e).trans ?_
    rfl
  have hν1 : ∑ o, (νg o + νb o) = 1 := by
    simp_rw [← hsplit]
    unfold noisyLaw
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ← Finset.sum_div, sum_card_eq, div_self hG.ne', mul_one, hw1]
  have hμ1 : ∑ o, B.idealLaw o = 1 := by
    unfold idealLaw
    rw [← Finset.sum_div, sum_card_eq, div_self hG.ne']
  unfold ComposableFT.tvDist
  rw [one_div, inv_mul_eq_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  calc ∑ o, |B.noisyLaw w o - B.idealLaw o|
      ≤ ∑ o, (νb o + (B.idealLaw o - νg o)) := by
        refine Finset.sum_le_sum fun o _ => ?_
        rw [hsplit o, show νg o + νb o - B.idealLaw o = νb o - (B.idealLaw o - νg o) by ring]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (hνb0 o), abs_of_nonneg (sub_nonneg.2 (hνg_le o))]
    _ = B.failProb w * 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hμ1, hνb]
        rw [Finset.sum_add_distrib, hνb] at hν1
        linarith

open Classical in
/-- **Zhou et al., arXiv:2406.17653v2, SI Theorem 10 with feed-forward** (union bound over the
realized branch). Let an adaptive circuit be given by its branch runs: every stage is chosen by
the outcomes committed before it, the faults have a distribution `w` (nonnegative, of total weight
one) independent of the uniform frame, and on every fixed branch the staged decoder satisfies the
non-adaptive coupling `BranchRuns.couple`. If on every fixed branch `h` stage `k < N` fails with
probability at most `ε k`, the law of the committed outcomes of the adaptive run is within
`∑_{k < N} ε k` of the law of the ideal adaptive run (each stage chosen by the ideal outcomes
before it) in total variation. The bound needs no hypothesis on the realized branch, which depends
on the faults: `AFT.Adaptive.BranchRuns.stageFailProb_le` moves the union bound from the realized
branch to the fixed branches.

**Scope restriction (branch runs given):** the branch runs are hypotheses; see the module
docstring and `docs/paper-gaps/zhou24_aft_adaptivity.tex`. -/
theorem tvDist_le {w : E → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {ε : ℕ → ℝ}
    (hε : ∀ k < N, ∀ h, ∑ e with B.fail k h e, w e ≤ ε k) :
    tvDist (B.noisyLaw w) B.idealLaw ≤ ∑ k ∈ range N, ε k :=
  (B.tvDist_le_failProb hw0 hw1).trans ((B.failProb_le_sum hw0).trans
    (Finset.sum_le_sum fun k hk => B.stageFailProb_le hw0 (Finset.mem_range.1 hk).le
      (hε k (Finset.mem_range.1 hk))))

open Classical in
/-- **Uniform form of SI Theorem 10 with feed-forward** (Zhou et al., arXiv:2406.17653v2): with
every stage of every branch failing with probability at most `ε`, the committed law is within
`N ε` of the ideal law. -/
theorem tvDist_le_uniform {w : E → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {ε : ℝ}
    (hε : ∀ k < N, ∀ h, ∑ e with B.fail k h e, w e ≤ ε) :
    tvDist (B.noisyLaw w) B.idealLaw ≤ N * ε := by
  have h := B.tvDist_le hw0 hw1 (ε := fun _ => ε) hε
  rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h

omit [Fintype E] [Fintype G] [Fintype O] in
/-- **Without feed-forward the adaptive run is the single circuit** (Zhou et al.,
arXiv:2406.17653v2, SI Theorem 10): when the committed outcomes do not depend on the branch, the
decoded run is the committed outcome of the circuit. -/
theorem decRun_const (hB : ∀ h h' e g, B.dec h e g = B.dec h' e g) (h₀ : Fin N → O) (e : E)
    (g : G) : B.decRun e g = B.dec h₀ e g := by
  have hc : (fun h => B.dec h e g) = fun _ => B.dec h₀ e g := funext fun h => hB h h₀ e g
  rw [decRun, hc, realize_const]

omit [Fintype E] [Fintype G] [Fintype O] in
/-- Without feed-forward the ideal run is the ideal outcome of the single circuit.
(2406.17653 SI Thm 10) -/
theorem idealRun_const (hB : ∀ h h' g, B.ideal h g = B.ideal h' g) (h₀ : Fin N → O) (g : G) :
    B.idealRun g = B.ideal h₀ g := by
  have hc : (fun h => B.ideal h g) = fun _ => B.ideal h₀ g := funext fun h => hB h h₀ g
  rw [idealRun, hc, realize_const]

end BranchRuns

end Adaptive

end AFT
