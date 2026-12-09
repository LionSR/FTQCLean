/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AFTMidBorn

/-!
# Born-rule laws of adaptive surface-code circuits with mid-circuit measurements

Zhou et al., arXiv:2406.17653v2, SI Theorem 10 with feed-forward, SI Definition *decoding
strategy* and SI Theorem 11, for the adaptive surface-code programs `AFT.SurfaceMidProgram` of
`FT/AFTMidSurface.lean`. There, the outcome law of every branch is the law of the sector record
model (`AFT.SurfaceMidProgram.tvDist_le`). Here both laws are Born-rule laws of the physical
circuits of the branches, as `FT/AFTMidBorn.lean` does for one fixed circuit.

## The adaptive process

For every outcome sequence `h`, the physical circuit of branch `h`
(`AFT.SurfaceMidProgram.circ`, `AFT.SurfaceMidProgram.phys`) applies the layers `P.layer h`; the
layer at time `n` depends only on the outcomes measured before `n`. Its fault-free Born-rule
record gives the law `idealBranch h` of the ideal logical outcomes, and its Born-rule record
under the faults, decoded stage by stage, gives the law `noisyBranch w h` of the committed
outcomes. The adaptive process draws the outcomes one stage at a time, the next layers chosen
from the outcomes already committed; its law at `o` is the law of the branch `o` at `o`
(`idealLaw`, `noisyLaw`). That this is the law of the staged process (`idealLaw_prefix`,
`noisyLaw_prefix`: the probability of every prefix is the Born-rule probability of that prefix
in the circuit of the branch) needs that the Born-rule law of the first `n + 1` outcomes of a
branch depends only on the outcomes before stage `n` (`IdealPrefixCausal`). For the committed
outcomes this follows (`noisyBranch_causal`).

## The reference record

The physical record has a reference record and one frame variable for every random measurement;
the sector model has neither. The proof never compares them: the committed outcomes of a
Born-rule record `u` flipped by the faults `Φ` are the committed outcomes of the sector model of
the zero frame shifted by the ideal outcomes of `u` (`bornDec_eq`), so the committed law of a
branch is the push-forward of its ideal law (`noisyBranch_eq`). On a branch where no stage fails,
the shift is by the ideal outcomes of a frame of the sector model, which are the record flips of
a `Z`-type stabilizer of the input and leave the ideal Born-rule law unchanged
(`idealBranch_add_ideal`).

## Main results

* `AFT.commit_add`: the consistency step commutes with any common shift of the partial
  decodings.
* `AFT.Adaptive.sum_prefixEq_self_eq`, `AFT.Adaptive.sum_self_eq_one`: the diagonal of a causal
  family of laws is the law of the staged process.
* `AFT.SurfaceMidProgram.bornDec_eq`, `AFT.SurfaceMidProgram.noisyBranch_eq`: the committed
  outcomes and their law in terms of the ideal outcomes.
* `AFT.SurfaceMidProgram.tvDist_born_le`: **SI Theorem 10 with feed-forward for the Born-rule
  laws of adaptive surface-code circuits with mid-circuit measurements**, with `N` stages and
  `p ≤ 3.8 · 10⁻⁸`.

**Scope restriction (no-signalling hypothesis, deferred idle measurement, noise model):** the
causality of the Born-rule laws of the ideal outcomes of the branches is a hypothesis here
(`AFT.SurfaceMidProgram.IdealPrefixCausal`); it is proved in
`FTQCLean/FT/AFTMidAdaptiveCausal.lean` (`idealPrefixCausal`, `tvDist_born_le_adaptive`).
The transversal measurement of a block is performed
at the end of the circuit of its branch, the block being idle and noiseless after its measurement
time; single-qubit faults between layers, pivot readout errors and ideal syndrome extraction. See
`docs/paper-gaps/zhou_aft_adaptivity.tex` and `docs/paper-gaps/zhou_aft_frame_model.tex`.
-/

open Finset Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace AFT

section CommitAdd

variable {G : Type*} [Fintype G] {N : ℕ}

/-- **The consistency step commutes with any common shift of the partial decodings** (Zhou et
al., arXiv:2406.17653v2, SI Definition *decoding strategy*): if the partial decodings `b1'` agree
below each stage with `b1 + y`, the consistency step aborts for both or for neither, and the
committed values agree below the stage up to `y`. The shift `y` need not be a frame image. -/
theorem commit_add (Λ : Matrix (Fin N) G F2) (b1 b1' : ℕ → Fin N → F2) (y : Fin N → F2)
    (n : ℕ) (hb : ∀ j ≤ n, AgreeBelow j (b1' j) (b1 j + y)) :
    (commit Λ b1 n = none ↔ commit Λ b1' n = none) ∧
      ∀ v v', commit Λ b1 n = some v → commit Λ b1' n = some v' →
        AgreeBelow n v' (v + y) := by
  induction n with
  | zero =>
    refine ⟨by simp [commit], fun _ _ _ _ i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun j hj => hb j (by omega))
    cases h1 : commit Λ b1 n with
    | none =>
      have h2 : commit Λ b1' n = none := ih1.1 h1
      rw [commit_succ_eq_none_of_none Λ b1 h1, commit_succ_eq_none_of_none Λ b1' h2]
      exact ⟨Iff.rfl, fun _ _ h => by cases h⟩
    | some v =>
      cases h2 : commit Λ b1' n with
      | none => exact absurd (ih1.2 h2) (by simp [h1])
      | some v' =>
        have hv := ih2 v v' h1 h2
        have e2 : ∀ i : Fin N, i.val < n → (b1' (n + 1) + v') i = (b1 (n + 1) + v) i := by
          intro i hi
          simp only [Pi.add_apply]
          rw [hb (n + 1) le_rfl i (by omega), hv i hi]
          simp only [Pi.add_apply]
          linear_combination F2.add_self (y i)
        have hP : (fun g => AgreeBelow n (Λ *ᵥ g) (b1' (n + 1) + v')) =
            fun g => AgreeBelow n (Λ *ᵥ g) (b1 (n + 1) + v) := by
          funext g
          apply propext
          constructor
          · intro h i hi
            rw [← e2 i hi]
            exact h i hi
          · intro h i hi
            rw [e2 i hi]
            exact h i hi
        by_cases hex : ∃ g, AgreeBelow n (Λ *ᵥ g) (b1 (n + 1) + v)
        · have hex' : ∃ g, AgreeBelow n (Λ *ᵥ g) (b1' (n + 1) + v') := by
            rw [show (∃ g, AgreeBelow n (Λ *ᵥ g) (b1' (n + 1) + v')) =
              ∃ g, (fun g => AgreeBelow n (Λ *ᵥ g) (b1' (n + 1) + v')) g from rfl, hP]
            exact hex
          have hch : hex'.choose = hex.choose := by
            have key : ∀ (P Q : (G → F2) → Prop) (hp : ∃ g, P g) (hq : ∃ g, Q g), P = Q →
                hp.choose = hq.choose := by
              intro P Q hp hq hPQ
              subst hPQ
              rfl
            exact key _ _ hex' hex hP
          rw [commit_succ_eq_some Λ b1 h1 hex, commit_succ_eq_some Λ b1' h2 hex']
          refine ⟨by simp, fun w w' hw hw' => ?_⟩
          cases hw
          cases hw'
          intro i hi
          simp only [Pi.add_apply]
          rw [hch, hb (n + 1) le_rfl i hi]
          simp only [Pi.add_apply]
          ring
        · have hex' : ¬ ∃ g, AgreeBelow n (Λ *ᵥ g) (b1' (n + 1) + v') := by
            rw [show (∃ g, AgreeBelow n (Λ *ᵥ g) (b1' (n + 1) + v')) =
              ∃ g, (fun g => AgreeBelow n (Λ *ᵥ g) (b1' (n + 1) + v')) g from rfl, hP]
            exact hex
          rw [commit_succ_eq_none Λ b1 h1 hex, commit_succ_eq_none Λ b1' h2 hex']
          exact ⟨Iff.rfl, fun _ _ h => by cases h⟩

end CommitAdd

namespace Adaptive

variable {N : ℕ} {O : Type*} [Fintype O] [DecidableEq O]

open Classical in
/-- **The probability of a prefix** (Zhou et al., arXiv:2406.17653v2, SI Theorem 10 with
feed-forward): the weight under `μ` of the outcome sequences that agree with `q` on the first `k`
stages. -/
noncomputable def prefixProb (μ : (Fin N → O) → ℝ) (k : ℕ) (q : Fin N → O) : ℝ :=
  ∑ x with PrefixEq k x q, μ x

/-- **Causality of the laws of the branches** (Zhou et al., arXiv:2406.17653v2, SI Theorem 10
with feed-forward): the law `μ h` of the outcomes of the circuit of branch `h`, restricted to the
first `n + 1` outcomes, depends only on the outcomes of `h` before stage `n`, which steered the
circuit up to the measurement of outcome `n`. -/
def LawCausal (μ : (Fin N → O) → (Fin N → O) → ℝ) : Prop :=
  ∀ (n : ℕ) (h h' : Fin N → O), PrefixEq n h h' → ∀ q,
    prefixProb (μ h) (n + 1) q = prefixProb (μ h') (n + 1) q

/-- Agreement below `n + 1` with `h` changed at stage `n` to `a`. (2406.17653 SI Thm 10,
feed-forward) -/
theorem prefixEq_succ_update_iff {n : ℕ} (hn : n < N) (o h : Fin N → O) (a : O) :
    PrefixEq (n + 1) o (Function.update h ⟨n, hn⟩ a) ↔ PrefixEq n o h ∧ o ⟨n, hn⟩ = a := by
  constructor
  · intro H
    refine ⟨fun i hi => ?_, ?_⟩
    · have := H i (by omega)
      rwa [Function.update_of_ne (fun e => by rw [e] at hi; exact absurd hi (lt_irrefl _))] at this
    · have := H ⟨n, hn⟩ (by simp)
      rwa [Function.update_self] at this
  · rintro ⟨H, ha⟩ i hi
    by_cases hin : i.val = n
    · have hi' : i = ⟨n, hn⟩ := Fin.ext hin
      subst hi'
      rw [Function.update_self, ha]
    · rw [Function.update_of_ne (fun e => hin (by rw [e]))]
      exact H i (by omega)

open Classical in
/-- Splitting the sequences that agree with `h` below `n < N` by their outcome at stage `n`.
(2406.17653 SI Thm 10, feed-forward) -/
theorem sum_prefixEq_split (f : (Fin N → O) → ℝ) {n : ℕ} (hn : n < N) (h : Fin N → O) :
    ∑ o with PrefixEq n o h, f o =
      ∑ a : O, ∑ o with PrefixEq (n + 1) o (Function.update h ⟨n, hn⟩ a), f o := by
  simp_rw [Finset.sum_filter, prefixEq_succ_update_iff hn]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ => ?_
  by_cases ho : PrefixEq n o h
  · rw [ite_eq_left ho, Finset.sum_eq_single (o ⟨n, hn⟩)]
    · simp [ho]
    · intro b _ hb
      exact ite_eq_right fun H : _ ∧ _ => hb H.2.symm
    · simp
  · simp [ho]

open Classical in
/-- **The tower identity for a causal family of laws** (Zhou et al., arXiv:2406.17653v2, SI
Theorem 10 with feed-forward): the weight of the adaptive law `o ↦ μ o o` on the sequences that
agree with `h` on the first `k ≤ N` stages is the probability, under the law of the circuit of
branch `h`, that its first `k` outcomes are those of `h`. -/
theorem sum_prefixEq_self {μ : (Fin N → O) → (Fin N → O) → ℝ} (hμ : LawCausal μ) :
    ∀ k ≤ N, ∀ h : Fin N → O,
      ∑ o with PrefixEq (N - k) o h, μ o o = prefixProb (μ h) (N - k) h := by
  intro k
  induction k with
  | zero =>
    intro _ h
    have hf : (univ.filter fun o : Fin N → O => PrefixEq (N - 0) o h) = {h} := by
      ext o
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Nat.sub_zero]
      exact ⟨fun H => H.eq, fun H => H ▸ PrefixEq.refl _ _⟩
    rw [hf, prefixProb, hf, Finset.sum_singleton, Finset.sum_singleton]
  | succ k ih =>
    intro hk h
    have hn : N - (k + 1) < N := by omega
    have hn1 : N - (k + 1) + 1 = N - k := by omega
    rw [sum_prefixEq_split _ hn h, prefixProb, sum_prefixEq_split _ hn h]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hp : PrefixEq (N - (k + 1)) (Function.update h ⟨N - (k + 1), hn⟩ a) h :=
      ((prefixEq_succ_update_iff hn _ h a).1 (PrefixEq.refl _ _)).1
    have h1 := ih (by omega) (Function.update h ⟨N - (k + 1), hn⟩ a)
    rw [← hn1] at h1
    rw [h1, hμ _ _ _ hp]
    rfl

open Classical in
/-- **The marginals of the adaptive law** (Zhou et al., arXiv:2406.17653v2, SI Theorem 10 with
feed-forward): for a causal family of laws, the probability that the adaptive run produces the
first `k ≤ N` outcomes of `h` is the probability of those outcomes in the circuit of branch `h`
(of any branch continuing them). -/
theorem sum_prefixEq_self_eq {μ : (Fin N → O) → (Fin N → O) → ℝ} (hμ : LawCausal μ) {k : ℕ}
    (hk : k ≤ N) (h : Fin N → O) :
    ∑ o with PrefixEq k o h, μ o o = prefixProb (μ h) k h := by
  have := sum_prefixEq_self hμ (N - k) (by omega) h
  rwa [show N - (N - k) = k by omega] at this

/-- **The adaptive law of a causal family of laws is a probability law** (Zhou et al.,
arXiv:2406.17653v2, SI Theorem 10 with feed-forward). -/
theorem sum_self_eq_one [Inhabited O] {μ : (Fin N → O) → (Fin N → O) → ℝ} (hμ : LawCausal μ)
    (h1 : ∀ h, ∑ x, μ h x = 1) : ∑ o, μ o o = 1 := by
  classical
  have := sum_prefixEq_self_eq hμ (Nat.zero_le N) (fun _ => default)
  simp only [prefixProb] at this
  have hf : (univ.filter fun x : Fin N → O => PrefixEq 0 x fun _ => default) = univ :=
    Finset.filter_true_of_mem fun _ _ _ hi => absurd hi (Nat.not_lt_zero _)
  rw [hf] at this
  rw [this, h1]

variable [Inhabited O]

/-- The sequence cut after the first `k` stages. -/
def cut (k : ℕ) (x : Fin N → O) : Fin N → O := fun i => if i.val < k then x i else default

theorem prefixEq_cut (k : ℕ) (x : Fin N → O) : PrefixEq k x (cut k x) := fun i hi => by
  simp [cut, hi]

theorem cut_eq_iff {k : ℕ} (x r : Fin N → O) : cut k x = r ↔ cut k r = r ∧ PrefixEq k x r := by
  constructor
  · rintro rfl
    refine ⟨funext fun i => ?_, prefixEq_cut k x⟩
    simp only [cut]
    split_ifs <;> rfl
  · rintro ⟨hr, H⟩
    rw [← hr]
    funext i
    simp only [cut]
    split_ifs with hi
    · exact H i hi
    · rfl

open Classical in
/-- **Expectations of functions of a prefix** (Zhou et al., arXiv:2406.17653v2, SI Theorem 10
with feed-forward): two laws with the same probabilities of the prefixes of length `k` give the
same expectation to every function of the first `k` outcomes. -/
theorem sum_mul_eq_of_prefixProb {μ μ' : (Fin N → O) → ℝ} {k : ℕ}
    (hμ : ∀ q, prefixProb μ k q = prefixProb μ' k q) (F : (Fin N → O) → ℝ)
    (hF : ∀ x x', PrefixEq k x x' → F x = F x') :
    ∑ x, μ x * F x = ∑ x, μ' x * F x := by
  have key : ∀ ν : (Fin N → O) → ℝ,
      ∑ x, ν x * F x = ∑ r, F r * if cut k r = r then prefixProb ν k r else 0 := by
    intro ν
    have h1 : ∑ x, ν x * F x = ∑ x, ν x * F (cut k x) :=
      Finset.sum_congr rfl fun x _ => by rw [hF x _ (prefixEq_cut k x)]
    rw [h1, ← Finset.sum_fiberwise univ (cut k) (fun x => ν x * F (cut k x))]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h2 : ∑ x with cut k x = r, ν x * F (cut k x) = F r * ∑ x with cut k x = r, ν x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [(Finset.mem_filter.1 hx).2, mul_comm]
    rw [h2]
    congr 1
    by_cases hr : cut k r = r
    · rw [ite_eq_left hr, prefixProb]
      refine Finset.sum_congr (Finset.filter_congr fun x _ => ?_) fun _ _ => rfl
      rw [cut_eq_iff]
      exact ⟨fun H => H.2, fun H => ⟨hr, H⟩⟩
    · rw [ite_eq_right hr]
      refine Finset.sum_eq_zero fun x hx => absurd ?_ hr
      exact ((cut_eq_iff x r).1 (Finset.mem_filter.1 hx).2).1
  rw [key, key]
  simp_rw [hμ]

open Classical in
/-- **The pushforward of a causal family of laws by a causal map is causal** (Zhou et al.,
arXiv:2406.17653v2, SI Theorem 10 with feed-forward): if outcome `i` of `Ψ h x` depends only on
the outcomes of `h` before `i` and of `x` up to `i`, the laws of `Ψ h x` for `x` distributed by
`μ h` form a causal family. -/
theorem lawCausal_push {μ : (Fin N → O) → (Fin N → O) → ℝ} (hμ : LawCausal μ)
    (Ψ : (Fin N → O) → (Fin N → O) → Fin N → O)
    (hΨ : ∀ (i : Fin N) (h h' x x' : Fin N → O), PrefixEq i.val h h' →
      PrefixEq (i.val + 1) x x' → Ψ h x i = Ψ h' x' i) :
    LawCausal fun h y => ∑ x, μ h x * if Ψ h x = y then 1 else 0 := by
  intro n h h' hp q
  have hpush : ∀ g : Fin N → O, prefixProb (fun y => ∑ x, μ g x * if Ψ g x = y then 1 else 0)
      (n + 1) q = ∑ x, μ g x * if PrefixEq (n + 1) (Ψ g x) q then 1 else 0 := by
    intro g
    rw [prefixProb, Finset.sum_comm' (t' := univ) (s' := fun x => univ.filter fun y =>
      PrefixEq (n + 1) y q) (by simp)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum, Finset.sum_ite_eq (univ.filter fun y => PrefixEq (n + 1) y q)]
    simp
  rw [hpush, hpush]
  have hΨ' : ∀ x, (if PrefixEq (n + 1) (Ψ h x) q then (1 : ℝ) else 0) =
      if PrefixEq (n + 1) (Ψ h' x) q then 1 else 0 := by
    intro x
    congr 1
    apply propext
    constructor
    · intro H i hi
      rw [← H i hi, hΨ i h h' x x (PrefixEq.mono (by omega) hp) (PrefixEq.refl _ _)]
    · intro H i hi
      rw [← H i hi, hΨ i h h' x x (PrefixEq.mono (by omega) hp) (PrefixEq.refl _ _)]
  simp_rw [hΨ']
  refine sum_mul_eq_of_prefixProb (hμ n h h' hp) _ fun x x' hx => ?_
  congr 1
  apply propext
  constructor
  · intro H i hi
    rw [← H i hi, hΨ i h' h' x' x (PrefixEq.refl _ _) (PrefixEq.mono (by omega) hx.symm)]
  · intro H i hi
    rw [← H i hi, hΨ i h' h' x x' (PrefixEq.refl _ _) (PrefixEq.mono (by omega) hx)]

open Classical in
/-- **A mixture of causal families of laws is causal** (Zhou et al., arXiv:2406.17653v2, SI
Theorem 10 with feed-forward, faults independent of the branch). -/
theorem lawCausal_sum {E : Type*} [Fintype E] (w : E → ℝ)
    {μ : E → (Fin N → O) → (Fin N → O) → ℝ} (hμ : ∀ e, LawCausal (μ e)) :
    LawCausal fun h y => ∑ e, w e * μ e h y := by
  intro n h h' hp q
  simp only [prefixProb]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  exact congrArg _ (hμ e n h h' hp q)

end Adaptive

/-- **Total variation from a lower bound** (Zhou et al., arXiv:2406.17653v2, proof of SI Theorem
10): if two probability laws satisfy `q a (1 - b a) ≤ p a` with `b ≥ 0`, they are within
`∑ q a b a` in total variation. -/
theorem tvDist_le_of_mul_le {α : Type*} [Fintype α] {p q b : α → ℝ} (hp1 : ∑ a, p a = 1)
    (hq1 : ∑ a, q a = 1) (hq0 : ∀ a, 0 ≤ q a) (hb0 : ∀ a, 0 ≤ b a)
    (hpq : ∀ a, q a * (1 - b a) ≤ p a) : tvDist p q ≤ ∑ a, q a * b a := by
  unfold tvDist
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  have h : ∀ a, |p a - q a| ≤ (p a - q a) + 2 * (q a * b a) := by
    intro a
    have hqb := mul_nonneg (hq0 a) (hb0 a)
    have := hpq a
    rw [abs_le]
    constructor <;> nlinarith
  calc ∑ a, |p a - q a| ≤ ∑ a, ((p a - q a) + 2 * (q a * b a)) := Finset.sum_le_sum fun a _ => h a
    _ = (∑ a, q a * b a) * 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hp1, hq1, ← Finset.mul_sum]
      ring

namespace SurfaceMidProgram

open Adaptive

variable {m B N : ℕ} (P : SurfaceMidProgram m B N)

/-- **The physical circuit of branch `h`** (Zhou et al., arXiv:2406.17653v2, SI Theorem 10 with
feed-forward, surface-code realization): the joint-frame circuit of the layers of branch `h`. -/
noncomputable def circ (h : Fin N → F2) :
    JointCircuit B (SurfaceQubit m) (Fin (surfaceNumZ m)) Unit where
  H := (surfaceFoldCode m).H
  σ := (surfaceFoldCode m).σ
  hσ := (surfaceFoldCode m).hσ
  zLog := (surfaceFoldCode m).zLog
  piv := (surfaceFoldCode m).piv
  hpiv := (surfaceFoldCode m).hpiv
  T := P.T
  gates n := (surfaceFoldCode m).layerGates (P.layer h n)
  lay n := (P.layer h n).lay
  hlay n V := (surfaceFoldCode m).hlay_layer (P.layer h n) V
  plusBlk := P.plusBlk
  xMeasBlk := P.xMeasBlk

/-- The lifetimes of the blocks in the circuit of branch `h`. (2406.17653 SI Definition
*decoding strategy*) -/
def lifetimes (h : Fin N → F2) : (P.circ h).Lifetimes where
  birth := P.birth
  death := P.death
  birth_le_death := P.birth_le_death
  death_le := P.death_le
  live n v w hvw := by
    obtain ⟨h1, h2⟩ := (P.layer h n).mem_blocks_of_lay_ne hvw
    exact ⟨P.live h n _ h1, P.live h n _ h2⟩

theorem circ_isSurface (h : Fin N → F2) : (P.circ h).IsSurface m := ⟨rfl, rfl, rfl⟩

/-- The detectors of the circuit of every branch are deterministic. (2406.17653 SI Section
*Algorithmic fault tolerance*) -/
theorem detOK (h : Fin N → F2) : (P.circ h).DetOK :=
  (P.circ h).detOK (P.circ_isSurface h).isCSS (fun _ => JLayer.lay_mul_self _) fun n K =>
    ⟨_, (P.circ h).apply_checkOp_of_unit_phase (P.circ_isSurface h).isCSS _ _ ((P.circ h).hlay n)
      (JLayer.lay_mul_self _) (fun v j => FoldCode.phase_apply_unit (ls := [])
        (pb := P.plusBlk) (xb := P.xMeasBlk) (surfaceFoldCode_signOK m) _ v j) K⟩

/-- The physical circuit of branch `h` with the fault locations outside the lifetimes removed.
(2406.17653 SI §B) -/
noncomputable abbrev phys (h : Fin N → F2) := LOp.circ (P.lifetimes h).ops

theorem measHerm (h : Fin N → F2) : FOp.MeasHerm (P.phys h) :=
  (LOp.sameSkel_keepFaults (P.lifetimes h).schedule.LiveMech (P.circ h).ops).measHerm
    (P.circ h).measHerm_ops

/-- The staged sector models of the branches. (2406.17653 SI Definition *decoding strategy*) -/
noncomputable abbrev sb := P.program.stagedBranches

/-- The Born-rule outcome law of the physical circuit of branch `h` under the fault configuration
`e` is a probability law. (2406.17653 SI §B, Born rule) -/
theorem probR_nonneg (h : Fin N → F2) (e : (P.circ h).Mech → F2)
    (v : Fin (FOp.nMeas (P.phys h)) → F2) :
    0 ≤ FOp.probR e (P.phys h) (LOp.zeroStab (Fin B × SurfaceQubit m)) v := by
  obtain ⟨L⟩ := FOp.nonempty_stabLaw _ (P.measHerm h) LOp.isStabState_zeroStab
  rw [L.law]
  exact frameLaw_nonneg _ _

theorem sum_probR (h : Fin N → F2) (e : (P.circ h).Mech → F2) :
    ∑ v, FOp.probR e (P.phys h) (LOp.zeroStab (Fin B × SurfaceQubit m)) v = 1 := by
  obtain ⟨L⟩ := FOp.nonempty_stabLaw _ (P.measHerm h) LOp.isStabState_zeroStab
  simp_rw [L.law]
  exact sum_frameLaw _

/-- A fault configuration shifts the Born-rule record by its record flips. (2406.17653 SI §B) -/
theorem probR_eq_zero (h : Fin N → F2) (e : (P.circ h).Mech → F2)
    (v : Fin (FOp.nMeas (P.phys h)) → F2) :
    FOp.probR e (P.phys h) (LOp.zeroStab (Fin B × SurfaceQubit m)) v =
      FOp.probR 0 (P.phys h) (LOp.zeroStab (Fin B × SurfaceQubit m))
        (v + FOp.faultFlip e (P.phys h)) := by
  unfold FOp.probR
  rw [FOp.simP_eq_simP_zero]

/-- The ideal logical outcomes of branch `h` read off a Born-rule record. (2406.17653 SI
Theorem 10) -/
noncomputable def idealOut (h : Fin N → F2) (v : Fin (FOp.nMeas (P.phys h)) → F2) : Fin N → F2 :=
  ((P.lifetimes h).outMat P.program.sel P.T * (P.lifetimes h).recMat) *ᵥ v

/-- The partial decoding of stage `j` of branch `h` of a Born-rule record: the decoded output of
the stage model with its minimum-weight decoder. (2406.17653 SI Definition *decoding strategy*) -/
noncomputable def bornPartial (h : Fin N → F2) (v : Fin (FOp.nMeas (P.phys h)) → F2) (j : ℕ) :
    Fin N → F2 :=
  (P.sb.Ms j h).decodedOut (P.sb.Ms j h).problem.minWeightDecoder.decode
    ((P.lifetimes h).recMat *ᵥ v)

/-- The committed outcomes of branch `h` of a Born-rule record: outcome `i` is the value committed
at stage `i + 1`, `0` after an abort. (2406.17653 SI Definition *decoding strategy*) -/
noncomputable def bornDec (h : Fin N → F2) (v : Fin (FOp.nMeas (P.phys h)) → F2) (i : Fin N) :
    F2 :=
  ((commit (P.sb.frameMat h) (P.bornPartial h v) (i.val + 1)).map fun b => b i).getD 0

theorem recMat_add_fault (h : Fin N → F2) (u : Fin (FOp.nMeas (P.phys h)) → F2)
    (f : (P.circ h).Mech → F2) :
    (P.lifetimes h).recMat *ᵥ (u + FOp.faultFlip f (P.phys h)) =
      (P.lifetimes h).recMat *ᵥ u +
        (P.circ h).rho ((P.circ h).physFlip ((P.lifetimes h).schedule.mask f)) := by
  rw [mulVec_add, ← (P.lifetimes h).recMat_fault, LinearMap.toMatrix'_mulVec]
  rfl

/-- **The partial decodings of a Born-rule record are those of the sector model shifted by the
ideal outcomes** (Zhou et al., arXiv:2406.17653v2, SI Definition *decoding strategy*): for a
fault-free record `u` of positive probability and a fault set `Φ`, the partial decoding of stage
`j ≤ N` of the record `u` flipped by `Φ` agrees below `j` with the partial decoding of the sector
model of the zero frame plus the ideal outcomes of `u`. -/
theorem bornPartial_agree (h : Fin N → F2) (Φ : Finset (P.circ h).Mech)
    (u : Fin (FOp.nMeas (P.phys h)) → F2)
    (hu : FOp.probR 0 (P.phys h) (LOp.zeroStab (Fin B × SurfaceQubit m)) u ≠ 0) {j : ℕ}
    (hj : j ≤ N) :
    AgreeBelow j (P.bornPartial h (u + FOp.faultFlip (F2.indicator Φ) (P.phys h)) j)
      (P.sb.stagePartial h Φ 0 j + P.idealOut h u) := by
  intro i hi
  set τ := P.program.horizon j
  set lt := P.lifetimes h
  have hrec : (P.sb.Ms j h).record 0 (F2.indicator Φ) =
      lt.schedule.faultFunAt (P.circ h).lay τ (F2.indicator Φ) := by
    change (P.schedule.recordModelAt _ (P.program.live h) _).record 0 _ = _
    rw [MidSchedule.record_recordModelAt, map_zero, zero_add]
    rfl
  have hdet0 := lt.detMat_mulVec_eq_zero (P.detOK h) τ u hu
  have hR : lt.recMat *ᵥ (u + FOp.faultFlip (F2.indicator Φ) (P.phys h)) =
      lt.recMat *ᵥ u + (P.circ h).rho ((P.circ h).physFlip (lt.schedule.mask (F2.indicator Φ))) :=
    P.recMat_add_fault h u _
  have hdet : lt.detMat τ *ᵥ (lt.recMat *ᵥ (u + FOp.faultFlip (F2.indicator Φ) (P.phys h))) =
      lt.detMat τ *ᵥ lt.schedule.faultFunAt (P.circ h).lay τ (F2.indicator Φ) := by
    rw [hR, mulVec_add, hdet0, zero_add, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
    exact lt.detLinAt_physFlip _ _
  have hout : lt.outMat P.program.sel τ *ᵥ
      (lt.recMat *ᵥ (u + FOp.faultFlip (F2.indicator Φ) (P.phys h))) =
      lt.outMat P.program.sel τ *ᵥ (lt.recMat *ᵥ u) +
        lt.outMat P.program.sel τ *ᵥ lt.schedule.faultFunAt (P.circ h).lay τ (F2.indicator Φ) := by
    rw [hR, mulVec_add, lt.outMat_mulVec, lt.outMat_mulVec, lt.outLinAt_physFlip,
      lt.outMat_mulVec]
  have hideal : (lt.outMat P.program.sel τ *ᵥ (lt.recMat *ᵥ u)) i = P.idealOut h u i := by
    rw [idealOut, ← mulVec_mulVec, lt.outMat_mulVec, lt.outMat_mulVec]
    exact lt.outLinAt_of_le _ (P.program.death_le_horizon hj i hi)
  have e1 : P.bornPartial h (u + FOp.faultFlip (F2.indicator Φ) (P.phys h)) j =
      lt.outMat P.program.sel τ *ᵥ (lt.recMat *ᵥ u) +
        lt.outMat P.program.sel τ *ᵥ lt.schedule.faultFunAt (P.circ h).lay τ (F2.indicator Φ) +
      lt.outMat P.program.sel τ *ᵥ ((P.sb.Ms j h).fault *ᵥ
        (P.sb.Ms j h).problem.minWeightDecoder.decode (lt.detMat τ *ᵥ
          lt.schedule.faultFunAt (P.circ h).lay τ (F2.indicator Φ))) := by
    have := congrArg (fun z => lt.outMat P.program.sel τ *ᵥ
      (lt.recMat *ᵥ (u + FOp.faultFlip (F2.indicator Φ) (P.phys h))) +
      lt.outMat P.program.sel τ *ᵥ ((P.sb.Ms j h).fault *ᵥ
        (P.sb.Ms j h).problem.minWeightDecoder.decode z)) hdet
    refine this.trans ?_
    simp only [hout]
    rfl
  have e2 : P.sb.stagePartial h Φ 0 j =
      lt.outMat P.program.sel τ *ᵥ lt.schedule.faultFunAt (P.circ h).lay τ (F2.indicator Φ) +
      lt.outMat P.program.sel τ *ᵥ ((P.sb.Ms j h).fault *ᵥ
        (P.sb.Ms j h).problem.minWeightDecoder.decode (lt.detMat τ *ᵥ
          lt.schedule.faultFunAt (P.circ h).lay τ (F2.indicator Φ))) := by
    simp only [StagedBranches.stagePartial, RecordModel.decodedOut]
    rw [hrec]
    rfl
  rw [e1, e2, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, hideal]
  ring

/-- **The committed outcomes as a function of the ideal outcomes** (Zhou et al.,
arXiv:2406.17653v2, SI Definition *decoding strategy*): the consistency step of branch `h` on the
partial decodings of the sector model of the zero frame under the fault set `Φ`, shifted by the
ideal outcomes `x`; outcome `i` is `0` after an abort. -/
noncomputable def Ψ (h : Fin N → F2) (Φ : Finset P.schedule.Mech) (x : Fin N → F2) (i : Fin N) :
    F2 :=
  ((commit (P.sb.frameMat h) (P.sb.stagePartial h Φ 0) (i.val + 1)).map fun b => b i + x i).getD 0

/-- **The committed outcomes of a Born-rule record are the committed outcomes of the sector model
shifted by the ideal outcomes** (Zhou et al., arXiv:2406.17653v2, SI Definition *decoding
strategy*). -/
theorem bornDec_eq (h : Fin N → F2) (Φ : Finset (P.circ h).Mech)
    (u : Fin (FOp.nMeas (P.phys h)) → F2)
    (hu : FOp.probR 0 (P.phys h) (LOp.zeroStab (Fin B × SurfaceQubit m)) u ≠ 0) :
    P.bornDec h (u + FOp.faultFlip (F2.indicator Φ) (P.phys h)) = P.Ψ h Φ (P.idealOut h u) := by
  funext i
  have hc := commit_add (P.sb.frameMat h) (P.sb.stagePartial h Φ 0)
    (P.bornPartial h (u + FOp.faultFlip (F2.indicator Φ) (P.phys h))) (P.idealOut h u)
    (i.val + 1) fun j hj => P.bornPartial_agree h Φ u hu (by omega)
  simp only [bornDec, Ψ]
  cases h1 : commit (P.sb.frameMat h) (P.sb.stagePartial h Φ 0) (i.val + 1) with
  | none => rw [hc.1.1 h1]; rfl
  | some v =>
    cases h2 : commit (P.sb.frameMat h)
        (P.bornPartial h (u + FOp.faultFlip (F2.indicator Φ) (P.phys h))) (i.val + 1) with
    | none => exact absurd (hc.1.2 h2) (by simp [h1])
    | some v' => simpa using hc.2 v v' h1 h2 i (by omega)

/-- **The committed outcome `i` depends only on the branch before `i` and the ideal outcomes up
to `i`** (Zhou et al., arXiv:2406.17653v2, SI Theorem 10 with feed-forward). -/
theorem Ψ_causal (Φ : Finset P.schedule.Mech) (i : Fin N) (h h' x x' : Fin N → F2)
    (hp : PrefixEq i.val h h') (hx : PrefixEq (i.val + 1) x x') :
    P.Ψ h Φ x i = P.Ψ h' Φ x' i := by
  have hc := commit_shift (P.sb.frameMat h) (P.sb.frameMat h') (P.sb.stagePartial h Φ 0)
    (P.sb.stagePartial h' Φ 0) 0 (i.val + 1) (fun r hr => ?_) (fun j hj => ?_)
  · have hxi : x i = x' i := hx i (by omega)
    simp only [Ψ]
    cases h1 : commit (P.sb.frameMat h) (P.sb.stagePartial h Φ 0) (i.val + 1) with
    | none => rw [hc.1.1 h1]; rfl
    | some v =>
      cases h2 : commit (P.sb.frameMat h') (P.sb.stagePartial h' Φ 0) (i.val + 1) with
      | none => exact absurd (hc.1.2 h2) (by simp [h1])
      | some v' =>
        have := hc.2 v v' h1 h2 i (by omega)
        simp only [mulVec_zero, add_zero] at this
        simp [this, hxi]
  · funext c
    simp only [StagedBranches.frameMat, Matrix.of_apply]
    rw [P.sb.causal (r.val + 1) h' h (PrefixEq.mono (by omega) hp.symm)]
  · intro q hq
    simp only [mulVec_zero, add_zero, StagedBranches.stagePartial]
    rw [P.sb.causal j h' h (PrefixEq.mono (by omega) hp.symm)]

/-- **On a branch where no stage fails, the committed outcomes are the ideal outcomes shifted by
the ideal outcomes of a frame** (Zhou et al., arXiv:2406.17653v2, SI Lemma
*logical_error_weight* and SI Theorem 10). -/
theorem exists_Ψ_eq (h : Fin N → F2) (Φ : Finset P.schedule.Mech)
    (hgood : ∀ k < N, ¬ P.sb.fail k h Φ) :
    ∃ r, ∀ x, P.Ψ h Φ x = x + P.sb.ideal h r := by
  obtain ⟨-, r, hr⟩ := P.sb.dec_shift le_rfl h Φ hgood 0
  refine ⟨r, fun x => funext fun i => ?_⟩
  obtain ⟨v, hv, -⟩ := commit_spec (P.sb.frameMat h) (P.sb.stagePartial h Φ 0) _ (i.val + 1)
    fun j hj => StagedBranches.stagePartial_agree h Φ 0 (by omega)
      fun j' hj' => hgood j' (by omega)
  have hd := hr i i.2
  simp only [StagedBranches.dec, hv, Option.map_some, Option.getD_some] at hd
  simp only [Ψ, hv, Option.map_some, Option.getD_some, Pi.add_apply, hd]
  ring

/-- **The Born-rule law of the ideal outcomes of branch `h`** (Zhou et al., arXiv:2406.17653v2,
SI §B, Born rule): the law of the logical outcomes `x` of the fault-free physical circuit of the
branch, every block measured transversally. -/
noncomputable def idealBranch (h : Fin N → F2) (x : Fin N → F2) : ℝ :=
  ∑ v, FOp.probR 0 (P.phys h) (LOp.zeroStab (Fin B × SurfaceQubit m)) v *
    if P.idealOut h v = x then 1 else 0

theorem idealBranch_eq_bornIdealDist (h : Fin N → F2) :
    P.idealBranch h = FOp.bornIdealDist (P.phys h) (LOp.zeroStab (Fin B × SurfaceQubit m))
      ((P.lifetimes h).outMat P.program.sel P.T * (P.lifetimes h).recMat) := rfl

/-- **The Born-rule law of the committed outcomes of branch `h`** (Zhou et al.,
arXiv:2406.17653v2, SI Definition *decoding strategy*): the law of the outcomes committed by the
staged decoder on the Born-rule record of the physical circuit of the branch, under the fault
distribution `w` on fault sets. -/
noncomputable def noisyBranch (w : Finset P.schedule.Mech → ℝ) (h : Fin N → F2) (y : Fin N → F2) :
    ℝ :=
  FOp.bornPushLaw (P.phys h) (LOp.zeroStab (Fin B × SurfaceQubit m)) w F2.indicator (P.bornDec h) y

/-- **The ideal Born-rule law is invariant under the ideal outcomes of a frame** (Zhou et al.,
arXiv:2406.17653v2, SI, frame variables): the ideal outcomes of a frame `r` of the sector model
are the record flips of the `Z`-type stabilizer `frameW r` of the input, which leaves the
Born-rule law of the fault-free record unchanged. -/
theorem idealBranch_add_ideal (h : Fin N → F2) (r : P.schedule.Frame → F2) (x : Fin N → F2) :
    P.idealBranch h (x + P.sb.ideal h r) = P.idealBranch h x := by
  set fE := FOp.flipVec (P.phys h)
    (GenPauli.ofZ ((P.circ h).frameW r) : Pauli (Fin B × SurfaceQubit m))
  have hprob : ∀ v, FOp.probR 0 (P.phys h) (LOp.zeroStab (Fin B × SurfaceQubit m)) (v + fE) =
      FOp.probR 0 (P.phys h) (LOp.zeroStab (Fin B × SurfaceQubit m)) v := by
    intro v
    unfold FOp.probR
    rw [← FOp.simP_mapAut_inner, StabRecord.mapAut_inner_of_mem LOp.isStabState_zeroStab.1
      (LOp.ofZ_mem_zeroStab _)]
  have hout : ∀ v, P.idealOut h (v + fE) = P.idealOut h v + P.sb.ideal h r := by
    intro v
    rw [idealOut, idealOut, mulVec_add]
    congr 1
    rw [← mulVec_mulVec, (P.lifetimes h).recMat_mulVec, (P.lifetimes h).push_flipVec_ops,
      (P.circ h).lflip_frame r, (P.circ h).lflip_ops, (P.lifetimes h).outMat_mulVec]
    funext i
    refine (congrFun ((P.lifetimes h).outLinAt_frame P.T r) (P.program.sel i)).trans ?_
    rw [StagedBranches.ideal_eq]
    change _ = (LinearMap.toMatrix' (P.schedule.outLinAt P.T) *ᵥ
      (0 + LinearMap.toMatrix' (P.schedule.faultLinAt (P.program.lay h) P.T ∘ₗ
        P.schedule.frameEmbed) *ᵥ r)) (P.program.sel i)
    rw [zero_add, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
    rfl
  unfold idealBranch
  refine Fintype.sum_equiv (Equiv.addRight fE) _ _ fun v => ?_
  have hiff : P.idealOut h v = x + P.sb.ideal h r ↔ P.idealOut h v + P.sb.ideal h r = x := by
    constructor
    · intro H
      rw [H, add_assoc, F2.vec_add_self, add_zero]
    · intro H
      rw [← H, add_assoc, F2.vec_add_self, add_zero]
  simp only [Equiv.coe_addRight, hprob, hout, hiff]

/-- **The committed law of branch `h` is the push-forward of its ideal law** (Zhou et al.,
arXiv:2406.17653v2, SI §B and SI Definition *decoding strategy*): the Born-rule record under the
fault set `Φ` is the fault-free record flipped by `Φ`, and its committed outcomes are those of the
sector model shifted by the ideal outcomes (`bornDec_eq`). -/
theorem noisyBranch_eq (w : Finset P.schedule.Mech → ℝ) (h : Fin N → F2) (y : Fin N → F2) :
    P.noisyBranch w h y =
      ∑ Φ, w Φ * ∑ x, P.idealBranch h x * if P.Ψ h Φ x = y then 1 else 0 := by
  unfold noisyBranch FOp.bornPushLaw
  refine Finset.sum_congr rfl fun Φ _ => ?_
  congr 1
  have hpush : ∑ x, P.idealBranch h x * (if P.Ψ h Φ x = y then (1 : ℝ) else 0) =
      ∑ u, FOp.probR 0 (P.phys h) (LOp.zeroStab (Fin B × SurfaceQubit m)) u *
        if P.Ψ h Φ (P.idealOut h u) = y then 1 else 0 := by
    unfold idealBranch
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_eq_single (P.idealOut h u)]
    · simp
    · intro x _ hx
      rw [ite_eq_right fun h' => hx h'.symm, zero_mul]
    · simp
  rw [hpush]
  refine (Fintype.sum_equiv (Equiv.addRight (FOp.faultFlip (F2.indicator Φ) (P.phys h))) _ _
    fun u => ?_).symm
  simp only [Equiv.coe_addRight]
  rw [P.probR_eq_zero h (F2.indicator Φ), add_assoc, F2.vec_add_self, add_zero]
  by_cases hu : FOp.probR 0 (P.phys h) (LOp.zeroStab (Fin B × SurfaceQubit m)) u = 0
  · rw [hu, zero_mul, zero_mul]
  · simp only [P.bornDec_eq h Φ u hu]

theorem idealBranch_nonneg (h x : Fin N → F2) : 0 ≤ P.idealBranch h x :=
  Finset.sum_nonneg fun v _ => mul_nonneg (P.probR_nonneg h 0 v) (by split_ifs <;> norm_num)

theorem sum_idealBranch (h : Fin N → F2) : ∑ x, P.idealBranch h x = 1 := by
  unfold idealBranch
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_one]
  exact P.sum_probR h 0

theorem sum_noisyBranch {w : Finset P.schedule.Mech → ℝ} (hw1 : ∑ Φ, w Φ = 1)
    (h : Fin N → F2) : ∑ y, P.noisyBranch w h y = 1 := by
  unfold noisyBranch FOp.bornPushLaw
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun Φ _ => ?_).trans hw1
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_one]
  rw [P.sum_probR h, mul_one]

/-- **No-signalling of the ideal outcomes under feed-forward** (Zhou et al., arXiv:2406.17653v2,
SI Theorem 10 with feed-forward): the Born-rule law of the first `n + 1` ideal outcomes of the
circuit of branch `h` depends only on the outcomes of `h` before stage `n`. The circuits of two
branches that agree before stage `n` agree up to the measurement of outcome `n` and differ only in
layers after it; this is the hypothesis that identifies the law of each outcome with its Born-rule
law in the circuit run up to its measurement. -/
def IdealPrefixCausal : Prop :=
  LawCausal P.idealBranch

/-- **The law of the ideal adaptive process** (Zhou et al., arXiv:2406.17653v2, SI Theorem 10 with
feed-forward): the outcome sequence `o` is the sequence whose branch circuit produces the ideal
outcomes `o`. -/
noncomputable def idealLaw (o : Fin N → F2) : ℝ :=
  P.idealBranch o o

/-- **The law of the noisy adaptive process** (Zhou et al., arXiv:2406.17653v2, SI Theorem 10 with
feed-forward and SI Definition *decoding strategy*): the outcome sequence `o` is the sequence
whose branch circuit, under the faults, commits the outcomes `o`. -/
noncomputable def noisyLaw (w : Finset P.schedule.Mech → ℝ) (o : Fin N → F2) : ℝ :=
  P.noisyBranch w o o

/-- **The committed laws of the branches are causal** (Zhou et al., arXiv:2406.17653v2, SI
Theorem 10 with feed-forward): from the causality of the ideal laws, since the committed outcome
`i` depends only on the branch before `i` and the ideal outcomes up to `i` (`Ψ_causal`). -/
theorem noisyBranch_causal (hcaus : P.IdealPrefixCausal) (w : Finset P.schedule.Mech → ℝ) :
    LawCausal (P.noisyBranch w) := by
  have he : P.noisyBranch w = fun h y => ∑ Φ, w Φ *
      ∑ x, P.idealBranch h x * if P.Ψ h Φ x = y then 1 else 0 :=
    funext fun h => funext fun y => P.noisyBranch_eq w h y
  rw [he]
  exact lawCausal_sum w fun Φ => lawCausal_push hcaus (fun h x => P.Ψ h Φ x) (P.Ψ_causal Φ)

open Classical in
/-- **The adaptive laws are the laws of the staged process** (Zhou et al., arXiv:2406.17653v2,
SI Theorem 10 with feed-forward): the probability that the first `k` outcomes of the ideal
adaptive process are those of `h` is the Born-rule probability of these outcomes in the circuit
of branch `h`. -/
theorem idealLaw_prefix (hcaus : P.IdealPrefixCausal) {k : ℕ} (hk : k ≤ N) (h : Fin N → F2) :
    ∑ o with PrefixEq k o h, P.idealLaw o = prefixProb (P.idealBranch h) k h :=
  sum_prefixEq_self_eq hcaus hk h

open Classical in
/-- **The committed law is the law of the staged process** (Zhou et al., arXiv:2406.17653v2,
SI Theorem 10 with feed-forward and SI Definition *decoding strategy*): the probability that the
first `k` committed outcomes of the noisy adaptive process are those of `h` is the probability of
these committed outcomes on the Born-rule record of the noisy circuit of branch `h`. -/
theorem noisyLaw_prefix (hcaus : P.IdealPrefixCausal) (w : Finset P.schedule.Mech → ℝ) {k : ℕ}
    (hk : k ≤ N) (h : Fin N → F2) :
    ∑ o with PrefixEq k o h, P.noisyLaw w o = prefixProb (P.noisyBranch w h) k h :=
  sum_prefixEq_self_eq (P.noisyBranch_causal hcaus w) hk h

/-- **SI Theorem 10 with feed-forward for the Born-rule laws of adaptive surface-code circuits
with mid-circuit measurements** (Zhou et al., arXiv:2406.17653v2, SI Theorem 10 with SI
Definition *decoding strategy* and SI Theorem 11, `t = 1`, `d = m + 1`): for local stochastic
noise of rate `0 ≤ p ≤ 3.8 · 10⁻⁸`, the law of the outcomes committed by the staged decoder on the
Born-rule records of the adaptive physical circuit is within
`N · |faults| / (72 e) · (p / p₀)^{(m + 1)/2}`, `p₀ = zhouThreshold 3 6`, of the Born-rule law of
the ideal outcomes of the fault-free adaptive circuit, in total variation. In both laws the layers
of every stage are chosen from the outcomes before it.

**Scope restriction (no-signalling hypothesis, deferred idle measurement, noise model):** the
causality of the Born-rule laws of the ideal outcomes of the branches is a hypothesis here
(`IdealPrefixCausal`), discharged in `tvDist_born_le_adaptive`
(`FTQCLean/FT/AFTMidAdaptiveCausal.lean`); single-qubit faults between layers, pivot readout errors and ideal syndrome
extraction. See `docs/paper-gaps/zhou_aft_adaptivity.tex` and
`docs/paper-gaps/zhou_aft_frame_model.tex`. -/
theorem tvDist_born_le (hcaus : P.IdealPrefixCausal) {w : Finset P.schedule.Mech → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hp : p ≤ 38 / 10 ^ 9) :
    tvDist (P.noisyLaw w) P.idealLaw ≤
      N * ((Fintype.card P.schedule.Mech : ℝ) / (72 * Real.exp 1) *
        (p / zhouThreshold 3 6) ^ (((m + 1 : ℕ) : ℝ) / 2)) := by
  classical
  set ε := (Fintype.card P.schedule.Mech : ℝ) / (72 * Real.exp 1) *
    (p / zhouThreshold 3 6) ^ (((m + 1 : ℕ) : ℝ) / 2)
  have hp' : p < (121 / 144 : ℝ) * zhouThreshold 3 6 := hp.trans_lt lt_zhouThreshold_three_six
  have hstage : ∀ k (h : Fin N → F2), ∑ Φ with P.sb.fail k h Φ, w Φ ≤ ε := by
    intro k h
    have := RecordModel.prob_fail_le_zhou (P.sb.Ms (k + 1) h) (c := 3) (r := 6) (by norm_num)
      (by norm_num) (Nat.succ_pos m) one_pos
      (P.program.spread (fun x hx _ hl => surfaceCode_xDistance_of_zLog_dotProduct_ne_zero m hx hl)
        (linearIndependent_unit (surfaceCodeZLog_ne_zero m)) (k + 1) h)
      (fun μ => (P.program.degree (r := 4) (c := 2) (a := 2) (by norm_num)
        (rowWeightLe_surfaceCodeHZ m) (colWeightLe_surfaceCodeHZ m)
        (fun h n => (P.layer h n).lay_rowWeightLe) (fun h n => (P.layer h n).lay_colWeightLe)
        (k + 1) h μ).trans (by norm_num))
      (P.sb.Ms (k + 1) h).problem.isMinWeight_minWeightDecoder hw hp0 hp'
    have hc : (4 * Real.exp 1 * ((3 : ℕ) : ℝ) * ((6 : ℕ) : ℝ)) = 72 * Real.exp 1 := by
      norm_num; ring
    rw [hc, show ((m + 1 + 1 - 1) / 1 : ℕ) = m + 1 by simp] at this
    refine le_trans (le_of_eq ?_) this
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext Φ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  set b : (Fin N → F2) → ℝ := fun o => ∑ Φ with ∃ k < N, P.sb.fail k o Φ, w Φ
  have hite : ∀ (q : Prop) [Decidable q] (Φ : Finset P.schedule.Mech),
      0 ≤ if q then w Φ else 0 := fun q _ Φ => by
    split_ifs
    · exact hw.nonneg Φ
    · exact le_rfl
  have hb0 : ∀ o, 0 ≤ b o := fun o => Finset.sum_nonneg fun Φ _ => hw.nonneg Φ
  have hbε : ∀ o, b o ≤ N * ε := by
    intro o
    have hunion : b o ≤ ∑ k ∈ range N, ∑ Φ with P.sb.fail k o Φ, w Φ := by
      simp only [b, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun Φ _ => ?_
      split_ifs with hex
      · obtain ⟨k, hk, hf⟩ := hex
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum
          (f := fun k => if P.sb.fail k o Φ then w Φ else 0) (fun k _ => hite _ Φ)
          (Finset.mem_range.2 hk))
        simp [hf]
      · exact Finset.sum_nonneg fun k _ => hite _ Φ
    refine hunion.trans ?_
    calc ∑ k ∈ range N, ∑ Φ with P.sb.fail k o Φ, w Φ ≤ ∑ _k ∈ range N, ε :=
          Finset.sum_le_sum fun k _ => hstage k o
      _ = N * ε := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hgood : ∀ o (Φ : Finset P.schedule.Mech), ¬ (∃ k < N, P.sb.fail k o Φ) →
      ∑ x, P.idealBranch o x * (if P.Ψ o Φ x = o then 1 else 0) = P.idealLaw o := by
    intro o Φ hΦ
    obtain ⟨r, hr⟩ := P.exists_Ψ_eq o Φ fun k hk hf => hΦ ⟨k, hk, hf⟩
    simp_rw [hr]
    rw [Finset.sum_eq_single (o + P.sb.ideal o r)]
    · rw [add_assoc, F2.vec_add_self, add_zero]
      simp only [↓reduceIte, mul_one]
      rw [idealLaw, P.idealBranch_add_ideal]
    · intro x _ hx
      refine (ite_eq_right fun H => hx ?_).symm ▸ mul_zero _
      have := congrArg (· + P.sb.ideal o r) H
      simpa only [add_assoc, F2.vec_add_self, add_zero] using this
    · simp
  have hpq : ∀ o, P.idealLaw o * (1 - b o) ≤ P.noisyLaw w o := by
    intro o
    have h1 : 1 - b o = ∑ Φ with ¬ (∃ k < N, P.sb.fail k o Φ), w Φ := by
      rw [← hw.sum_eq_one, ← Finset.sum_filter_add_sum_filter_not univ
        (fun Φ => ∃ k < N, P.sb.fail k o Φ)]
      ring
    rw [h1, Finset.mul_sum, noisyLaw, P.noisyBranch_eq]
    calc ∑ Φ with ¬ (∃ k < N, P.sb.fail k o Φ), P.idealLaw o * w Φ
        = ∑ Φ with ¬ (∃ k < N, P.sb.fail k o Φ),
            w Φ * ∑ x, P.idealBranch o x * if P.Ψ o Φ x = o then 1 else 0 :=
          Finset.sum_congr rfl fun Φ hΦ => by
            rw [hgood o Φ (Finset.mem_filter.1 hΦ).2, mul_comm]
      _ ≤ ∑ Φ, w Φ * ∑ x, P.idealBranch o x * if P.Ψ o Φ x = o then 1 else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun Φ _ _ =>
            mul_nonneg (hw.nonneg Φ) (Finset.sum_nonneg fun x _ =>
              mul_nonneg (P.idealBranch_nonneg o x) (by split_ifs <;> norm_num))
  have hq1 : ∑ o, P.idealLaw o = 1 := by
    unfold idealLaw
    exact sum_self_eq_one (μ := P.idealBranch) hcaus P.sum_idealBranch
  have hp1 : ∑ o, P.noisyLaw w o = 1 := by
    unfold noisyLaw
    exact sum_self_eq_one (μ := P.noisyBranch w) (P.noisyBranch_causal hcaus w)
      (P.sum_noisyBranch hw.sum_eq_one)
  have hq0 : ∀ o, 0 ≤ P.idealLaw o := fun o => P.idealBranch_nonneg o o
  have htv := tvDist_le_of_mul_le (p := P.noisyLaw w) (q := P.idealLaw) (b := b) hp1 hq1 hq0 hb0
    hpq
  refine htv.trans ?_
  calc ∑ o, P.idealLaw o * b o ≤ ∑ o, P.idealLaw o * (N * ε) :=
        Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (hbε o) (hq0 o)
    _ = N * ε := by rw [← Finset.sum_mul, hq1, one_mul]

end SurfaceMidProgram

end AFT
