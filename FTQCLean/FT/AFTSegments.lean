/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AFTJointLayers

/-!
# Sequences of circuit segments with feed-forward of the logical outcomes

Zhou et al., arXiv:2406.17653v2, SI Theorem 10 with feed-forward: a computation is run as a
sequence of segments; the segment run at step `k` is chosen by the logical outcomes committed in
the steps before `k`. Here a segment is abstracted by the law of its committed outcome given the
history: a **kernel** `K k h` on the outcomes `O`, for every step `k` and history
`h : Fin k → O`. The noisy computation uses the decoded laws `K`, the ideal one the ideal laws
`L`.

## Main definitions

* `AFT.seqLaw K N`: the joint law of the first `N` outcomes, `∏_{k < N} K k (h|_k) (h k)`.

## Main results

* `AFT.sum_seqLaw`, `AFT.seqLaw_nonneg`: `seqLaw K N` is a probability distribution when every
  kernel is.
* `AFT.sum_seqLaw_snoc`: **the prefix (marginal) lemma**: summing the law of `N + 1` outcomes
  over the last one gives the law of the first `N`.
* `AFT.tvDist_seqLaw_le`: **the feed-forward bound iterated over the segments**: if every
  branch of segment `k` is within `ε k` of its ideal law, the joint laws of the first `N`
  outcomes are within `∑_{k < N} ε k`. It is `AFT.tvDist_feedForward_le` applied once per
  segment.
* `AFT.tvDist_seqLaw_const_le`: the non-adaptive special case (kernels independent of the
  history), the joint law being the product law.
-/

open Finset

set_option linter.unusedSectionVars false

namespace AFT

variable {O : Type*}

/-- **The joint law of the outcomes of a sequence of segments with feed-forward** (Zhou et al.,
arXiv:2406.17653v2, SI Theorem 10 with feed-forward): the probability of the outcomes
`x : Fin N → O` is `∏_{k < N} K k (x|_{< k}) (x k)`, where the segment run at step `k` is chosen
by the earlier outcomes and `K k h` is the law of its outcome given the history `h`. -/
noncomputable def seqLaw (K : ∀ k : ℕ, (Fin k → O) → O → ℝ) : ∀ N : ℕ, (Fin N → O) → ℝ
  | 0 => fun _ => 1
  | N + 1 => fun x => seqLaw K N (Fin.init x) * K N (Fin.init x) (x (Fin.last N))

/-- The law of no outcome is the point mass. (2406.17653 SI Thm 10, feed-forward) -/
@[simp] theorem seqLaw_zero (K : ∀ k : ℕ, (Fin k → O) → O → ℝ) (x : Fin 0 → O) :
    seqLaw K 0 x = 1 := rfl

/-- One more segment multiplies by the kernel of the last outcome. (2406.17653 SI Thm 10,
feed-forward) -/
theorem seqLaw_snoc (K : ∀ k : ℕ, (Fin k → O) → O → ℝ) (N : ℕ) (h : Fin N → O) (o : O) :
    seqLaw K (N + 1) (Fin.snoc h o) = seqLaw K N h * K N h o := by
  simp [seqLaw, Fin.init_snoc, Fin.snoc_last]

/-- The pairs (history, next outcome) as the tuples of one more outcome. -/
def snocPairEquiv (O : Type*) (N : ℕ) : (Fin N → O) × O ≃ (Fin (N + 1) → O) :=
  (Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ => O)

/-- The equivalence `snocPairEquiv` appends the outcome to the history. (2406.17653 SI Thm 10,
feed-forward) -/
@[simp] theorem snocPairEquiv_apply (N : ℕ) (x : (Fin N → O) × O) :
    snocPairEquiv O N x = Fin.snoc x.1 x.2 := rfl

/-- The total-variation distance does not change under a relabelling of the outcomes. -/
theorem tvDist_comp_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (P Q : β → ℝ) :
    tvDist (fun a => P (e a)) (fun a => Q (e a)) = tvDist P Q := by
  unfold tvDist
  congr 1
  exact e.sum_comp fun b => |P b - Q b|

/-- **The law of the outcomes is nonnegative** when every kernel is. (2406.17653 SI Thm 10,
feed-forward) -/
theorem seqLaw_nonneg {K : ∀ k : ℕ, (Fin k → O) → O → ℝ} (hK : ∀ k h o, 0 ≤ K k h o) :
    ∀ N x, 0 ≤ seqLaw K N x
  | 0, _ => zero_le_one
  | N + 1, _ => mul_nonneg (seqLaw_nonneg hK N _) (hK _ _ _)

/-- The law of a non-adaptive sequence is the product of the laws of the segments.
(2406.17653 SI Thm 10) -/
theorem seqLaw_const (K : ℕ → O → ℝ) : ∀ (N : ℕ) (x : Fin N → O),
    seqLaw (fun k _ => K k) N x = ∏ k : Fin N, K k (x k)
  | 0, _ => by simp
  | N + 1, x => by
    change seqLaw (fun k _ => K k) N (Fin.init x) * K N (x (Fin.last N)) = _
    rw [seqLaw_const K N, Fin.prod_univ_castSucc]
    rfl

variable [Fintype O]

/-- **The prefix lemma** (Zhou et al., arXiv:2406.17653v2, SI Theorem 10 with feed-forward, the
committed outcomes up to step `N` do not depend on the later segments): when the kernel of step
`N` is a probability distribution, the law of the first `N + 1` outcomes summed over the last
outcome is the law of the first `N`. -/
theorem sum_seqLaw_snoc {K : ∀ k : ℕ, (Fin k → O) → O → ℝ} (N : ℕ)
    (hK : ∀ h, ∑ o, K N h o = 1) (h : Fin N → O) :
    ∑ o, seqLaw K (N + 1) (Fin.snoc h o) = seqLaw K N h := by
  simp only [seqLaw_snoc, ← Finset.mul_sum, hK, mul_one]

/-- **The law of the outcomes is a probability distribution** when every kernel is.
(2406.17653 SI Thm 10, feed-forward) -/
theorem sum_seqLaw {K : ∀ k : ℕ, (Fin k → O) → O → ℝ} (hK : ∀ k h, ∑ o, K k h o = 1) :
    ∀ N, ∑ x, seqLaw K N x = 1
  | 0 => by simp
  | N + 1 => by
    rw [← (snocPairEquiv O N).sum_comp, Fintype.sum_prod_type]
    simp only [snocPairEquiv_apply, sum_seqLaw_snoc N (hK N)]
    exact sum_seqLaw hK N

/-- **SI Theorem 10 with feed-forward, iterated over the segments** (Zhou et al.,
arXiv:2406.17653v2, SI Theorem 10, decoding with feed-forward). Let `K k h` be the law of the
committed outcome of the segment chosen at step `k` by the committed history `h` in the noisy
computation, and `L k h` the law of the ideal outcome of the same segment. If all of these are
probability distributions and every branch satisfies `d_TV(K k h, L k h) ≤ ε k`, the joint law of
the first `N` committed outcomes (each segment chosen by the committed outcomes before it) is
within `∑_{k < N} ε k` of the joint law of the ideal outcomes (each segment chosen by the ideal
outcomes before it). -/
theorem tvDist_seqLaw_le {K L : ∀ k : ℕ, (Fin k → O) → O → ℝ} (hK₀ : ∀ k h o, 0 ≤ K k h o)
    (hK₁ : ∀ k h, ∑ o, K k h o = 1) (hL₀ : ∀ k h o, 0 ≤ L k h o)
    (hL₁ : ∀ k h, ∑ o, L k h o = 1) {ε : ℕ → ℝ} (hε : ∀ k h, tvDist (K k h) (L k h) ≤ ε k) :
    ∀ N, tvDist (seqLaw K N) (seqLaw L N) ≤ ∑ k ∈ range N, ε k
  | 0 => by simp [tvDist]
  | N + 1 => by
    rw [← tvDist_comp_equiv (snocPairEquiv O N), sum_range_succ]
    simp only [snocPairEquiv_apply, seqLaw_snoc]
    refine (tvDist_feedForward_le (seqLaw K N) (seqLaw L N) (K N) (L N)
      (seqLaw_nonneg hL₀ N) (sum_seqLaw hL₁ N) (hK₀ N) (hK₁ N) (hε N)).trans ?_
    linarith [tvDist_seqLaw_le hK₀ hK₁ hL₀ hL₁ hε N]

/-- **The non-adaptive sequence of segments** (Zhou et al., arXiv:2406.17653v2, SI Theorem 10):
when the segment run at step `k` does not depend on the earlier outcomes, the joint law is the
product law, and it is within `∑_{k < N} ε k` of the ideal product law if segment `k` is within
`ε k` of its ideal law. -/
theorem tvDist_seqLaw_const_le {K L : ℕ → O → ℝ} (hK₀ : ∀ k o, 0 ≤ K k o)
    (hK₁ : ∀ k, ∑ o, K k o = 1) (hL₀ : ∀ k o, 0 ≤ L k o) (hL₁ : ∀ k, ∑ o, L k o = 1)
    {ε : ℕ → ℝ} (hε : ∀ k, tvDist (K k) (L k) ≤ ε k) (N : ℕ) :
    tvDist (seqLaw (fun k _ => K k) N) (seqLaw (fun k _ => L k) N) ≤ ∑ k ∈ range N, ε k :=
  tvDist_seqLaw_le (fun k _ => hK₀ k) (fun k _ => hK₁ k) (fun k _ => hL₀ k) (fun k _ => hL₁ k)
    (fun k _ => hε k) N

end AFT
