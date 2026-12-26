/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AlgorithmicFT.Regions

/-!
# The regions on the blocks: logical outputs and detectors

In a transversal circuit `L` without Hadamard gates, the operator of a parity of type `t` can be
followed back through the steps of `L`. This file gives the two families of regions on the blocks
that we need.

* The parity `v` of outcomes of measured blocks has the region `L.logicalRegion t v`.
* The detector of the block `b` in round `n` compares two rounds of syndrome extraction. Its region
  jumps to `b` after step `n`. The operator `b` is followed back through step `n`, and there the
  syndromes of round `n - 1` are used. If `b` is prepared in step `n` in the basis `t`, the syndrome
  of round `n` is itself a detector. If `b` is measured in step `n`, the outcomes of the block take
  the place of the syndrome of round `n`.

A syndrome of a block that was just prepared in the other basis is random and gives no detector.
These are the detectors of the decoding problem in Zhou et al. (`2406.17653v2`), Methods.

## Main definitions

* `TimedCircuit.back`: the pull-back of a vector over the blocks through one step.
* `TimedCircuit.logicalRegion`: the region of a parity of outcomes.
* `TimedCircuit.detectorX`, `TimedCircuit.detectorY`: the region of a detector.

## Main statements

* `TimedCircuit.isLogicalRegion_logicalRegion`, `TimedCircuit.isLogicalRegion_detector`: these are
  regions in the sense of `TimedCircuit.IsLogicalRegion`.
-/

open Finset

namespace TimedCircuit

variable {β : Type} [DecidableEq β]

/-- The part of the pull-back that an operation adds to the vector `r` over the blocks. -/
def _root_.TimedOp.back (t : CheckBasis) (v r : β → F2) : TimedOp β → β → F2
  | .cnot c d => if t = .Z then Pi.single c (r d) else Pi.single d (r c)
  | .meas _ b => Pi.single b (v b)
  | _ => 0

/-- **The pull-back** of the vector `r` over the blocks through step `n`, for the parity `v`. -/
def back (L : TimedCircuit β) (t : CheckBasis) (v : β → F2) (n : ℕ) (r : β → F2) : β → F2 :=
  fun b => r b + ∑ op ∈ L.ops n, op.back t v r b

theorem _root_.TimedOp.back_eq_zero {t : CheckBasis} {v r : β → F2} {op : TimedOp β} {b : β}
    (h : b ∉ op.support) : op.back t v r b = 0 := by
  cases op with
  | cnot c d =>
    simp only [TimedOp.support, mem_insert, mem_singleton, not_or] at h
    simp only [TimedOp.back]
    split_ifs <;> simp [h.1, h.2]
  | meas s b' =>
    simp only [TimedOp.support, mem_singleton] at h
    simp [TimedOp.back, h]
  | _ => rfl

variable {L : TimedCircuit β} {t : CheckBasis} {v v' r r' : β → F2} {n : ℕ}

theorem back_eq_of_mem {op : TimedOp β} (hop : op ∈ L.ops n) {b : β} (hb : b ∈ op.support) :
    L.back t v n r b = r b + op.back t v r b := by
  rw [back, L.sum_ops_eq (fun _ => TimedOp.back_eq_zero) hop hb]

theorem back_eq_self {b : β} (h : ∀ op ∈ L.ops n, b ∉ op.support) : L.back t v n r b = r b := by
  rw [back, sum_eq_zero fun op hop => TimedOp.back_eq_zero (h op hop), add_zero]

theorem back_zero : L.back t 0 n 0 = 0 := by
  funext b
  rw [back, sum_eq_zero fun op _ => ?_, Pi.zero_apply, add_zero]
  cases op <;> simp [TimedOp.back]

/-- The pull-back is linear. -/
theorem back_sum {κ : Type*} [Fintype κ] (s : κ → F2) (v r : κ → β → F2) :
    L.back t (∑ k, s k • v k) n (∑ k, s k • r k) = ∑ k, s k • L.back t (v k) n (r k) := by
  funext b
  simp only [back, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun op _ => ?_
  cases op with
  | cnot c d =>
    simp only [TimedOp.back]
    split_ifs
    · by_cases h : b = c <;> simp [h]
    · by_cases h : b = d <;> simp [h]
  | meas s' b' => by_cases h : b = b' <;> simp [TimedOp.back, h]
  | _ => simp [TimedOp.back]

/-- The pull-back only depends on the vectors on the blocks that take part in the operation. -/
theorem back_congr {b : β} (h0 : r b = r' b)
    (h : ∀ op ∈ L.ops n, b ∈ op.support →
      (∀ c d, op = .cnot c d → r c = r' c ∧ r d = r' d) ∧ ∀ s, op = .meas s b → v b = v' b) :
    L.back t v n r b = L.back t v' n r' b := by
  by_cases hb : ∃ op ∈ L.ops n, b ∈ op.support
  · obtain ⟨op, hop, hb⟩ := hb
    rw [back_eq_of_mem hop hb, back_eq_of_mem hop hb, h0]
    obtain ⟨h1, h2⟩ := h op hop hb
    cases op with
    | cnot c d => simp only [TimedOp.back, (h1 c d rfl).1, (h1 c d rfl).2]
    | meas s b' =>
      obtain rfl : b = b' := by simpa [TimedOp.support] using hb
      simp only [TimedOp.back, h2 s rfl]
    | _ => rfl
  · push Not at hb
    rw [back_eq_self hb, back_eq_self hb, h0]

/-- The pull-back rules hold for `back`. -/
theorem pull_back {op : TimedOp β} (hop : op ∈ L.ops n) (hhad : ∀ b, op ≠ .had b)
    (hm : ∀ s b, op = .meas s b → t ≠ s → v b = 0 ∧ r b = 0) :
    op.Pull v (fun _ => t) (fun _ => t) (L.back t v n r) r := by
  cases op with
  | prep s b | idle b =>
    refine ⟨rfl, ?_⟩
    rw [back_eq_of_mem hop (by simp [TimedOp.support])]
    exact add_zero _
  | had b => exact absurd rfl (hhad b)
  | cnot c d =>
    have hcd := L.cnot_ne n c d hop
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩ <;> rw [back_eq_of_mem hop (by simp [TimedOp.support])] <;>
      simp only [TimedOp.back] <;> split_ifs <;> simp [hcd, hcd.symm]
  | meas s b =>
    refine ⟨rfl, ?_, hm s b rfl⟩
    rw [back_eq_of_mem hop (by simp [TimedOp.support])]
    simp [TimedOp.back]

section LogicalRegion

/-- **The region of a parity of outcomes**: the parity contains the outcomes of the measured blocks
`v`, and its operator before step `n` is `L.logicalRegion t v n`. -/
def logicalRegion (L : TimedCircuit β) (t : CheckBasis) (v : β → F2) (n : ℕ) : β → F2 :=
  Nat.rec 0 (fun k r => L.back t v (L.N - (k + 1)) r) (L.N - n)

theorem logicalRegion_last : L.logicalRegion t v L.N = 0 := by
  simp [logicalRegion]

theorem logicalRegion_of_lt (h : n < L.N) :
    L.logicalRegion t v n = L.back t v n (L.logicalRegion t v (n + 1)) := by
  obtain ⟨k, hk⟩ : ∃ k, L.N - n = k + 1 := ⟨L.N - n - 1, by omega⟩
  have h1 : L.N - (n + 1) = k := by omega
  have h2 : L.N - (k + 1) = n := by omega
  simp only [logicalRegion, hk, h1, h2]

/-- Backward induction on the steps. -/
theorem backward_induction {N : ℕ} {P : ℕ → Prop} (h0 : P N) (hs : ∀ n < N, P (n + 1) → P n)
    {n : ℕ} (hn : n ≤ N) : P n := by
  induction hk : N - n generalizing n with
  | zero => exact (show n = N by omega) ▸ h0
  | succ k ih => exact hs n (by omega) (ih (by omega) (by omega))

theorem logicalRegion_sum {κ : Type*} [Fintype κ] (s : κ → F2) (v : κ → β → F2) (hn : n ≤ L.N) :
    L.logicalRegion t (∑ k, s k • v k) n = ∑ k, s k • L.logicalRegion t (v k) n := by
  refine backward_induction (P := fun n => L.logicalRegion t (∑ k, s k • v k) n =
    ∑ k, s k • L.logicalRegion t (v k) n) ?_ (fun n hn ih => ?_) hn
  · simp [logicalRegion_last]
  · simp only [logicalRegion_of_lt hn, ih, back_sum]

/-- The region is constant on a block while no operation acts on the block. -/
theorem logicalRegion_eq_of_forall_notMem {b : β} {m : ℕ} (hnm : n ≤ m) (hm : m ≤ L.N)
    (h : ∀ k, n ≤ k → k < m → ∀ op ∈ L.ops k, b ∉ op.support) :
    L.logicalRegion t v n b = L.logicalRegion t v m b := by
  refine backward_induction (N := m)
    (P := fun k => n ≤ k → L.logicalRegion t v k b = L.logicalRegion t v m b)
    (fun _ => rfl) (fun k hk ih hn => ?_) hnm le_rfl
  rw [logicalRegion_of_lt (by omega), back_eq_self (h k hn hk), ih (by omega)]

variable {pb mb : β → CheckBasis}

/-- The region of a measured block is empty after the measurement. -/
theorem logicalRegion_eq_zero_of_meas (hL : L.IsTransversal pb mb) {s : CheckBasis} {b : β}
    (h : .meas s b ∈ L.ops n) {m : ℕ} (hm : n < m) (hmN : m ≤ L.N) :
    L.logicalRegion t v m b = 0 := by
  rw [logicalRegion_eq_of_forall_notMem hmN le_rfl fun k hk _ op hop =>
    hL.notMem_support_of_meas h (by omega) hop, logicalRegion_last]
  rfl

/-- **The regions of the parities of outcomes** of measured blocks. The syndromes are not used. -/
theorem isLogicalRegion_logicalRegion (hL : L.IsTransversal pb mb) (hv : ∀ b, v b ≠ 0 → mb b = t) :
    L.IsLogicalRegion t v (L.logicalRegion t v) fun n => L.logicalRegion t v (n + 1) where
  last := logicalRegion_last
  pull n hn op hop := by
    rw [logicalRegion_of_lt hn]
    refine pull_back hop (fun b h => hL.had_notMem n b (h ▸ hop)) fun s b h hts => ⟨?_, ?_⟩
    · by_contra h1
      exact hts ((hv b h1).symm.trans (hL.meas_eq n s b (h ▸ hop)).symm)
    · exact logicalRegion_eq_zero_of_meas hL (h ▸ hop) n.lt_succ_self hn
  stay n hn b hb := by rw [logicalRegion_of_lt hn, back_eq_self hb]
  live _ _ _ _ := rfl

end LogicalRegion

section Detector

/-- The value of the region of a detector of the block `b₀` in round `n₀` right after step `n₀`: it
is `b₀` if the block has a syndrome in round `n₀`, unless the block was just prepared in the other
basis. -/
def detectorJump (L : TimedCircuit β) (pb : β → CheckBasis) (t : CheckBasis) (n₀ : ℕ) (b₀ : β) :
    β → F2 :=
  if L.Live (n₀ + 1) b₀ ∧ (L.Live n₀ b₀ ∨ pb b₀ = t) then Pi.single b₀ 1 else 0

/-- The measured block that belongs to a detector of the block `b₀` in round `n₀`. -/
def detectorMeas (L : TimedCircuit β) (t : CheckBasis) (n₀ : ℕ) (b₀ : β) : β → F2 :=
  if .meas t b₀ ∈ L.ops n₀ then Pi.single b₀ 1 else 0

/-- The region of a detector right after step `n`. -/
def detectorY (L : TimedCircuit β) (pb : β → CheckBasis) (t : CheckBasis) (n₀ : ℕ) (b₀ : β)
    (n : ℕ) : β → F2 :=
  if n = n₀ ∨ n < n₀ ∧ ¬ L.Live n₀ b₀ then L.detectorJump pb t n₀ b₀ else 0

/-- The region of a detector before step `n`. -/
def detectorX (L : TimedCircuit β) (pb : β → CheckBasis) (t : CheckBasis) (n₀ : ℕ) (b₀ : β)
    (n : ℕ) : β → F2 :=
  if n = n₀ then L.back t (L.detectorMeas t n₀ b₀) n₀ (L.detectorJump pb t n₀ b₀)
  else if n < n₀ ∧ ¬ L.Live n₀ b₀ then L.detectorJump pb t n₀ b₀ else 0

variable {pb mb : β → CheckBasis} {n₀ : ℕ} {b₀ b : β}

theorem eq_of_detectorJump_ne_zero (h : L.detectorJump pb t n₀ b₀ b ≠ 0) :
    b = b₀ ∧ L.Live (n₀ + 1) b₀ ∧ (L.Live n₀ b₀ ∨ pb b₀ = t) := by
  unfold detectorJump at h
  split_ifs at h with h1
  · refine ⟨?_, h1⟩
    by_contra h2
    exact h (by simp [h2])
  · exact absurd rfl h

theorem eq_of_detectorMeas_ne_zero (h : L.detectorMeas t n₀ b₀ b ≠ 0) :
    b = b₀ ∧ .meas t b₀ ∈ L.ops n₀ := by
  unfold detectorMeas at h
  split_ifs at h with h1
  · refine ⟨?_, h1⟩
    by_contra h2
    exact h (by simp [h2])
  · exact absurd rfl h

theorem exists_prep_of_not_live (h : ¬ L.Live n₀ b₀) (h' : L.Live (n₀ + 1) b₀) :
    ∃ s, .prep s b₀ ∈ L.ops n₀ := by
  by_contra hne
  push Not at hne
  exact h (h'.of_succ hne)

/-- If the block of a detector is not live before step `n₀`, the step does not change the region. -/
theorem back_detector_of_not_live (hL : L.IsTransversal pb mb) (h : ¬ L.Live n₀ b₀) :
    L.back t (L.detectorMeas t n₀ b₀) n₀ (L.detectorJump pb t n₀ b₀) =
      L.detectorJump pb t n₀ b₀ := by
  have h1 : L.detectorMeas t n₀ b₀ = 0 := ite_eq_right fun h1 =>
    h (hL.live _ _ h1 (by simp) b₀ (by simp [TimedOp.support]))
  rw [h1]
  by_cases hj : L.detectorJump pb t n₀ b₀ = 0
  · rw [hj, back_zero]
  funext b
  obtain ⟨b', hb'⟩ := Function.ne_iff.1 hj
  obtain ⟨-, h2, -⟩ := eq_of_detectorJump_ne_zero hb'
  obtain ⟨s, hs⟩ := exists_prep_of_not_live h h2
  have h3 : ∀ op ∈ L.ops n₀, b₀ ∈ op.support → op = .prep s b₀ := fun op hop hb => by
    by_contra hne
    exact disjoint_left.1 (L.disjoint n₀ _ hop _ hs hne) hb (by simp [TimedOp.support])
  rw [back, sum_eq_zero fun op hop => ?_, add_zero]
  have h4 : ∀ c, c ∈ op.support → (∀ s c, op ≠ .prep s c) → L.detectorJump pb t n₀ b₀ c = 0 := by
    intro c hc hop'
    by_contra h5
    obtain ⟨rfl, -⟩ := eq_of_detectorJump_ne_zero h5
    exact hop' s c (h3 op hop hc)
  cases op with
  | cnot c d =>
    simp only [TimedOp.back, h4 c (by simp [TimedOp.support]) (by simp),
      h4 d (by simp [TimedOp.support]) (by simp), Pi.single_zero, ite_self, Pi.zero_apply]
  | meas s b' => simp [TimedOp.back]
  | _ => rfl

/-- The region of a detector right after step `n₀` lies on live blocks. -/
theorem live_of_back_ne_zero (hL : L.IsTransversal pb mb) (h : L.Live n₀ b₀)
    (hb : L.back t (L.detectorMeas t n₀ b₀) n₀ (L.detectorJump pb t n₀ b₀) b ≠ 0) :
    L.Live n₀ b := by
  by_contra hl
  refine hb ?_
  have h0 : L.detectorJump pb t n₀ b₀ b = 0 := by
    by_contra h1
    exact hl ((eq_of_detectorJump_ne_zero h1).1 ▸ h)
  rw [back, h0, zero_add]
  refine sum_eq_zero fun op hop => ?_
  by_cases hbo : b ∈ op.support
  · by_cases hp : ∃ s c, op = .prep s c
    · obtain ⟨s, c, rfl⟩ := hp
      rfl
    · push Not at hp
      exact absurd (hL.live n₀ op hop hp b hbo) hl
  · exact TimedOp.back_eq_zero hbo

/-- **The regions of the detectors.** -/
theorem isLogicalRegion_detector (hL : L.IsTransversal pb mb) (hn₀ : n₀ < L.N) (b₀ : β) :
    L.IsLogicalRegion t (L.detectorMeas t n₀ b₀) (L.detectorX pb t n₀ b₀)
      (L.detectorY pb t n₀ b₀) where
  last := by simp [detectorX, hn₀.ne', hn₀.not_gt]
  pull n _ op hop := by
    by_cases h : n = n₀
    · subst h
      simp only [detectorX, detectorY, ite_true, true_or]
      refine pull_back hop (fun b h => hL.had_notMem n b (h ▸ hop)) fun s b h hts => ⟨?_, ?_⟩
      · by_contra h1
        obtain ⟨rfl, h2⟩ := eq_of_detectorMeas_ne_zero h1
        exact hts ((hL.meas_eq _ _ _ h2).trans (hL.meas_eq _ _ _ (h ▸ hop)).symm)
      · by_contra h1
        obtain ⟨rfl, h2, -⟩ := eq_of_detectorJump_ne_zero h1
        exact h2.2 n n.lt_succ_self s (h ▸ hop)
    have hv : ∀ s b, op = .meas s b → L.detectorMeas t n₀ b₀ b = 0 := by
      rintro s b rfl
      by_contra h1
      obtain ⟨rfl, h2⟩ := eq_of_detectorMeas_ne_zero h1
      rcases lt_or_gt_of_ne h with h3 | h3
      · exact hL.notMem_support_of_meas hop h3 h2 (by simp [TimedOp.support])
      · exact hL.notMem_support_of_meas h2 h3 hop (by simp [TimedOp.support])
    have hxy : L.detectorX pb t n₀ b₀ n = L.detectorY pb t n₀ b₀ n := by
      simp only [detectorX, detectorY, h, ite_false, false_or]
    have hz : ∀ b ∈ op.support, L.detectorY pb t n₀ b₀ n b = 0 := by
      intro b hb
      by_contra h1
      simp only [detectorY, h, false_or] at h1
      split_ifs at h1 with h2
      · obtain ⟨rfl, h3, -⟩ := eq_of_detectorJump_ne_zero h1
        obtain ⟨s, hs⟩ := exists_prep_of_not_live h2.2 h3
        exact hL.notMem_support_of_prep hs h2.1 hop hb
      · exact h1 rfl
    rw [hxy]
    cases op with
    | prep s b | idle b => exact ⟨rfl, rfl⟩
    | had b => exact absurd hop (hL.had_notMem n b)
    | cnot c d =>
      have hc := hz c (by simp [TimedOp.support])
      have hd := hz d (by simp [TimedOp.support])
      exact ⟨rfl, rfl, rfl, by simp [hc, hd], by simp [hc, hd]⟩
    | meas s b =>
      have hb := hz b (by simp [TimedOp.support])
      exact ⟨rfl, by rw [hv s b rfl, add_zero], fun _ => ⟨hv s b rfl, hb⟩⟩
  stay n _ b hb := by
    by_cases h : n = n₀
    · subst h
      simp only [detectorX, detectorY, ite_true, true_or, back_eq_self hb]
    · simp only [detectorX, detectorY, h, ite_false, false_or]
  live n _ b hb := by
    by_cases h : n = n₀
    · subst h
      have h1 : L.detectorJump pb t n b₀ b = 0 := by
        by_contra h1
        obtain ⟨rfl, h2, -⟩ := eq_of_detectorJump_ne_zero h1
        exact hb h2
      simp [detectorX, detectorY, h1]
    by_cases h' : n + 1 = n₀
    · subst h'
      simp only [detectorX, detectorY, h, false_or, ite_true, n.lt_succ_self, true_and]
      by_cases hl : L.Live (n + 1) b₀
      · rw [ite_eq_right (not_not.2 hl)]
        by_contra h1
        exact hb (live_of_back_ne_zero hL hl (Ne.symm h1))
      · rw [ite_eq_left hl, back_detector_of_not_live hL hl]
    · have h1 : n < n₀ ↔ n + 1 < n₀ := by omega
      simp only [detectorX, detectorY, h, h', ite_false, false_or, h1]

/-- The region of a detector at the start lies on blocks prepared in the basis `t`. -/
theorem eq_of_detectorX_zero_ne_zero (hL : L.IsTransversal pb mb)
    (h : L.detectorX pb t n₀ b₀ 0 b ≠ 0) : pb b = t := by
  have h0 : ∀ b, ¬ L.Live 0 b := fun b hb => by
    obtain ⟨⟨m, hm, -⟩, -⟩ := hb
    omega
  have key : ∀ {m}, ¬ L.Live m b₀ → L.detectorJump pb t m b₀ b ≠ 0 → pb b = t := by
    intro m hm h1
    obtain ⟨rfl, -, h2⟩ := eq_of_detectorJump_ne_zero h1
    exact h2.resolve_left hm
  unfold detectorX at h
  split_ifs at h with h1 h2
  · subst h1
    rw [back_detector_of_not_live hL (h0 _)] at h
    exact key (h0 _) h
  · exact key h2.2 h
  · exact absurd rfl h

end Detector

end TimedCircuit
