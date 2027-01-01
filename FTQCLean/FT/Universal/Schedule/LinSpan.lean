/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.Schedule.ParSched

/-!
# The wait locations of a schedule, counted by the spans of the qubits

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1 (item 3: a
wait location on every qubit idle at a time step) and Theorem 10.4 (the fault-tolerant circuit
has `O(T polylog (T / ε))` locations, wait locations included).

The filled circuit `QSpec.wfill A τ` of a schedule `τ` has `QSpec.wtot A τ` locations: every
location `j` and the wait locations before it on its qubits. Under a valid schedule two
locations on one qubit never share a step, so the wait locations on a qubit `q` number at most
the steps between its first and its last location, the span of `q`. This file bounds the size
of the filled circuit by the number of locations plus the sum of the spans, and the number of
wait locations before one location by the spans of its qubits. These are the bounds that make
the size linear in the number of locations of a schedule without long idle stretches.

## Main definitions

* `QSpec.onQ`: the locations acting on a qubit.
* `QSpec.span`: the largest number of steps between two locations on a qubit.

## Main statements

* `QSpec.wlen_le_span`, `QSpec.wlen_le_sum_span`: the wait locations before one location.
* `QSpec.wtot_le_span`: the size of the filled circuit of a valid schedule.
-/

open Finset

namespace HilbertMB

namespace MemTower

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}

/-- **The locations acting on the qubit `q`.** -/
def onQ (A : QSpec Q n Out) (q : Q) : Finset (Fin (n + 2)) :=
  univ.filter fun j => q ∈ A.blk j

/-- **The span of the qubit `q` under the schedule `τ`**: the largest number of steps from one
location on `q` to another; `0` if at most one location acts on `q`. -/
def span (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) (q : Q) : ℕ :=
  (A.onQ q ×ˢ A.onQ q).sup fun p => τ p.2 - τ p.1

/-- The locations acting on `q` are those whose qubits contain `q`. -/
@[simp]
theorem mem_onQ (A : QSpec Q n Out) {q : Q} {j : Fin (n + 2)} : j ∈ A.onQ q ↔ q ∈ A.blk j := by
  simp [onQ]

/-- Two locations on `q` are at most the span of `q` apart. -/
theorem sub_le_span (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) {q : Q} {i j : Fin (n + 2)}
    (hi : q ∈ A.blk i) (hj : q ∈ A.blk j) : τ j - τ i ≤ A.span τ q := by
  have h : (i, j) ∈ A.onQ q ×ˢ A.onQ q :=
    Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  exact Finset.le_sup (f := fun p : Fin (n + 2) × Fin (n + 2) => τ p.2 - τ p.1) h

/-- **Under a valid schedule the locations on one qubit come at increasing steps.** -/
theorem lt_of_isSched {A : QSpec Q n Out} {τ : Fin (n + 2) → ℕ} (h : A.IsSched τ)
    {i j : Fin (n + 2)} (hij : i < j) {q : Q} (hi : q ∈ A.blk i) (hj : q ∈ A.blk j) :
    τ i < τ j := by
  by_contra hc
  exact Finset.disjoint_left.mp (h i j hij (not_lt.mp hc)).1 hi hj

/-- The idle steps of a qubit `q` of `j` before `j` are at most the span of `q`. -/
theorem gap_le_span (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) {j : Fin (n + 2)} {q : Q}
    (hq : q ∈ A.blk j) : A.gap τ j q ≤ A.span τ q := by
  unfold gap
  split_ifs
  · exact Nat.zero_le _
  · rcases hp : A.prev j q with _ | i
    · exact Nat.zero_le _
    · have hi := ((A.prev_eq_some_iff).mp hp).2.1
      have := A.sub_le_span τ hi hq
      simp only [Option.elim]
      omega

/-- **The wait locations before `j`**: one for every idle step of every qubit of `j`, and `j`
itself. -/
theorem wlen_eq_sum_gap (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) (j : Fin (n + 2)) :
    A.wlen τ j = 1 + ∑ q ∈ A.blk j, A.gap τ j q := by
  have hblk : (A.kind j).qs.toFinset = A.blk j := by
    ext q
    simp [QK.mem_qs, blk]
  rw [wlen, ← hblk, List.sum_toFinset _ (QK.nodup_qs (A.valid j)), add_comm]
  simp [wcells, List.length_flatMap]

/-- **The wait locations before `j`** are at most the spans of its qubits. -/
theorem wlen_le_span (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) (j : Fin (n + 2)) :
    A.wlen τ j ≤ 1 + ∑ q ∈ A.blk j, A.span τ q := by
  rw [wlen_eq_sum_gap]
  exact Nat.add_le_add_left (Finset.sum_le_sum fun q hq => A.gap_le_span τ hq) 1

/-- **A uniform bound on the wait locations before a location**: one plus the sum of all
spans. -/
theorem wlen_le_sum_span (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) (j : Fin (n + 2)) :
    A.wlen τ j ≤ 1 + ∑ q, A.span τ q :=
  (A.wlen_le_span τ j).trans
    (Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.subset_univ _)) 1)

/-- **The idle steps of `q` up to a location `j` on `q`**: for a valid schedule, there is a
location `a` on `q` such that the idle steps of `q` before the locations on `q` up to `j` are at
most the steps from `a` to `j`. -/
theorem exists_sum_gap_add_le {A : QSpec Q n Out} {τ : Fin (n + 2) → ℕ} (h : A.IsSched τ)
    {q : Q} {j : Fin (n + 2)} (hj : q ∈ A.blk j) :
    ∃ a, q ∈ A.blk a ∧ ∑ k ∈ (A.onQ q).filter (· ≤ j), A.gap τ k q + τ a ≤ τ j := by
  induction j using WellFoundedLT.induction with
  | _ j ih =>
  rcases hp : A.prev j q with _ | i
  · have hS : (A.onQ q).filter (· ≤ j) = {j} := by
      ext k
      simp only [mem_filter, mem_onQ, mem_singleton]
      refine ⟨fun ⟨hk, hkj⟩ => ?_, by rintro rfl; exact ⟨hj, le_rfl⟩⟩
      by_contra hne
      exact (A.prev_eq_none_iff).mp hp k (lt_of_le_of_ne hkj hne) hk
    refine ⟨j, hj, ?_⟩
    rw [hS, sum_singleton]
    simp [gap, hp]
  · obtain ⟨hij, hi, hmax⟩ := (A.prev_eq_some_iff).mp hp
    obtain ⟨a, ha, hsum⟩ := ih i hij hi
    have hS : (A.onQ q).filter (· ≤ j) = insert j ((A.onQ q).filter (· ≤ i)) := by
      ext k
      simp only [mem_filter, mem_onQ, mem_insert]
      refine ⟨fun ⟨hk, hkj⟩ => ?_, ?_⟩
      · rcases eq_or_lt_of_le hkj with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨hk, hmax k hlt hk⟩
      · rintro (rfl | ⟨hk, hki⟩)
        · exact ⟨hj, le_rfl⟩
        · exact ⟨hk, hki.trans hij.le⟩
    have hnot : j ∉ (A.onQ q).filter (· ≤ i) := fun hm => absurd (mem_filter.mp hm).2
      (not_le.mpr hij)
    have hg : A.gap τ j q ≤ τ j - (τ i + 1) := by
      unfold gap
      split_ifs
      · exact Nat.zero_le _
      · simp [hp]
    have hτ := lt_of_isSched h hij hi hj
    refine ⟨a, ha, ?_⟩
    rw [hS, sum_insert hnot]
    omega

/-- **The idle steps of one qubit**: summed over the locations on `q`, at most the span of
`q`, for a valid schedule. -/
theorem sum_gap_le_span {A : QSpec Q n Out} {τ : Fin (n + 2) → ℕ} (h : A.IsSched τ) (q : Q) :
    ∑ j ∈ A.onQ q, A.gap τ j q ≤ A.span τ q := by
  rcases (A.onQ q).eq_empty_or_nonempty with he | hne
  · simp [he]
  have hj := (A.onQ q).max'_mem hne
  have hjq := (A.mem_onQ).mp hj
  obtain ⟨a, ha, hsum⟩ := exists_sum_gap_add_le h hjq
  rw [filter_true_of_mem fun k hk => (A.onQ q).le_max' k hk] at hsum
  have := A.sub_le_span τ ha hjq
  omega

/-- **The size of the filled circuit of a valid schedule**: the locations plus the spans of
the qubits. -/
theorem wtot_le_span {A : QSpec Q n Out} {τ : Fin (n + 2) → ℕ} (h : A.IsSched τ) :
    A.wtot τ ≤ (n + 2) + ∑ q, A.span τ q := by
  have hswap : ∑ j, ∑ q ∈ A.blk j, A.gap τ j q = ∑ q, ∑ j ∈ A.onQ q, A.gap τ j q :=
    Finset.sum_comm' fun j q => by simp
  simp only [wtot, wlen_eq_sum_gap, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, hswap]
  exact Nat.add_le_add_left (Finset.sum_le_sum fun q _ => sum_gap_le_span h q) _

/-- The number of locations of the filled circuit of a valid schedule. -/
theorem wn_add_two_le_span {A : QSpec Q n Out} {τ : Fin (n + 2) → ℕ} (h : A.IsSched τ) :
    A.wn τ + 2 ≤ (n + 2) + ∑ q, A.span τ q := by
  rw [A.wn_add_two τ]
  exact wtot_le_span h

end QSpec

end MemTower

end HilbertMB
