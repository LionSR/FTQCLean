/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.ParSched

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

-- SKEL unit=g10.lin_span size=S route=wlen = |wcells| + 1, |wcells| = sum over qs of gap (as in
--   wlen_le); qs is nodup with toFinset = blk (QK.nodup_qs, QK.mem_qs); gap_le_span termwise
/-- **The wait locations before `j`** are at most the spans of its qubits. -/
theorem wlen_le_span (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) (j : Fin (n + 2)) :
    A.wlen τ j ≤ 1 + ∑ q ∈ A.blk j, A.span τ q := by
  sorry

/-- **A uniform bound on the wait locations before a location**: one plus the sum of all
spans. -/
theorem wlen_le_sum_span (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) (j : Fin (n + 2)) :
    A.wlen τ j ≤ 1 + ∑ q, A.span τ q :=
  (A.wlen_le_span τ j).trans
    (Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.subset_univ _)) 1)

-- SKEL unit=g10.lin_span size=M route=fix q; list the locations of onQ q in increasing order
--   j₁ < … < j_m (Finset.sort); lt_of_isSched makes τ strictly increasing along it; gap j₁ q = 0
--   (prev = none) and gap j_{k+1} q ≤ τ j_{k+1} - τ j_k - 1 (prev = j_k by prev_eq_some_iff);
--   telescope: the sum is ≤ τ j_m - τ j₁ ≤ span (sub_le_span); induction on m
/-- **The idle steps of one qubit**: summed over the locations on `q`, at most the span of
`q`, for a valid schedule. -/
theorem sum_gap_le_span {A : QSpec Q n Out} {τ : Fin (n + 2) → ℕ} (h : A.IsSched τ) (q : Q) :
    ∑ j ∈ A.onQ q, A.gap τ j q ≤ A.span τ q := by
  sorry

-- SKEL unit=g10.lin_span size=S route=wtot = Σ_j (1 + Σ_{q ∈ blk j} gap j q) (as in
--   wlen_le_span, with equality); swap the sums (Finset.sum_comm' / sum_filter) into
--   Σ_q Σ_{j ∈ onQ q} gap j q and apply sum_gap_le_span
/-- **The size of the filled circuit of a valid schedule**: the locations plus the spans of
the qubits. -/
theorem wtot_le_span {A : QSpec Q n Out} {τ : Fin (n + 2) → ℕ} (h : A.IsSched τ) :
    A.wtot τ ≤ (n + 2) + ∑ q, A.span τ q := by
  sorry

/-- The number of locations of the filled circuit of a valid schedule. -/
theorem wn_add_two_le_span {A : QSpec Q n Out} {τ : Fin (n + 2) → ℕ} (h : A.IsSched τ) :
    A.wn τ + 2 ≤ (n + 2) + ∑ q, A.span τ q := by
  rw [A.wn_add_two τ]
  exact wtot_le_span h

end QSpec

end MemTower

end HilbertMB
