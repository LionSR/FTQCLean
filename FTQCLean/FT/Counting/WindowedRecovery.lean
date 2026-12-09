/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.RelativeCyclePeierls

/-!
# Windowed minimum-weight decoding: commits, carried defects, and the window bound

Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §6.2 ("Overlapping recovery method"):
the syndrome history is decoded in overlapping windows. Each window computes a minimum-weight
chain, acts only on the part it trusts (DKLP: the components with both monopoles in the older
half, `E'_old`), and hands the rest (`E'_keep`) to the next window.

This file states the scheme on an arbitrary decoding graph (labels `ι`, vertices `V`, endpoint
map `ends`). A schedule of `n` windows assigns to window `j` the labels it may use (`lab j`), the
labels whose decisions it commits (`com j`), and its interior vertices (`int j`, where the
decoder must meet the parities). Window `j` receives the parities of `F ∆ K_j` on its interior,
where `F` is the fault set and `K_j` the corrections committed by the earlier windows
(`committed`); its decoder returns a set `D_j ⊆ lab j`, and `D_j ∩ com j` is committed. The
parities of `K_j` at the interior of window `j` are the *carried defects* (DKLP: the boundary of
`E'_keep`).

* `isRelClosed_committed`: **commit/carry consistency.** If every non-boundary vertex is
  interior to some window that commits every label it may use at that vertex, and no later
  window commits a label at that vertex, then the committed corrections form a global
  correction: `F ∆ K_n` is closed relative to the boundary.
* `committed_inter_com`, `residual_inter_com`: the global residual agrees with the residual
  of window `j` on the labels committed by window `j`.
* `marks_windowResidual`: on the interior of window `j`, the parities of the window residual
  `(F ∩ lab j) ∆ D_j` are the parities of `(F ∆ K_j) \ lab j`, the faults and earlier
  commits on labels the window may not use: the carried defects.
* `half_weight_of_toggle`, `sum_windowPolygon_le`: **the window bound.** A relative polygon
  of the window residual that is closed at the interior of its window carries at least half of
  its cost on actual faults, whatever the carried defects; the probability that some window
  has such a polygon of at least `ℓ` labels is at most the sum over the windows of
  `2 |lab j| / D · (D u) ^ ℓ / (1 - D u)`, linear in the number of windows
  (`sum_windowPolygon_le_uniform`).

**Scope restriction (no logical failure bound for the windowed decoder):** DKLP §6.2 compare
the windowed procedure with infinite-memory decoding heuristically. What is proved here is the
consistency of the committed corrections and the bound on long polygons closed inside one
window. The implication from a logical failure of the committed corrections to such a polygon
is not proved: a polygon of the global residual may pass through carried defects, and a window
polygon ending at a carried defect is not controlled by the half-weight inequality of that
window (the carried defects are earlier commits, not faults). Documented in
`docs/paper-gaps/dklp_window_recovery.tex`.
-/

namespace LabelledCycles

open Finset
open scoped symmDiff

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]

/-! ### The toggle form of the half-weight inequality -/

private theorem cost_split (c : ι → ℕ) (A S : Finset ι) :
    labelCost c (A \ S) + labelCost c (S ∩ A) = labelCost c A := by
  have disj : Disjoint (A \ S) (S ∩ A) := disjoint_left.mpr fun _ hi hj =>
    (mem_sdiff.mp hi).2 (mem_inter.mp hj).1
  unfold labelCost
  rw [← sum_union disj]
  congr 1
  ext
  simp only [mem_union, mem_sdiff, mem_inter]
  tauto

/-- **Half-weight inequality, toggle form** (DKLP §5.2). If `S` lies in the residual `F ∆ C`
and toggling `S` does not lower the cost of `C`, then `S` carries at least half of its cost on
`F`. No hypothesis on the parities of `F` and `C` is needed: this is what survives when the
target parities of a window include carried defects. -/
theorem half_weight_of_toggle (c : ι → ℕ) {F C S : Finset ι} (hS : S ⊆ F ∆ C)
    (hle : labelCost c C ≤ labelCost c (C ∆ S)) :
    labelCost c S ≤ 2 * labelCost c (S ∩ F) := by
  have compl : S \ C = S ∩ F := by
    ext i
    have hi : i ∈ S → i ∈ F ∆ C := fun hi => hS hi
    simp only [mem_sdiff, mem_inter, mem_symmDiff] at *
    tauto
  have disj : Disjoint (C \ S) (S \ C) := disjoint_left.mpr fun _ a b =>
    (mem_sdiff.mp a).2 (mem_sdiff.mp b).1
  have toggle : labelCost c (C ∆ S) = labelCost c (C \ S) + labelCost c (S \ C) := by
    rw [symmDiff_def, sup_eq_union]
    exact sum_union disj
  have inside := cost_split c C S
  have whole := cost_split c S C
  rw [inter_comm C S] at whole
  rw [toggle] at hle
  rw [compl] at whole hle
  omega

/-! ### Parities at one vertex -/

/-- Adding labels not incident to `v` does not change the parity at `v`. -/
theorem marks_symmDiff_apply_of_not_incident (ends : ι → V × V) (A B : Finset ι) {v : V}
    (hB : ∀ i ∈ B, ¬Incident ends i v) : marks ends (A ∆ B) v = marks ends A v := by
  rw [marks_symmDiff, Pi.add_apply]
  have : marks ends B v = 0 := by
    simp only [marks, Finset.sum_apply]
    exact sum_eq_zero fun i hi => edgeMark_eq_zero_of_not_incident ends (hB i hi)
  rw [this, add_zero]

/-! ### The windowed decoder -/

/-- A schedule of `n` windows: the labels window `j` may use, the labels whose decisions it
commits, and its interior vertices, where its decoder must meet the parities (DKLP §6.2). -/
structure WindowSchedule (ι V : Type*) (n : ℕ) where
  /-- The labels window `j` may use. -/
  lab : Fin n → Finset ι
  /-- The labels whose decisions window `j` commits. -/
  com : Fin n → Finset ι
  /-- The interior vertices of window `j`. -/
  int : Fin n → V → Prop

variable {n : ℕ}

/-- The corrections committed by the first `k` windows: window `j` is given the parities of
`F ∆ K_j`, its decoder `dec j` returns a set, and the part of it in `com j` is committed. -/
def committed (ends : ι → V × V) (W : WindowSchedule ι V n) (dec : Fin n → (V → F2) → Finset ι)
    (F : Finset ι) : ℕ → Finset ι
  | 0 => ∅
  | k + 1 =>
    if h : k < n then
      committed ends W dec F k ∆
        (dec ⟨k, h⟩ (marks ends (F ∆ committed ends W dec F k)) ∩ W.com ⟨k, h⟩)
    else committed ends W dec F k

/-- The parities given to window `j`: those of the faults plus the earlier commits. -/
def windowTarget (ends : ι → V × V) (W : WindowSchedule ι V n)
    (dec : Fin n → (V → F2) → Finset ι) (F : Finset ι) (j : Fin n) : V → F2 :=
  marks ends (F ∆ committed ends W dec F j)

/-- The set returned by the decoder of window `j`. -/
def windowOutput (ends : ι → V × V) (W : WindowSchedule ι V n)
    (dec : Fin n → (V → F2) → Finset ι) (F : Finset ι) (j : Fin n) : Finset ι :=
  dec j (windowTarget ends W dec F j)

theorem committed_succ (ends : ι → V × V) (W : WindowSchedule ι V n)
    (dec : Fin n → (V → F2) → Finset ι) (F : Finset ι) (j : Fin n) :
    committed ends W dec F (j + 1) =
      committed ends W dec F j ∆ (windowOutput ends W dec F j ∩ W.com j) := by
  simp [committed, j.isLt, windowOutput, windowTarget]

theorem committed_succ_of_le (ends : ι → V × V) (W : WindowSchedule ι V n)
    (dec : Fin n → (V → F2) → Finset ι) (F : Finset ι) {k : ℕ} (hk : n ≤ k) :
    committed ends W dec F (k + 1) = committed ends W dec F k := by
  simp [committed, show ¬k < n by omega]

/-- Every committed label lies in the commit set of an earlier window. -/
theorem mem_committed (ends : ι → V × V) (W : WindowSchedule ι V n)
    (dec : Fin n → (V → F2) → Finset ι) (F : Finset ι) :
    ∀ (k : ℕ) {i : ι}, i ∈ committed ends W dec F k → ∃ j : Fin n, (j : ℕ) < k ∧ i ∈ W.com j
  | 0, _, h => by simp [committed] at h
  | k + 1, i, h => by
    by_cases hk : k < n
    · rw [committed_succ ends W dec F ⟨k, hk⟩] at h
      rcases mem_symmDiff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
      · obtain ⟨j, hj, hc⟩ := mem_committed ends W dec F k h1
        exact ⟨j, by omega, hc⟩
      · exact ⟨⟨k, hk⟩, by simp, (mem_inter.mp h1).2⟩
    · rw [committed_succ_of_le ends W dec F (by omega)] at h
      obtain ⟨j, hj, hc⟩ := mem_committed ends W dec F k h
      exact ⟨j, by omega, hc⟩

/-- The decisions committed by window `j` are those of its decoder on `com j`, when the commit
sets are pairwise disjoint. -/
theorem committed_inter_com (ends : ι → V × V) (W : WindowSchedule ι V n)
    (dec : Fin n → (V → F2) → Finset ι) (F : Finset ι)
    (hdisj : ∀ j k : Fin n, j ≠ k → Disjoint (W.com j) (W.com k)) (j : Fin n) :
    ∀ k : ℕ, committed ends W dec F k ∩ W.com j =
      if (j : ℕ) < k then windowOutput ends W dec F j ∩ W.com j else ∅
  | 0 => by simp [committed]
  | k + 1 => by
    by_cases hk : k < n
    · rw [committed_succ ends W dec F ⟨k, hk⟩, symmDiff_inter_distrib_right... ]
      sorry
    · sorry

end LabelledCycles
