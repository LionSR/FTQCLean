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

variable {ι V : Type*} [DecidableEq ι] [DecidableEq V]

/-! ### The toggle form of the half-weight inequality -/

omit [DecidableEq V] in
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

omit [DecidableEq V] in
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
theorem marks_symmDiff_apply_of_not_incident [Finite ι] (ends : ι → V × V) (A B : Finset ι) {v : V}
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

omit [DecidableEq V] in
private theorem symmDiff_inter' (A B C : Finset ι) : (A ∆ B) ∩ C = (A ∩ C) ∆ (B ∩ C) := by
  ext
  simp only [mem_inter, mem_symmDiff]
  tauto

/-- The decisions committed by window `j` are those of its decoder on `com j`, when the commit
sets are pairwise disjoint. -/
theorem committed_inter_com (ends : ι → V × V) (W : WindowSchedule ι V n)
    (dec : Fin n → (V → F2) → Finset ι) (F : Finset ι)
    (hdisj : ∀ j k : Fin n, j ≠ k → Disjoint (W.com j) (W.com k)) (j : Fin n) :
    ∀ k : ℕ, committed ends W dec F k ∩ W.com j =
      if (j : ℕ) < k then windowOutput ends W dec F j ∩ W.com j else ∅
  | 0 => by simp [committed]
  | k + 1 => by
    have ih := committed_inter_com ends W dec F hdisj j k
    by_cases hk : k < n
    · rw [committed_succ ends W dec F ⟨k, hk⟩, symmDiff_inter', ih]
      rcases lt_trichotomy (j : ℕ) k with h | h | h
      · have hne : (⟨k, hk⟩ : Fin n) ≠ j := fun e => by rw [← e] at h; simp at h
        have : windowOutput ends W dec F ⟨k, hk⟩ ∩ W.com ⟨k, hk⟩ ∩ W.com j = ∅ := by
          rw [inter_assoc, disjoint_iff_inter_eq_empty.mp (hdisj _ _ hne), inter_empty]
        rw [this]
        simp [h, show (j : ℕ) < k + 1 by omega]
      · have hj : j = ⟨k, hk⟩ := Fin.ext h
        subst hj
        simp [inter_assoc]
      · have hne : (⟨k, hk⟩ : Fin n) ≠ j := fun e => by rw [← e] at h; simp at h
        have : windowOutput ends W dec F ⟨k, hk⟩ ∩ W.com ⟨k, hk⟩ ∩ W.com j = ∅ := by
          rw [inter_assoc, disjoint_iff_inter_eq_empty.mp (hdisj _ _ hne), inter_empty]
        rw [this]
        simp [show ¬(j : ℕ) < k by omega, show ¬(j : ℕ) < k + 1 by omega]
    · rw [committed_succ_of_le ends W dec F (by omega), ih]
      simp [show (j : ℕ) < k by omega, show (j : ℕ) < k + 1 by omega]

/-- The global residual agrees, on the labels committed by window `j`, with the residual of
window `j`. -/
theorem residual_inter_com (ends : ι → V × V) (W : WindowSchedule ι V n)
    (dec : Fin n → (V → F2) → Finset ι) (F : Finset ι)
    (hdisj : ∀ j k : Fin n, j ≠ k → Disjoint (W.com j) (W.com k)) (j : Fin n) :
    (F ∆ committed ends W dec F n) ∩ W.com j = (F ∆ windowOutput ends W dec F j) ∩ W.com j := by
  rw [symmDiff_inter', committed_inter_com ends W dec F hdisj j n, symmDiff_inter']
  simp only [j.isLt, ↓reduceIte]

/-- Commits of windows after `j` that avoid the vertex `v` leave its parity unchanged. -/
private theorem marks_committed_eq [Finite ι] (ends : ι → V × V) (W : WindowSchedule ι V n)
    (dec : Fin n → (V → F2) → Finset ι) (F : Finset ι) {v : V} (j : Fin n)
    (later : ∀ k : Fin n, j < k → ∀ i ∈ W.com k, ¬Incident ends i v) :
    ∀ m : ℕ, marks ends (F ∆ committed ends W dec F (j + 1 + m)) v =
      marks ends (F ∆ committed ends W dec F (j + 1)) v
  | 0 => rfl
  | m + 1 => by
    rw [← marks_committed_eq ends W dec F j later m, show (j : ℕ) + 1 + (m + 1) =
      (j + 1 + m) + 1 by omega]
    by_cases hk : (j : ℕ) + 1 + m < n
    · rw [committed_succ ends W dec F ⟨_, hk⟩, ← symmDiff_assoc]
      refine marks_symmDiff_apply_of_not_incident ends _ _ fun i hi => ?_
      exact later ⟨_, hk⟩ (by simp [Fin.lt_def]; omega) i (mem_inter.mp hi).2
    · rw [committed_succ_of_le ends W dec F (by omega)]

/-- **Commit/carry consistency** (DKLP §6.2). Suppose that the decoder of each window uses only
its own labels and meets the parities it is given at its interior, and that every non-boundary
vertex `v` is interior to a window `j` that commits every label it may use at `v`, while no
later window commits a label at `v`. Then the corrections committed by all the windows form a
global correction: the global residual is closed relative to the boundary. -/
theorem isRelClosed_committed [Finite ι] (ends : ι → V × V) (bd : V → Prop)
    (W : WindowSchedule ι V n)
    (dec : Fin n → (V → F2) → Finset ι) (F : Finset ι)
    (hlab : ∀ j τ, dec j τ ⊆ W.lab j)
    (hsyn : ∀ j v, W.int j v →
      marks ends (windowOutput ends W dec F j) v = windowTarget ends W dec F j v)
    (cover : ∀ v, ¬bd v → ∃ j : Fin n, W.int j v ∧
      (∀ i ∈ W.lab j, Incident ends i v → i ∈ W.com j) ∧
      ∀ k : Fin n, j < k → ∀ i ∈ W.com k, ¬Incident ends i v) :
    IsRelClosed ends bd (F ∆ committed ends W dec F n) := by
  intro v hv
  obtain ⟨j, hint, hcom, later⟩ := cover v hv
  have key := marks_committed_eq ends W dec F j later (n - (j + 1))
  rw [show (j : ℕ) + 1 + (n - (j + 1)) = n by have := j.isLt; omega] at key
  rw [key, committed_succ ends W dec F j, ← symmDiff_assoc, marks_symmDiff, Pi.add_apply]
  have hout : marks ends (windowOutput ends W dec F j ∩ W.com j) v =
      marks ends (windowOutput ends W dec F j) v := by
    have split : windowOutput ends W dec F j =
        (windowOutput ends W dec F j ∩ W.com j) ∆ (windowOutput ends W dec F j \ W.com j) := by
      ext i
      simp only [mem_symmDiff, mem_inter, mem_sdiff]
      tauto
    conv_rhs => rw [split]
    refine (marks_symmDiff_apply_of_not_incident ends _ _ fun i hi hinc => ?_).symm
    exact (mem_sdiff.mp hi).2 (hcom i (hlab j _ (mem_sdiff.mp hi).1) hinc)
  rw [hout, hsyn j v hint]
  exact F2.add_self _

/-- **Carried defects** (DKLP §6.2, the boundary of `E'_keep`). If the earlier windows commit
no label that window `j` may use, then at the interior of window `j` the parities of the window
residual `(F ∩ lab j) ∆ D_j` are those of `(F ∆ K_j) \ lab j`: faults and earlier commits on
labels outside the window. -/
theorem marks_windowResidual [Finite ι] (ends : ι → V × V) (W : WindowSchedule ι V n)
    (dec : Fin n → (V → F2) → Finset ι) (F : Finset ι) (j : Fin n)
    (hearly : ∀ k : Fin n, k < j → Disjoint (W.com k) (W.lab j))
    (hsyn : ∀ v, W.int j v →
      marks ends (windowOutput ends W dec F j) v = windowTarget ends W dec F j v)
    {v : V} (hv : W.int j v) :
    marks ends ((F ∩ W.lab j) ∆ windowOutput ends W dec F j) v =
      marks ends ((F ∆ committed ends W dec F j) \ W.lab j) v := by
  have hK : Disjoint (committed ends W dec F j) (W.lab j) := disjoint_left.mpr fun i hi hl => by
    obtain ⟨k, hk, hc⟩ := mem_committed ends W dec F j hi
    exact disjoint_left.mp (hearly k (Fin.lt_def.mpr hk)) hc hl
  have split : F ∆ committed ends W dec F j =
      (F ∩ W.lab j) ∆ ((F ∆ committed ends W dec F j) \ W.lab j) := by
    ext i
    have := fun h : i ∈ committed ends W dec F j => disjoint_left.mp hK h
    simp only [mem_symmDiff, mem_inter, mem_sdiff]
    by_cases h1 : i ∈ committed ends W dec F j <;> by_cases h2 : i ∈ W.lab j <;>
      simp_all
  have ht := hsyn v hv
  rw [windowTarget, split, marks_symmDiff, Pi.add_apply] at ht
  rw [marks_symmDiff, Pi.add_apply, ht, ← add_assoc, F2.add_self, zero_add]

/-! ### The window bound -/

/-- A union bound over finitely many events. -/
theorem sum_exists_le {κ Ω : Type*} [Fintype κ] [Fintype Ω] (w : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (P : κ → Ω → Prop) [∀ j, DecidablePred (P j)]
    [DecidablePred fun x => ∃ j, P j x] :
    ∑ x with (∃ j, P j x), w x ≤ ∑ j, ∑ x with P j x, w x := by
  classical
  have : univ.filter (fun x => ∃ j, P j x) = univ.biUnion fun j => univ.filter (P j) := by
    ext x
    simp
  rw [this]
  exact sum_biUnion_le_sum_of_nonneg _ _ _ fun x => hw x

open scoped Classical in
/-- **The window bound** (DKLP §6.2 with the counting of §5.3). Let the decoder of each window
use only its own labels, meet the parities it is given at its interior, and have minimum cost
among the sets of its labels that meet them. For local stochastic noise with per-label moment
factor at most `u`, and windows of degree at most `D + 1`, the probability that the residual
`(F ∩ lab j) ∆ D_j` of some window `j` contains a relative polygon closed at the interior of
the window with at least `ℓ` labels is at most the sum over the windows of
`2 |lab j| / D · (D u) ^ ℓ / (1 - D u)`. -/
theorem sum_windowPolygon_le [Fintype ι] [Finite V] (ends : ι → V × V)
    (good : ∀ i, (ends i).1 ≠ (ends i).2)
    (W : WindowSchedule ι V n) (dec : Fin n → (V → F2) → Finset ι)
    {D : ℕ} (hD : 1 ≤ D) (deg : ∀ j x, degreeIn ends (W.lab j) x ≤ D + 1) (c : ι → ℕ)
    {w : Finset ι → ℝ} {p : ι → ℝ} (noise : IsLocalStochastic w p) {b : ℝ} (hb : 1 ≤ b)
    {u : ℝ} (hu : 0 ≤ u) (factor : ∀ i, (1 - p i) / b ^ c i + p i * b ^ c i ≤ u)
    (hr : D * u < 1) (hlab : ∀ j τ, dec j τ ⊆ W.lab j)
    (hsyn : ∀ F j v, W.int j v →
      marks ends (windowOutput ends W dec F j) v = windowTarget ends W dec F j v)
    (hmin : ∀ F j G, G ⊆ W.lab j →
      (∀ v, W.int j v → marks ends G v = windowTarget ends W dec F j v) →
      labelCost c (windowOutput ends W dec F j) ≤ labelCost c G)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∑ F with (∃ j : Fin n, ∃ C ⊆ (F ∩ W.lab j) ∆ windowOutput ends W dec F j,
        (∀ v, W.int j v → marks ends C v = 0) ∧ IsWalkSet ends C ∧ ℓ ≤ C.card), w F ≤
      ∑ j : Fin n, 2 * ((W.lab j).card : ℝ) / D * (D * u) ^ ℓ / (1 - D * u) := by
  refine (sum_exists_le w noise.nonneg _).trans (sum_le_sum fun j _ => ?_)
  refine sum_le_of_walk_witness ends (W.lab j) hD (deg j) (fun i _ => good i) w noise.nonneg _
    (fun C F => labelCost c C ≤ 2 * labelCost c (C ∩ F)) hu hr hℓ ?_ ?_
  · intro F hF
    obtain ⟨C, sub, closed, walk, long⟩ := hF
    have hout := hlab j (windowTarget ends W dec F j)
    have hC : C ⊆ W.lab j := fun i hi => by
      rcases mem_symmDiff.mp (sub hi) with ⟨h, -⟩ | ⟨h, -⟩
      · exact (mem_inter.mp h).2
      · exact hout h
    refine ⟨C, hC, walk, long, half_weight_of_toggle c (C := windowOutput ends W dec F j)
      (fun i hi => ?_) ?_⟩
    · have := sub hi
      simp only [mem_symmDiff, mem_inter] at this ⊢
      tauto
    · refine hmin F j _ (fun i hi => ?_) fun v hv => ?_
      · rcases mem_symmDiff.mp hi with ⟨h, -⟩ | ⟨h, -⟩
        · exact hout h
        · exact hC h
      · rw [marks_symmDiff, Pi.add_apply, closed v hv, add_zero, hsyn F j v hv]
  · intro C _
    refine (sum_heavy_le noise c C hb).trans ?_
    calc _ ≤ ∏ _i ∈ C, u := prod_le_prod₀ (fun i _ => factor_nonneg (noise.rate_nonneg i) hb)
          fun i _ => factor i
      _ = _ := prod_const _

open scoped Classical in
/-- **Linear in the number of windows.** If every window has at most `M` labels, the bound of
`sum_windowPolygon_le` is at most `n · 2 M / D · (D u) ^ ℓ / (1 - D u)`. -/
theorem sum_windowPolygon_le_uniform [Fintype ι] [Finite V] (ends : ι → V × V)
    (good : ∀ i, (ends i).1 ≠ (ends i).2)
    (W : WindowSchedule ι V n) (dec : Fin n → (V → F2) → Finset ι)
    {D : ℕ} (hD : 1 ≤ D) (deg : ∀ j x, degreeIn ends (W.lab j) x ≤ D + 1) (c : ι → ℕ)
    {w : Finset ι → ℝ} {p : ι → ℝ} (noise : IsLocalStochastic w p) {b : ℝ} (hb : 1 ≤ b)
    {u : ℝ} (hu : 0 ≤ u) (factor : ∀ i, (1 - p i) / b ^ c i + p i * b ^ c i ≤ u)
    (hr : D * u < 1) (hlab : ∀ j τ, dec j τ ⊆ W.lab j)
    (hsyn : ∀ F j v, W.int j v →
      marks ends (windowOutput ends W dec F j) v = windowTarget ends W dec F j v)
    (hmin : ∀ F j G, G ⊆ W.lab j →
      (∀ v, W.int j v → marks ends G v = windowTarget ends W dec F j v) →
      labelCost c (windowOutput ends W dec F j) ≤ labelCost c G)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {M : ℕ} (hM : ∀ j, (W.lab j).card ≤ M) :
    ∑ F with (∃ j : Fin n, ∃ C ⊆ (F ∩ W.lab j) ∆ windowOutput ends W dec F j,
        (∀ v, W.int j v → marks ends C v = 0) ∧ IsWalkSet ends C ∧ ℓ ≤ C.card), w F ≤
      n * (2 * (M : ℝ) / D * (D * u) ^ ℓ / (1 - D * u)) := by
  refine (sum_windowPolygon_le ends good W dec hD deg c noise hb hu factor hr hlab hsyn hmin
    hℓ).trans ?_
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hden : 0 < 1 - D * u := by linarith
  calc _ ≤ ∑ _j : Fin n, 2 * (M : ℝ) / D * (D * u) ^ ℓ / (1 - D * u) := by
        refine sum_le_sum fun j _ => ?_
        have := hM j
        gcongr
    _ = _ := by simp

end LabelledCycles
