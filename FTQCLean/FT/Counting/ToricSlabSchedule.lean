/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.ToricWindowedClusters

/-!
# A concrete slab schedule for the windowed toric memory

Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §6.2 ("Overlapping recovery method"):
the syndrome history of a long toric memory is decoded in overlapping windows. The cluster route
(`FTQCLean/FT/Counting/WindowedClusters.lean`, `FTQCLean/FT/Counting/ToricWindowedClusters.lean`)
bounds the logical failure of the windowed decoder for any schedule meeting the hypotheses
`LabelledCycles.ClusterSchedule` and any minimum-cardinality window decoders. This file supplies
both on the toric spacetime lattice `Toric.TimeBoundary`.

* `LabelledCycles.minDec`, `LabelledCycles.isMinWindowDecoder_minDec`: **existence of window
  decoders** on any decoding graph. Each window decoder is a minimiser of the cardinality over the
  finitely many subsets of its labels that meet the parities it is given; it is a
  minimum-cardinality window decoder as soon as each window target can be met once the earlier
  windows have met theirs.
* `Toric.TimeBoundary.slabSchedule`: **the slab schedule.** A link lies in layer `a` (the layer of
  its first end). With `n` windows, slabs of `s` layers and a buffer of `B` layers, window `k`
  commits the links of layers `k s ≤ a < (k + 1) s`, may use the links of layers
  `k s ≤ a < (k + 1) s + B`, and has the vertices of the same layers as interior; the last window
  commits and uses every link of layer at least `(n - 1) s`.
* `Toric.TimeBoundary.clusterSchedule_slab`: for `1 ≤ ℓ`, `2 ℓ ≤ s`, `ℓ ≤ B` and `1 ≤ n` the slab
  schedule satisfies `ClusterSchedule` (with the time boundaries as interior vertices), derived
  from the time span bound `abs_layer_sub_lt_card`.
* `Toric.TimeBoundary.exists_push`: a set of links below layer `c` that is closed below layer `c`
  has the parities of a set of data links of layer `c` (its spatial projection). This is what
  makes every window target solvable (`Toric.TimeBoundary.exists_window_solution`), so that
  `Toric.TimeBoundary.isMinWindowDecoder_slab` holds when `(n - 1) s ≤ T + 1`.
* `Toric.TimeBoundary.prob_winding_slab_le`, `Toric.TimeBoundary.prob_winding_slab_le_windows`:
  **the windowed toric memory.** For local stochastic noise of rate `p ≤ q ^ 6` with
  `20 e q < 1` (threshold `p < (20 e) ^ (-6)`), the projected residual of the windowed decoder
  winds with probability at most `(3T + 4) L² / (10 e) · (20 e q) ^ ℓ / (1 - 20 e q)`, and at most
  `n · 3 s L² / (10 e) · (20 e q) ^ ℓ / (1 - 20 e q)` when `T + 2 ≤ n s`: linear in the number of
  windows.

**Scope restriction (unit costs, uniform rate, perfect time boundaries):** the window decoders
minimise the number of links (DKLP weigh data and readout errors by their log-odds), the noise
has one rate `p` for all links (DKLP: `p` for data errors, `q` for readout flips), and the two
time boundaries are interior vertices (a perfect reference record and a perfect final readout).
Documented in `docs/paper-gaps/dklp02_window_recovery.tex`.
-/

namespace LabelledCycles

open Finset
open scoped symmDiff

variable {ι V : Type*} [DecidableEq ι] [DecidableEq V] {n : ℕ}

/-! ### Minimum-cardinality window decoders exist -/

open scoped Classical in
/-- The candidate corrections of window `j` for the target `τ` (DKLP §6.2): the subsets of the
labels of window `j` that meet `τ` at its interior. -/
noncomputable def windowCandidates (ends : ι → V × V) (W : WindowSchedule ι V n) (j : Fin n)
    (τ : V → F2) : Finset (Finset ι) :=
  (W.lab j).powerset.filter fun G => ∀ v, W.int j v → marks ends G v = τ v

omit [DecidableEq ι] in
/-- Membership in the candidate corrections of a window (DKLP §6.2). -/
theorem mem_windowCandidates {ends : ι → V × V} {W : WindowSchedule ι V n} {j : Fin n}
    {τ : V → F2} {G : Finset ι} :
    G ∈ windowCandidates ends W j τ ↔ G ⊆ W.lab j ∧ ∀ v, W.int j v → marks ends G v = τ v := by
  simp [windowCandidates]

open scoped Classical in
/-- **The minimum-cardinality window decoder** (DKLP §6.2 with unit costs, a finite
minimisation): window `j` returns a candidate correction of least cardinality, and `∅` when there
is none. -/
noncomputable def minDec (ends : ι → V × V) (W : WindowSchedule ι V n) :
    Fin n → (V → F2) → Finset ι := fun j τ =>
  if h : (windowCandidates ends W j τ).Nonempty then
    Classical.choose (exists_min_image _ card h) else ∅

omit [DecidableEq ι] in
/-- When window `j` has a candidate correction, `minDec` returns one of least cardinality (DKLP
§6.2, unit costs). -/
theorem minDec_spec {ends : ι → V × V} {W : WindowSchedule ι V n} {j : Fin n} {τ : V → F2}
    (h : (windowCandidates ends W j τ).Nonempty) :
    minDec ends W j τ ∈ windowCandidates ends W j τ ∧
      ∀ G ∈ windowCandidates ends W j τ, (minDec ends W j τ).card ≤ G.card := by
  simp only [minDec, h, ↓reduceDIte]
  exact Classical.choose_spec (exists_min_image _ card h)

omit [DecidableEq ι] in
/-- The minimum-cardinality window decoder uses only the labels of its window (DKLP §6.2). -/
theorem minDec_subset (ends : ι → V × V) (W : WindowSchedule ι V n) (j : Fin n) (τ : V → F2) :
    minDec ends W j τ ⊆ W.lab j := by
  by_cases h : (windowCandidates ends W j τ).Nonempty
  · exact (mem_windowCandidates.mp (minDec_spec h).1).1
  · simp [minDec, h]

/-- **Existence of minimum-cardinality window decoders** (DKLP §6.2). If, for every fault set,
the target of each window can be met by a subset of its labels as soon as the earlier windows
have met theirs, the decoder `minDec` is a minimum-cardinality window decoder. -/
theorem isMinWindowDecoder_minDec (ends : ι → V × V) (W : WindowSchedule ι V n)
    (solv : ∀ (F : Finset ι) (j : Fin n), (∀ m : Fin n, m < j → ∀ v, W.int m v →
        marks ends (windowOutput ends W (minDec ends W) F m) v =
          windowTarget ends W (minDec ends W) F m v) →
      ∃ G ⊆ W.lab j, ∀ v, W.int j v → marks ends G v = windowTarget ends W (minDec ends W) F j v) :
    IsMinWindowDecoder ends W (minDec ends W) := by
  have syn : ∀ (F : Finset ι) (k : ℕ) (hk : k < n) (v : V), W.int ⟨k, hk⟩ v →
      marks ends (windowOutput ends W (minDec ends W) F ⟨k, hk⟩) v =
        windowTarget ends W (minDec ends W) F ⟨k, hk⟩ v := by
    intro F k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk v hv
      obtain ⟨G, hG, hGv⟩ := solv F ⟨k, hk⟩ fun m hm => ih m (Fin.lt_def.mp hm) m.isLt
      have hne : (windowCandidates ends W ⟨k, hk⟩
          (windowTarget ends W (minDec ends W) F ⟨k, hk⟩)).Nonempty :=
        ⟨G, mem_windowCandidates.mpr ⟨hG, hGv⟩⟩
      exact (mem_windowCandidates.mp (minDec_spec hne).1).2 v hv
  refine ⟨minDec_subset ends W, fun F j v hv => syn F j j.isLt v hv, ?_⟩
  intro F j G hG hGv
  have hne : (windowCandidates ends W j (windowTarget ends W (minDec ends W) F j)).Nonempty :=
    ⟨G, mem_windowCandidates.mpr ⟨hG, hGv⟩⟩
  exact (minDec_spec hne).2 G (mem_windowCandidates.mpr ⟨hG, hGv⟩)

/-! ### Parities at one vertex -/

omit [DecidableEq ι] in
/-- The parity of a set of labels at one vertex is the sum of the endpoint marks (DKLP §4.2: the
syndrome is the boundary of the error chain). -/
theorem marks_apply (ends : ι → V × V) (S : Finset ι) (v : V) :
    marks ends S v = ∑ i ∈ S, edgeMark ends i v := by
  simp only [marks, Finset.sum_apply]

omit [DecidableEq ι] in
/-- A set of labels none of which meets `v` has parity `0` at `v` (DKLP §4.2). -/
theorem marks_apply_eq_zero (ends : ι → V × V) {S : Finset ι} {v : V}
    (h : ∀ i ∈ S, ¬Incident ends i v) : marks ends S v = 0 := by
  rw [marks_apply]
  exact sum_eq_zero fun i hi => edgeMark_eq_zero_of_not_incident ends (h i hi)

omit [DecidableEq ι] in
/-- Splitting a set of labels by a predicate splits its parities (DKLP §4.2). -/
theorem marks_filter_add (ends : ι → V × V) (S : Finset ι) (P : ι → Prop) [DecidablePred P]
    (v : V) :
    marks ends (S.filter P) v + marks ends (S.filter fun i => ¬P i) v = marks ends S v := by
  simp only [marks_apply]
  exact sum_filter_add_sum_filter_not S P _

/-- Commits of windows after `j` that avoid the vertex `v` leave its parity unchanged (DKLP
§6.2). -/
theorem marks_committed_add_eq [Finite ι] (ends : ι → V × V) (W : WindowSchedule ι V n)
    (dec : Fin n → (V → F2) → Finset ι) (F : Finset ι) {v : V} (j : Fin n)
    (later : ∀ k : Fin n, j < k → ∀ i ∈ W.com k, ¬Incident ends i v) :
    ∀ m : ℕ, marks ends (F ∆ committed ends W dec F (j + 1 + m)) v =
      marks ends (F ∆ committed ends W dec F (j + 1)) v
  | 0 => rfl
  | m + 1 => by
    rw [← marks_committed_add_eq ends W dec F j later m, show (j : ℕ) + 1 + (m + 1) =
      (j + 1 + m) + 1 by omega]
    by_cases hk : (j : ℕ) + 1 + m < n
    · rw [committed_succ ends W dec F ⟨_, hk⟩, ← symmDiff_assoc]
      refine marks_symmDiff_apply_of_not_incident ends _ _ fun i hi => ?_
      exact later ⟨_, hk⟩ (by simp [Fin.lt_def]; omega) i (mem_inter.mp hi).2
    · rw [committed_succ_of_le ends W dec F (by omega)]

end LabelledCycles

open Finset LabelledCycles
open scoped symmDiff

namespace Toric.TimeBoundary

variable {L T : ℕ}

/-! ### Layers -/

/-- The layer of a link (DKLP §6.2: the time coordinate on the spacetime lattice): the layer of
its first end. Data errors of round `t` and readout flips of round `t` lie in layer `t + 1`, the
error of the reference record in layer `0`. -/
def linkLayer (i : Loc L T) : ℕ := ((ends i).1.1 : ℕ)

/-- A vertex of a link lies in the layer of the link or in the next one (DKLP §4.2:
spacetime links are horizontal or vertical). -/
theorem layer_of_incident {i : Loc L T} {x : Fin (T + 3) × Site L} (h : Incident ends i x) :
    (x.1 : ℕ) = linkLayer i ∨ (x.1 : ℕ) = linkLayer i + 1 := by
  rcases h with h | h
  · left
    rw [← h]
    rfl
  · have := layer_snd i
    rw [h] at this
    exact this

/-- A connected set of `m` links spans fewer than `m` layers (DKLP §6.1–6.2, from
`abs_layer_sub_lt_card`). -/
theorem linkLayer_lt_add_card {X : Finset (Loc L T)}
    (hX : (labelGraph ends).IsConnectedFinset X) {i j : Loc L T} (hi : i ∈ X) (hj : j ∈ X) :
    linkLayer i < linkLayer j + X.card := by
  have h := abs_layer_sub_lt_card hX hi hj
  rw [abs_lt] at h
  have h2 := h.2
  simp only [linkLayer] at h2 ⊢
  omega

/-! ### The slab schedule -/

/-- Membership of layer `h` in window `k` of the slab schedule with `n` windows, slabs of `s`
layers and buffer `B` (DKLP §6.2): `k s ≤ h`, and `h < (k + 1) s + B` unless `k` is the last
window. With `B = 0` this is membership in the commit slab of window `k`. -/
def InSlabWindow (n s B k h : ℕ) : Prop := k * s ≤ h ∧ (k + 1 < n → h < k * s + s + B)

/-- Membership of a layer in a window of the slab schedule is decidable (DKLP §6.2). -/
instance (n s B k h : ℕ) : Decidable (InSlabWindow n s B k h) := by
  unfold InSlabWindow
  infer_instance

/-- **The slab schedule** (DKLP §6.2, overlapping recovery with time slabs). Window `k` of `n`
commits the links of layers in `[k s, (k + 1) s)`, may use the links of layers in
`[k s, (k + 1) s + B)`, and has the vertices of the layers in `[k s, (k + 1) s + B)` as interior;
the last window commits and uses every link of layer at least `(n - 1) s`, and its interior
reaches the final time boundary. -/
def slabSchedule (n s B : ℕ) : WindowSchedule (Loc L T) (Fin (T + 3) × Site L) n where
  lab k := univ.filter fun i => InSlabWindow n s B k (linkLayer i)
  com k := univ.filter fun i => InSlabWindow n s 0 k (linkLayer i)
  int k x := InSlabWindow n s B k x.1

/-- The labels of window `k` of the slab schedule (DKLP §6.2). -/
theorem mem_lab_slab {n s B : ℕ} {k : Fin n} {i : Loc L T} :
    i ∈ (slabSchedule n s B).lab k ↔ InSlabWindow n s B k (linkLayer i) := by
  simp [slabSchedule]

/-- The commit slab of window `k` of the slab schedule (DKLP §6.2). -/
theorem mem_com_slab {n s B : ℕ} {k : Fin n} {i : Loc L T} :
    i ∈ (slabSchedule n s B).com k ↔ InSlabWindow n s 0 k (linkLayer i) := by
  simp [slabSchedule]

/-- The labels of window `k` of the slab schedule, indexed by natural numbers (DKLP §6.2). -/
theorem mem_labAt_slab {n s B k : ℕ} {i : Loc L T} :
    i ∈ (slabSchedule n s B).labAt k ↔ k < n ∧ InSlabWindow n s B k (linkLayer i) := by
  unfold WindowSchedule.labAt
  split_ifs with h <;> simp [slabSchedule, h]

/-- The commit slab of window `k`, indexed by natural numbers (DKLP §6.2). -/
theorem mem_comAt_slab {n s B k : ℕ} {i : Loc L T} :
    i ∈ (slabSchedule (L := L) (T := T) n s B).comAt k ↔
      k < n ∧ InSlabWindow n s 0 k (linkLayer i) := by
  unfold WindowSchedule.comAt
  split_ifs with h <;> simp [slabSchedule, h]

/-- The interior vertices of window `k`, indexed by natural numbers (DKLP §6.2). -/
theorem intAt_slab {n s B k : ℕ} {x : Fin (T + 3) × Site L} :
    (slabSchedule (L := L) (T := T) n s B).intAt k x ↔ k < n ∧ InSlabWindow n s B k x.1 := by
  simp [WindowSchedule.intAt, slabSchedule]

/-- **The slab schedule satisfies the cluster hypotheses** (DKLP §6.2;
`docs/paper-gaps/dklp02_window_recovery.tex`, "A cluster route"). With commit slabs of `s ≥ 2 ℓ`
layers, a buffer of `B ≥ ℓ` layers, at least one window and the time boundaries as interior
vertices, the schedule meets `ClusterSchedule`: the time span bound `abs_layer_sub_lt_card`
keeps every connected set of fewer than `ℓ` links within `ℓ` layers. -/
theorem clusterSchedule_slab {ℓ s B n : ℕ} (hℓ : 1 ≤ ℓ) (hs : 2 * ℓ ≤ s) (hB : ℓ ≤ B)
    (hn : 1 ≤ n) :
    ClusterSchedule ends (fun _ => False) (slabSchedule (L := L) (T := T) n s B) ℓ := by
  have succ_mul : ∀ k : ℕ, (k + 1) * s = k * s + s := fun k => by ring
  have two_mul' : ∀ k : ℕ, (k + 2) * s = k * s + s + s := fun k => by ring
  refine ⟨?_, ?_, ?_, fun _ _ _ h => h, ?_, ?_, ?_, ?_, ?_⟩
  · -- com_sub
    intro k i hi
    rw [mem_comAt_slab] at hi
    rw [mem_labAt_slab]
    obtain ⟨hk, h1, h2⟩ := hi
    exact ⟨hk, h1, fun h => by have := h2 h; omega⟩
  · -- early
    intro k j hkj
    refine disjoint_left.mpr fun i hi hj => ?_
    rw [mem_comAt_slab] at hi
    rw [mem_labAt_slab] at hj
    obtain ⟨-, h1, h2⟩ := hi
    obtain ⟨hj, h3, -⟩ := hj
    have hm : (k + 1) * s ≤ j * s := Nat.mul_le_mul_right s hkj
    have := h2 (by omega)
    have := succ_mul k
    omega
  · -- int_labels
    intro k v i hv hi
    rw [intAt_slab] at hv
    obtain ⟨hk, h1, h2⟩ := hv
    rw [mem_union, mem_labAt_slab, mem_comAt_slab]
    have hl := layer_of_incident hi
    by_cases ha : k * s ≤ linkLayer i
    · exact Or.inl ⟨hk, ha, fun h => by have := h2 h; omega⟩
    · right
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by
        rcases Nat.eq_zero_or_pos k with h | h
        · subst h
          simp at ha
        · omega⟩
      have := succ_mul k'
      simp only [Nat.add_sub_cancel]
      refine ⟨by omega, by omega, fun _ => by omega⟩
  · -- reach
    intro k X hX hc hcard ⟨i0, hi0⟩ i hi
    obtain ⟨hi0X, hi0c⟩ := mem_inter.mp hi0
    obtain ⟨hiX, hic⟩ := mem_sdiff.mp hi
    rw [mem_comAt_slab] at hi0c hic ⊢
    have hil := mem_labAt_slab.mp (hX hiX)
    have hlt := linkLayer_lt_add_card hc hiX hi0X
    have := succ_mul k
    obtain ⟨hk, -, h0⟩ := hi0c
    obtain ⟨-, hl1, -⟩ := hil
    have hk1 : k + 1 < n := by
      by_contra hk1
      exact hic ⟨hk, hl1, fun h => absurd h hk1⟩
    have h0' := h0 hk1
    have hge : k * s + s ≤ linkLayer i := by
      by_contra hlt'
      exact hic ⟨hk, hl1, fun _ => by omega⟩
    exact ⟨hk1, by omega, fun _ => by omega⟩
  · -- closed
    intro k X hX hc hcard ⟨i0, hi0⟩ i hiX v hv _
    obtain ⟨hi0X, hi0c⟩ := mem_inter.mp hi0
    rw [mem_comAt_slab] at hi0c
    rw [intAt_slab]
    have hil := mem_labAt_slab.mp (hX hiX)
    have hlt := linkLayer_lt_add_card hc hiX hi0X
    have hl := layer_of_incident hv
    obtain ⟨hk, -, h0⟩ := hi0c
    obtain ⟨-, hl1, -⟩ := hil
    exact ⟨hk, by omega, fun h => by have := h0 h; omega⟩
  · -- far
    intro k X hX hc hcard ⟨i0, hi0⟩ i hi v hv hinc
    obtain ⟨hi0X, hi0c⟩ := mem_inter.mp hi0
    obtain ⟨hiX, hic⟩ := mem_sdiff.mp hi
    rw [mem_comAt_slab] at hi0c hic
    rw [intAt_slab] at hv
    have hil := mem_labAt_slab.mp (hX hiX)
    have hlt := linkLayer_lt_add_card hc hiX hi0X
    have hl := layer_of_incident hinc
    have := two_mul' k
    obtain ⟨hk, -, h0⟩ := hi0c
    obtain ⟨-, hl1, -⟩ := hil
    obtain ⟨-, hv1, -⟩ := hv
    have hk1 : k + 1 < n := by
      by_contra hk1
      exact hic ⟨hk, hl1, fun h => absurd h hk1⟩
    have := h0 hk1
    omega
  · -- sep
    intro k X hc hcard ⟨i0, hi0⟩
    obtain ⟨hi0X, hi0c⟩ := mem_inter.mp hi0
    refine disjoint_left.mpr fun i hiX hi => ?_
    rw [mem_comAt_slab] at hi0c hi
    have hlt := linkLayer_lt_add_card hc hiX hi0X
    have := two_mul' k
    obtain ⟨-, -, h0⟩ := hi0c
    obtain ⟨hk2, hl2, -⟩ := hi
    have := h0 (by omega)
    omega
  · -- cover
    intro i
    have hs0 : 0 < s := by omega
    have hd1 := Nat.div_mul_le_self (linkLayer i) s
    have hd2 := Nat.lt_div_mul_add (a := linkLayer i) hs0
    by_cases hq : linkLayer i / s + 1 < n
    · refine ⟨linkLayer i / s, mem_comAt_slab.mpr ⟨by omega, hd1, fun _ => by omega⟩⟩
    · refine ⟨n - 1, mem_comAt_slab.mpr ⟨by omega, ?_, fun h => absurd h (by omega)⟩⟩
      have : (n - 1) * s ≤ linkLayer i / s * s := Nat.mul_le_mul_right s (by omega)
      omega

/-! ### Every window target is solvable -/

/-- An element of `F2` is its own indicator of being nonzero (used for the
spatial projection of DKLP §6.1). -/
private theorem ite_ne_zero_eq (x : F2) : (if x ≠ 0 then (1 : F2) else 0) = x := by
  rcases F2.eq_zero_or_eq_one x with h | h <;> simp [h]

/-- **Spatial projection of a set closed below a layer** (DKLP §6.1: the syndrome of a chain
closed below a time slice is the boundary of its accumulated spatial part). If the links of `A`
lie below layer `t₀ + 2 ≤ T + 1` and `A` has parity `0` at every vertex below that layer, then the
data links of layer `t₀ + 2` on the accumulated data error of `A` have the parities of `A`. -/
theorem exists_push (t₀ : ℕ) (ht : t₀ + 1 ≤ T) (A : Finset (Loc L T))
    (hA : ∀ i ∈ A, linkLayer i < t₀ + 2)
    (hz : ∀ x : Fin (T + 3) × Site L, (x.1 : ℕ) < t₀ + 2 → marks ends A x = 0) :
    ∃ P : Finset (Loc L T), (∀ i ∈ P, linkLayer i = t₀ + 2) ∧ marks ends P = marks ends A := by
  set f := ofSet A with hf
  have hcb : ∀ t ∈ range (t₀ + 1), chainBoundary f t = 0 := by
    intro t ht'
    have htT : t < T + 1 := by simp at ht'; omega
    funext v
    have h := marks_eq_chainBoundary A ⟨t, htT⟩ v
    simp only at h
    rw [← h]
    exact hz _ (by simp at ht'; simp [lay]; omega)
  have hinit : f.init = 0 := funext fun v => by
    rw [hf, ← marks_initial]
    exact hz _ (by simp)
  have hsum := sum_chainBoundary f t₀
  rw [sum_eq_zero hcb] at hsum
  have hb : boundary (acc f t₀) = f.readout t₀ := by
    simp only [timeEdges, hinit, zero_add, project] at hsum
    rw [eq_comm, add_eq_zero_iff_eq_neg] at hsum
    rw [hsum]
    funext w
    exact F2.neg_eq _
  have hlay : (lay (⟨t₀ + 1, by omega⟩ : Fin (T + 1)) : ℕ) = t₀ + 2 := rfl
  have hdata : f.data (t₀ + 1) = 0 := by
    funext q
    simp only [hf, ofSet, show t₀ + 1 < T + 1 by omega, ↓reduceDIte, Pi.zero_apply]
    split_ifs with hq
    · have := hA _ hq
      simp [linkLayer, ends, lay] at this
    · rfl
  have hread : f.readout (t₀ + 1) = 0 := by
    funext q
    simp only [hf, ofSet, show t₀ + 1 < T + 1 by omega, ↓reduceDIte, Pi.zero_apply]
    split_ifs with hq
    · have := hA _ hq
      simp [linkLayer, ends, lay] at this
    · rfl
  have hAc : ∀ w, marks ends A (lay ⟨t₀ + 1, by omega⟩, w) = boundary (acc f t₀) w := by
    intro w
    rw [marks_eq_chainBoundary, hb]
    simp only [chainBoundary, below, ← hf, hdata, hread, map_zero, Pi.add_apply, Pi.zero_apply,
      zero_add]
  classical
  refine ⟨(univ.filter fun q : Edge L => acc f t₀ q ≠ 0).image
    fun q => (Sum.inl (⟨t₀ + 1, by omega⟩, q) : Loc L T), ?_, ?_⟩
  · intro i hi
    obtain ⟨q, -, rfl⟩ := mem_image.mp hi
    rfl
  set P := (univ.filter fun q : Edge L => acc f t₀ q ≠ 0).image
    fun q => (Sum.inl (⟨t₀ + 1, by omega⟩, q) : Loc L T) with hP
  have hPdata : (ofSet P).data (t₀ + 1) = acc f t₀ := by
    funext q
    simp only [ofSet, show t₀ + 1 < T + 1 by omega, ↓reduceDIte, hP, mem_image, mem_filter,
      mem_univ, true_and]
    rw [← ite_ne_zero_eq (acc f t₀ q)]
    congr 1
    apply propext
    constructor
    · rintro ⟨q', hq', he⟩
      simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at he
      rwa [← he]
    · intro h
      exact ⟨q, h, rfl⟩
  have hPread : ∀ t, (ofSet P).readout t = 0 := by
    intro t
    funext w
    simp only [ofSet, hP, mem_image, Pi.zero_apply]
    split_ifs with h1 h2 <;> simp_all
  have hPc : ∀ w, marks ends P (lay ⟨t₀ + 1, by omega⟩, w) = boundary (acc f t₀) w := by
    intro w
    rw [marks_eq_chainBoundary]
    simp only [chainBoundary, below, hPdata, hPread, Pi.add_apply, Pi.zero_apply, add_zero]
  funext x
  obtain ⟨⟨h, hh⟩, w⟩ := x
  by_cases hx : h = t₀ + 2
  · subst hx
    exact (hPc w).trans (hAc w).symm
  · have hPz : marks ends P (⟨h, hh⟩, w) = 0 := by
      refine marks_apply_eq_zero ends fun i hi hinc => hx ?_
      obtain ⟨q, -, rfl⟩ := mem_image.mp hi
      rcases hinc with e | e <;> simp [ends, lay, Prod.ext_iff, Fin.ext_iff] at e <;> omega
    rw [hPz]
    by_cases hlt : h < t₀ + 2
    · exact (hz _ hlt).symm
    · exact (marks_apply_eq_zero ends fun i hi hinc => by
        have := hA i hi
        have := layer_of_incident hinc
        simp only at this
        omega).symm

variable {n s B : ℕ}

/-- **Every window target of the slab schedule is solvable** (DKLP §6.2). Let the window
decoders use only their own labels, slabs have `s ≥ 2` layers and `(n - 1) s ≤ T + 1`. If the
windows before `j` met their targets, the residual `F ∆ K_j` is closed below layer `j s`; its
links of window `j` together with the spatial projection (`exists_push`) of its links below
layer `j s` meet the target of window `j`. -/
theorem exists_window_solution (hs : 2 ≤ s) (hnT : (n - 1) * s ≤ T + 1)
    (dec : Fin n → (Fin (T + 3) × Site L → F2) → Finset (Loc L T))
    (hlab : ∀ j τ, dec j τ ⊆ (slabSchedule n s B).lab j) (F : Finset (Loc L T)) (j : Fin n)
    (hprev : ∀ m : Fin n, m < j → ∀ v, (slabSchedule n s B).int m v →
      marks ends (windowOutput ends (slabSchedule n s B) dec F m) v =
        windowTarget ends (slabSchedule n s B) dec F m v) :
    ∃ G ⊆ (slabSchedule n s B).lab j, ∀ v, (slabSchedule n s B).int j v →
      marks ends G v = windowTarget ends (slabSchedule n s B) dec F j v := by
  classical
  set W := slabSchedule (L := L) (T := T) n s B with hW
  set S := symmDiff F (committed ends W dec F j) with hS
  have hs0 : 0 < s := by omega
  have succ_mul : ∀ k : ℕ, (k + 1) * s = k * s + s := fun k => by ring
  -- the residual is closed below layer `j s`
  have hz : ∀ x : Fin (T + 3) × Site L, (x.1 : ℕ) < j * s → marks ends S x = 0 := by
    intro x hx
    set m := (x.1 : ℕ) / s with hm
    have hmj : m < j := (Nat.div_lt_iff_lt_mul hs0).mpr hx
    set mF : Fin n := ⟨m, lt_trans hmj j.isLt⟩
    have hmF : (mF : ℕ) = m := rfl
    have hd1 : m * s ≤ x.1 := Nat.div_mul_le_self _ _
    have hd2 : (x.1 : ℕ) < m * s + s := Nat.lt_div_mul_add hs0
    have later : ∀ k : Fin n, mF < k → ∀ i ∈ W.com k, ¬Incident ends i x := by
      intro k hk i hi hinc
      have hk' : m + 1 ≤ k := Fin.lt_def.mp hk
      have hmul : (m + 1) * s ≤ k * s := Nat.mul_le_mul_right s hk'
      have := succ_mul m
      rw [hW, mem_com_slab] at hi
      have := hi.1
      have := layer_of_incident hinc
      omega
    have key := marks_committed_add_eq ends W dec F mF later (j - (m + 1))
    rw [show (mF : ℕ) + 1 + (j - (m + 1)) = j by simp [mF]; omega] at key
    rw [hS, key, committed_succ ends W dec F mF, ← symmDiff_assoc, marks_symmDiff,
      Pi.add_apply]
    have hout : marks ends (windowOutput ends W dec F mF ∩ W.com mF) x =
        marks ends (windowOutput ends W dec F mF) x := by
      rw [← marks_filter_add ends (windowOutput ends W dec F mF) (· ∈ W.com mF) x,
        marks_apply_eq_zero ends (S := (windowOutput ends W dec F mF).filter (· ∉ W.com mF))
          (fun i hi hinc => ?_), add_zero, filter_mem_eq_inter]
      obtain ⟨hio, hic⟩ := mem_filter.mp hi
      have hil := hlab mF _ hio
      rw [hW, mem_lab_slab, hmF] at hil
      rw [hW, mem_com_slab, hmF] at hic
      have := layer_of_incident hinc
      exact hic ⟨hil.1, fun _ => by omega⟩
    have hint : W.int mF x := by
      simp only [hW, slabSchedule, InSlabWindow, mF]
      exact ⟨hd1, fun _ => by omega⟩
    rw [hout, hprev mF (Fin.lt_def.mpr hmj) x hint]
    exact F2.add_self _
  -- the part of the residual below layer `j s`
  set A := S.filter fun i => linkLayer i < j * s with hA
  have hAz : ∀ x : Fin (T + 3) × Site L, (x.1 : ℕ) < j * s → marks ends A x = 0 := by
    intro x hx
    have := marks_filter_add ends S (fun i => linkLayer i < j * s) x
    rw [marks_apply_eq_zero ends (S := S.filter fun i => ¬linkLayer i < j * s) (fun i hi hinc => by
      have h1 := (mem_filter.mp hi).2
      have := layer_of_incident hinc
      omega), add_zero, hz x hx] at this
    exact this
  obtain ⟨P, hPl, hPm⟩ : ∃ P : Finset (Loc L T), (∀ i ∈ P, linkLayer i = j * s) ∧
      marks ends P = marks ends A := by
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
    · refine ⟨∅, by simp, ?_⟩
      have : A = ∅ := by
        rw [hA, filter_eq_empty_iff]
        intro i _
        simp [hj]
      rw [this]
    · have hjn : (j : ℕ) ≤ n - 1 := by have := j.isLt; omega
      have hjs : (j : ℕ) * s ≤ T + 1 := le_trans (Nat.mul_le_mul_right s hjn) hnT
      have hjs2 : 2 ≤ (j : ℕ) * s := le_trans hs (Nat.le_mul_of_pos_left s hj)
      obtain ⟨P, h1, h2⟩ := exists_push (j * s - 2) (by omega) A
        (fun i hi => by have := (mem_filter.mp hi).2; omega)
        (fun x hx => hAz x (by omega))
      exact ⟨P, fun i hi => by rw [h1 i hi]; omega, h2⟩
  refine ⟨(S.filter fun i => InSlabWindow n s B j (linkLayer i)) ∆ P, ?_, ?_⟩
  · intro i hi
    rw [hW, mem_lab_slab]
    rcases mem_symmDiff.mp hi with ⟨h, -⟩ | ⟨h, -⟩
    · exact (mem_filter.mp h).2
    · rw [hPl i h]
      exact ⟨le_rfl, fun _ => by omega⟩
  · intro v hv
    simp only [hW, slabSchedule, InSlabWindow] at hv
    rw [marks_symmDiff, Pi.add_apply, hPm, windowTarget, ← hS,
      ← marks_filter_add ends S (fun i => linkLayer i < j * s) v, ← hA, add_comm]
    congr 1
    rw [← marks_filter_add ends (S.filter fun i => ¬linkLayer i < j * s)
      (fun i => InSlabWindow n s B j (linkLayer i)) v, filter_filter,
      marks_apply_eq_zero ends (S := (S.filter fun i => ¬linkLayer i < j * s).filter
        fun i => ¬InSlabWindow n s B j (linkLayer i)) (fun i hi hinc => ?_), add_zero]
    · congr 1
      refine filter_congr fun i _ => ?_
      simp only [InSlabWindow]
      omega
    · obtain ⟨hi1, hi2⟩ := mem_filter.mp hi
      have hi3 := (mem_filter.mp hi1).2
      simp only [InSlabWindow] at hi2 hi3
      have := layer_of_incident hinc
      omega

/-- **Minimum-cardinality window decoders for the slab schedule** (DKLP §6.2): when slabs have
at least two layers and `(n - 1) s ≤ T + 1`, the finite minimisation `minDec` is a
minimum-cardinality window decoder of the slab schedule. -/
theorem isMinWindowDecoder_slab (hs : 2 ≤ s) (hnT : (n - 1) * s ≤ T + 1) :
    IsMinWindowDecoder ends (slabSchedule (L := L) (T := T) n s B)
      (minDec ends (slabSchedule n s B)) :=
  isMinWindowDecoder_minDec ends _ fun F j hprev =>
    exists_window_solution hs hnT _ (minDec_subset ends _) F j hprev

/-! ### The windowed toric memory -/

open scoped Classical in
/-- **The windowed toric memory with the slab schedule** (DKLP §6.2 with the winding observable
of §5.2; cluster route of `docs/paper-gaps/dklp02_window_recovery.tex`). Decode the links of rounds
`0, …, T` with `n ≥ 1` windows of the slab schedule (slabs of `s ≥ 2 ℓ` layers, buffer `B ≥ ℓ`,
`(n - 1) s ≤ T + 1`) and the minimum-cardinality window decoders `minDec`, with both time
boundaries as interior vertices. For `1 ≤ ℓ ≤ L`, local stochastic noise of rate `p ≤ q ^ 6` and
`20 e q < 1`, the projected residual of the committed corrections winds around the torus with
probability at most `(3T + 4) L² / (10 e) · (20 e q) ^ ℓ / (1 - 20 e q)`. -/
theorem prob_winding_slab_le (hL : 2 ≤ L) (cut : Site L) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓL : ℓ ≤ L)
    (hs : 2 * ℓ ≤ s) (hB : ℓ ≤ B) (hn : 1 ≤ n) (hnT : (n - 1) * s ≤ T + 1)
    {w : Finset (Loc L T) → ℝ} {p q : ℝ} (noise : IsLocalStochastic w (fun _ => p))
    (hq0 : 0 ≤ q) (hpq : p ≤ q ^ 6) (hr : 20 * Real.exp 1 * q < 1) :
    ∑ F with winding cut (project (ofSet (symmDiff F (committed ends (slabSchedule n s B)
        (minDec ends (slabSchedule n s B)) F n))) T) ≠ 0, w F ≤
      ((3 * T + 4) * L ^ 2 : ℝ) / (10 * Real.exp 1) * (20 * Real.exp 1 * q) ^ ℓ /
        (1 - 20 * Real.exp 1 * q) :=
  prob_winding_windowed_le hL cut (clusterSchedule_slab hℓ hs hB hn)
    (isMinWindowDecoder_slab (by omega) hnT) hℓ hℓL noise hq0 hpq hr

open scoped Classical in
/-- **Linear in the number of windows** (DKLP §6.2: the failure probability of overlapping
recovery grows linearly with the duration of the memory). Under the hypotheses of
`prob_winding_slab_le` and `T + 2 ≤ n s` (the `n` windows cover the memory with slabs of `s`
layers), the winding probability of the windowed decoder is at most
`n · 3 s L² / (10 e) · (20 e q) ^ ℓ / (1 - 20 e q)`. -/
theorem prob_winding_slab_le_windows (hL : 2 ≤ L) (cut : Site L) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hℓL : ℓ ≤ L) (hs : 2 * ℓ ≤ s) (hB : ℓ ≤ B) (hn : 1 ≤ n) (hnT : (n - 1) * s ≤ T + 1)
    (hTn : T + 2 ≤ n * s) {w : Finset (Loc L T) → ℝ} {p q : ℝ}
    (noise : IsLocalStochastic w (fun _ => p)) (hq0 : 0 ≤ q) (hpq : p ≤ q ^ 6)
    (hr : 20 * Real.exp 1 * q < 1) :
    ∑ F with winding cut (project (ofSet (symmDiff F (committed ends (slabSchedule n s B)
        (minDec ends (slabSchedule n s B)) F n))) T) ≠ 0, w F ≤
      n * ((3 * s * L ^ 2 : ℝ) / (10 * Real.exp 1) * (20 * Real.exp 1 * q) ^ ℓ /
        (1 - 20 * Real.exp 1 * q)) := by
  have hden : 0 < 1 - 20 * Real.exp 1 * q := by linarith
  have hc : ((3 * T + 4) * L ^ 2 : ℝ) ≤ n * (3 * s * L ^ 2) := by
    have h1 : (3 * T + 4 : ℝ) ≤ 3 * (n * s) := by
      exact_mod_cast (show 3 * T + 4 ≤ 3 * (n * s) by omega)
    nlinarith [sq_nonneg (L : ℝ)]
  calc _ ≤ ((3 * T + 4) * L ^ 2 : ℝ) / (10 * Real.exp 1) * (20 * Real.exp 1 * q) ^ ℓ /
        (1 - 20 * Real.exp 1 * q) :=
        prob_winding_slab_le hL cut hℓ hℓL hs hB hn hnT noise hq0 hpq hr
    _ ≤ (n * (3 * s * L ^ 2) : ℝ) / (10 * Real.exp 1) * (20 * Real.exp 1 * q) ^ ℓ /
        (1 - 20 * Real.exp 1 * q) := by gcongr
    _ = _ := by ring

/-- The number of windows `n = ⌊(T + 1) / s⌋ + 1` meets both conditions of
`prob_winding_slab_le_windows` (DKLP §6.2: the memory is cut into slabs of `s` layers). -/
theorem slabCount_spec (hs : 0 < s) :
    ((T + 1) / s + 1 - 1) * s ≤ T + 1 ∧ T + 2 ≤ ((T + 1) / s + 1) * s := by
  refine ⟨by simpa using Nat.div_mul_le_self (T + 1) s, ?_⟩
  have := Nat.lt_div_mul_add (a := T + 1) hs
  rw [add_mul, one_mul]
  omega

open scoped Classical in
/-- **The windowed toric memory, all hypotheses explicit** (DKLP §6.2). With slabs of
`s ≥ 2 ℓ` layers, a buffer of `B ≥ ℓ` layers and `n = ⌊(T + 1) / s⌋ + 1` windows,
minimum-cardinality window decoders, `1 ≤ ℓ ≤ L`, local stochastic noise of rate `p ≤ q ^ 6`
and `20 e q < 1`, the windowed toric memory fails (its projected residual winds) with
probability at most `n · 3 s L² / (10 e) · (20 e q) ^ ℓ / (1 - 20 e q)`. -/
theorem prob_winding_slab_le_canonical (hL : 2 ≤ L) (cut : Site L) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hℓL : ℓ ≤ L) (hs : 2 * ℓ ≤ s) (hB : ℓ ≤ B) {w : Finset (Loc L T) → ℝ} {p q : ℝ}
    (noise : IsLocalStochastic w (fun _ => p)) (hq0 : 0 ≤ q) (hpq : p ≤ q ^ 6)
    (hr : 20 * Real.exp 1 * q < 1) :
    ∑ F with winding cut (project (ofSet (symmDiff F
        (committed ends (slabSchedule ((T + 1) / s + 1) s B)
          (minDec ends (slabSchedule ((T + 1) / s + 1) s B)) F ((T + 1) / s + 1)))) T) ≠ 0,
        w F ≤
      ((T + 1) / s + 1 : ℕ) * ((3 * s * L ^ 2 : ℝ) / (10 * Real.exp 1) *
        (20 * Real.exp 1 * q) ^ ℓ / (1 - 20 * Real.exp 1 * q)) := by
  obtain ⟨h1, h2⟩ := slabCount_spec (T := T) (s := s) (by omega)
  exact prob_winding_slab_le_windows hL cut hℓ hℓL hs hB (Nat.le_add_left 1 _) h1 h2 noise hq0 hpq
    hr

end Toric.TimeBoundary
