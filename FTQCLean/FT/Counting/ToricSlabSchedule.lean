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
Documented in `docs/paper-gaps/dklp_window_recovery.tex`.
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
theorem minDec_spec {ends : ι → V × V} {W : WindowSchedule ι V n} {j : Fin n} {τ : V → F2}
    (h : (windowCandidates ends W j τ).Nonempty) :
    minDec ends W j τ ∈ windowCandidates ends W j τ ∧
      ∀ G ∈ windowCandidates ends W j τ, (minDec ends W j τ).card ≤ G.card := by
  simp only [minDec, h, ↓reduceDIte]
  exact Classical.choose_spec (exists_min_image _ card h)

omit [DecidableEq ι] in
/-- The minimum-cardinality window decoder uses only the labels of its window. -/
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
/-- The parity of a set of labels at one vertex is the sum of the endpoint marks. -/
theorem marks_apply (ends : ι → V × V) (S : Finset ι) (v : V) :
    marks ends S v = ∑ i ∈ S, edgeMark ends i v := by
  simp only [marks, Finset.sum_apply]

omit [DecidableEq ι] in
/-- A set of labels none of which meets `v` has parity `0` at `v`. -/
theorem marks_apply_eq_zero (ends : ι → V × V) {S : Finset ι} {v : V}
    (h : ∀ i ∈ S, ¬Incident ends i v) : marks ends S v = 0 := by
  rw [marks_apply]
  exact sum_eq_zero fun i hi => edgeMark_eq_zero_of_not_incident ends (h i hi)

omit [DecidableEq ι] in
/-- Splitting a set of labels by a predicate splits its parities. -/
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

/-- A vertex of a link lies in the layer of the link or in the next one. -/
theorem layer_of_incident {i : Loc L T} {x : Fin (T + 3) × Site L} (h : Incident ends i x) :
    (x.1 : ℕ) = linkLayer i ∨ (x.1 : ℕ) = linkLayer i + 1 := by
  rcases h with h | h
  · left
    rw [← h]
    rfl
  · have := layer_snd i
    rw [h] at this
    exact this

/-- Links whose layers differ by at least two do not share a vertex... and a connected set of
fewer than `m` links spans fewer than `m` layers (DKLP §6.1–6.2, from `abs_layer_sub_lt_card`). -/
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

theorem mem_lab_slab {n s B : ℕ} {k : Fin n} {i : Loc L T} :
    i ∈ (slabSchedule n s B).lab k ↔ InSlabWindow n s B k (linkLayer i) := by
  simp [slabSchedule]

theorem mem_labAt_slab {n s B k : ℕ} {i : Loc L T} :
    i ∈ (slabSchedule n s B).labAt k ↔ k < n ∧ InSlabWindow n s B k (linkLayer i) := by
  unfold WindowSchedule.labAt
  split_ifs with h <;> simp [slabSchedule, h]

theorem mem_comAt_slab {n s B k : ℕ} {i : Loc L T} :
    i ∈ (slabSchedule (L := L) (T := T) n s B).comAt k ↔
      k < n ∧ InSlabWindow n s 0 k (linkLayer i) := by
  unfold WindowSchedule.comAt
  split_ifs with h <;> simp [slabSchedule, h]

theorem intAt_slab {n s B k : ℕ} {x : Fin (T + 3) × Site L} :
    (slabSchedule (L := L) (T := T) n s B).intAt k x ↔ k < n ∧ InSlabWindow n s B k x.1 := by
  simp [WindowSchedule.intAt, slabSchedule]

/-- **The slab schedule satisfies the cluster hypotheses** (DKLP §6.2;
`docs/paper-gaps/dklp_window_recovery.tex`, "A cluster route"). With commit slabs of `s ≥ 2 ℓ`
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

end Toric.TimeBoundary
