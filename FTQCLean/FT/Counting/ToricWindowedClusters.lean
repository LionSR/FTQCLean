/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.WindowedClusters
import FTQCLean.FT.Counting.ToricTimeBoundaryThreshold

/-!
# The windowed decoder on the toric spacetime lattice

Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §6.2, on the spacetime lattice of the
toric code (`Toric.TimeBoundary`: data errors and readout flips in rounds `0, …, T`, with the
initial and final time boundaries). A long memory of `T + 1` rounds is decoded in overlapping
windows; the windows are any schedule on this lattice meeting the hypotheses of
`LabelledCycles.ClusterSchedule`.

* `labelGraph_degree_le_ten`: two links sharing an end form the label graph; it has degree at
  most `10` (each vertex meets at most `6` links).
* `abs_layer_sub_lt_card`: **time span.** The layers of the links of a connected set of `k`
  links differ by less than `k`, so a connected set of fewer than `ℓ` links spans fewer than
  `ℓ` rounds (the temporal-extent count behind the slab hypotheses of DKLP §6.2).
* `prob_clusterBad_le`: the bad event of the cluster route (a connected set `X` of at least `ℓ`
  links with `|X| ≤ 6 |X ∩ F|`) has probability at most
  `(3T + 4) L² / (10 e) · (20 e q) ^ ℓ / (1 - 20 e q)` when `p ≤ q ^ 6`: the threshold is
  `p < (20 e) ^ (-6)`.
* `prob_logical_windowed_le`: the logical failure bound of the windowed decoder on this lattice.

**Scope restriction (schedule not constructed, uniform rate):** no concrete slab schedule is
built here; the windows enter through `ClusterSchedule`, whose slab conditions follow from the
time span bound when the commit slabs have at least `2ℓ` rounds and lie at least `ℓ` rounds from
the open future face of their window. The noise has one rate `p` for all links (DKLP use `p` for
data errors and `q` for readout flips), and the window decoders count links without weights.
Documented in `docs/paper-gaps/dklp02_window_recovery.tex`.
-/

open Finset LabelledCycles SimpleGraph

namespace Toric.TimeBoundary

variable {L T : ℕ}

/-- Adjacency in the label graph of the spacetime lattice is decidable. -/
instance : DecidableRel (labelGraph (ends (L := L) (T := T))).Adj :=
  LabelledCycles.instDecidableRelAdjLabelGraph _

/-- The second end of a link lies on the layer of its first end or on the next one. -/
theorem layer_snd (i : Loc L T) :
    ((ends i).2.1 : ℕ) = (ends i).1.1 ∨ ((ends i).2.1 : ℕ) = (ends i).1.1 + 1 := by
  rcases i with ⟨t, q⟩ | ⟨t, w⟩ | w
  · left
    rfl
  · right
    simp [ends, lay]
  · right
    simp [ends]

/-- **The label graph of the spacetime lattice has degree at most `10`** (DKLP §5.3, §6.2: each
vertex of the spacetime lattice meets at most six links). -/
theorem labelGraph_degree_le_ten (i : Loc L T) :
    ((labelGraph (ends (L := L) (T := T))).neighborFinset i).card ≤ 10 :=
  labelGraph_degree_le ends (D := 5) (fun x => degreeIn_le_six x) i

/-- Adjacent links have first-end layers that differ by at most one. -/
theorem abs_layer_sub_le_one {i j : Loc L T} (h : (labelGraph ends).Adj i j) :
    |(((ends i).1.1 : ℕ) : ℤ) - (((ends j).1.1 : ℕ) : ℤ)| ≤ 1 := by
  obtain ⟨-, v, hi, hj⟩ := labelGraph_adj_iff.mp h
  have hi' : ((ends i).1.1 : ℕ) = v.1 ∨ ((ends i).1.1 : ℕ) + 1 = v.1 := by
    rcases hi with hi | hi
    · exact Or.inl (by rw [hi])
    · rcases layer_snd i with h | h <;> rw [hi] at h <;> omega
  have hj' : ((ends j).1.1 : ℕ) = v.1 ∨ ((ends j).1.1 : ℕ) + 1 = v.1 := by
    rcases hj with hj | hj
    · exact Or.inl (by rw [hj])
    · rcases layer_snd j with h | h <;> rw [hj] at h <;> omega
  rw [abs_le]
  constructor <;> omega

/-- **Time span of connected sets of links** (DKLP §6.1–6.2: a connected chain of temporal extent
`T` has at least `T` links). The first-end layers of two links of a connected set `X` of links
differ by less than `|X|`. -/
theorem abs_layer_sub_lt_card {X : Finset (Loc L T)}
    (hX : (labelGraph ends).IsConnectedFinset X) {i j : Loc L T} (hi : i ∈ X) (hj : j ∈ X) :
    |(((ends i).1.1 : ℕ) : ℤ) - (((ends j).1.1 : ℕ) : ℤ)| < X.card :=
  abs_sub_lt_card_of_isConnectedFinset (fun k => (((ends k).1.1 : ℕ) : ℤ))
    (fun _ _ h => abs_layer_sub_le_one h) hX hi hj

open scoped Classical in
/-- **The bad event of the cluster route on the spacetime lattice** (DKLP §6.2;
`docs/paper-gaps/dklp02_window_recovery.tex`). For local stochastic noise of rate `p ≤ q ^ 6` on
the links of rounds `0, …, T` with `20 e q < 1`, some connected set `X` of at least `ℓ ≥ 1`
links has `|X| ≤ 6 |X ∩ F|` with probability at most
`(3T + 4) L² / (10 e) · (20 e q) ^ ℓ / (1 - 20 e q)`. -/
theorem prob_clusterBad_le {w : Finset (Loc L T) → ℝ} {p q : ℝ}
    (noise : IsLocalStochastic w (fun _ => p)) (hq0 : 0 ≤ q) (hpq : p ≤ q ^ 6)
    (hr : 20 * Real.exp 1 * q < 1) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∑ F with ClusterBad ends ℓ F, w F ≤
      ((3 * T + 4) * L ^ 2 : ℝ) / (10 * Real.exp 1) * (20 * Real.exp 1 * q) ^ ℓ /
        (1 - 20 * Real.exp 1 * q) := by
  have h10 : (2 * Real.exp 1 * ((10 : ℕ) : ℝ) * q) = 20 * Real.exp 1 * q := by push_cast; ring
  have bound := (labelGraph (ends (L := L) (T := T))).prob_exists_kFracFaulty_connected_le
    (k := 6) (Δ := 10) (by norm_num) labelGraph_degree_le_ten (by norm_num) hℓ noise hq0 hpq
    (by rw [h10]; exact hr)
  rw [h10, card_loc] at bound
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun F hF => ?_) fun F _ _ => noise.nonneg F)
    (bound.trans (le_of_eq ?_))
  · obtain ⟨X, h1, h2, h3⟩ := (mem_filter.mp hF).2
    exact mem_filter.mpr ⟨mem_univ _, X, h1, h2, h3⟩
  · push_cast
    ring

open scoped Classical in
/-- **The windowed decoder on the toric spacetime lattice** (DKLP §6.2, cluster route of
`docs/paper-gaps/dklp02_window_recovery.tex`). For any window schedule on the links of rounds
`0, …, T` meeting `ClusterSchedule` with a boundary predicate `bd'` (for instance the time
boundaries `bd`), minimum-cardinality window decoders, and an observable `φ` additive over
symmetric differences that vanishes on connected sets of fewer than `ℓ ≥ 1` links closed
relative to `bd'`, the residual of the
committed corrections has `φ ≠ 0` with probability at most
`(3T + 4) L² / (10 e) · (20 e q) ^ ℓ / (1 - 20 e q)` for noise of rate `p ≤ q ^ 6`,
`20 e q < 1`. -/
theorem prob_logical_windowed_le {n : ℕ} {W : WindowSchedule (Loc L T) _ n}
    {dec : Fin n → (Fin (T + 3) × Site L → F2) → Finset (Loc L T)} {ℓ : ℕ}
    {bd' : Fin (T + 3) × Site L → Prop}
    (hS : ClusterSchedule ends bd' W ℓ) (hD : IsMinWindowDecoder ends W dec)
    {M : Type*} [AddCommGroup M] (φ : Finset (Loc L T) → M)
    (hφ : ∀ A B, φ (symmDiff A B) = φ A + φ B)
    (dist : ∀ S, IsRelClosed ends bd' S → (labelGraph ends).IsConnectedFinset S → S.card < ℓ →
      φ S = 0)
    (hℓ : 1 ≤ ℓ) {w : Finset (Loc L T) → ℝ} {p q : ℝ}
    (noise : IsLocalStochastic w (fun _ => p)) (hq0 : 0 ≤ q) (hpq : p ≤ q ^ 6)
    (hr : 20 * Real.exp 1 * q < 1) :
    ∑ F with φ (symmDiff F (committed ends W dec F n)) ≠ 0, w F ≤
      ((3 * T + 4) * L ^ 2 : ℝ) / (10 * Real.exp 1) * (20 * Real.exp 1 * q) ^ ℓ /
        (1 - 20 * Real.exp 1 * q) := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun F hF => ?_) fun F _ _ => noise.nonneg F)
    (prob_clusterBad_le noise hq0 hpq hr hℓ)
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  by_contra hnot
  exact (mem_filter.mp hF).2 (logical_eq_zero_of_not_bad hS hD φ hφ dist hnot)

private theorem ind_symmDiff {α : Type*} [DecidableEq α] (A B : Finset α) (j : α) :
    (if j ∈ symmDiff A B then 1 else 0 : F2) =
      (if j ∈ A then 1 else 0) + (if j ∈ B then 1 else 0) := by
  have h11 : (1 : F2) + 1 = 0 := F2.add_self 1
  by_cases ha : j ∈ A <;> by_cases hb : j ∈ B <;> simp [mem_symmDiff, ha, hb, h11]

/-- The history of a symmetric difference of fault sets is the sum of the histories. -/
theorem ofSet_symmDiff (A B : Finset (Loc L T)) :
    ofSet (symmDiff A B) = ofSet A + ofSet B := by
  ext t q
  · simp only [ofSet, add_data, Pi.add_apply]
    by_cases ht : t < T + 1
    · simp only [ht, ↓reduceDIte]
      exact ind_symmDiff A B _
    · simp [ht]
  · simp only [ofSet, add_readout, Pi.add_apply]
    by_cases ht : t < T + 1
    · simp only [ht, ↓reduceDIte]
      exact ind_symmDiff A B _
    · simp [ht]
  · exact ind_symmDiff A B _

/-- The projected winding is additive over symmetric differences of fault sets. -/
theorem winding_project_symmDiff (cut : Site L) (A B : Finset (Loc L T)) :
    winding cut (project (ofSet (symmDiff A B)) T) =
      winding cut (project (ofSet A) T) + winding cut (project (ofSet B) T) := by
  rw [← map_add, ofSet_symmDiff]
  congr 1
  simp only [project, acc, add_data, Pi.add_apply, sum_add_distrib]

open scoped Classical in
/-- **Logical failure of the windowed memory on the toric spacetime lattice** (DKLP §6.2 with
the winding observable of §5.2). Take the time boundaries as interior vertices (a perfect
reference record before round `0` and a perfect readout after round `T`, so that a set of links
is closed when it is closed at every vertex), any window schedule meeting `ClusterSchedule`, and
minimum-cardinality window decoders. For `1 ≤ ℓ ≤ L`, noise of rate `p ≤ q ^ 6` and
`20 e q < 1`, the projected residual of the committed corrections winds around the torus with
probability at most `(3T + 4) L² / (10 e) · (20 e q) ^ ℓ / (1 - 20 e q)`. -/
theorem prob_winding_windowed_le (hL : 2 ≤ L) (cut : Site L) {n : ℕ}
    {W : WindowSchedule (Loc L T) _ n}
    {dec : Fin n → (Fin (T + 3) × Site L → F2) → Finset (Loc L T)} {ℓ : ℕ}
    (hS : ClusterSchedule ends (fun _ => False) W ℓ) (hD : IsMinWindowDecoder ends W dec)
    (hℓ : 1 ≤ ℓ) (hℓL : ℓ ≤ L) {w : Finset (Loc L T) → ℝ} {p q : ℝ}
    (noise : IsLocalStochastic w (fun _ => p)) (hq0 : 0 ≤ q) (hpq : p ≤ q ^ 6)
    (hr : 20 * Real.exp 1 * q < 1) :
    ∑ F with winding cut (project (ofSet (symmDiff F (committed ends W dec F n))) T) ≠ 0, w F ≤
      ((3 * T + 4) * L ^ 2 : ℝ) / (10 * Real.exp 1) * (20 * Real.exp 1 * q) ^ ℓ /
        (1 - 20 * Real.exp 1 * q) := by
  refine le_trans (le_of_eq (sum_congr (by ext F; simp) fun _ _ => rfl))
    (prob_logical_windowed_le hS hD (fun S => winding cut (project (ofSet S) T))
      (winding_project_symmDiff cut) (fun S hS' _ hcard => ?_) hℓ noise hq0 hpq hr)
  by_contra hw
  have closed : marks ends S = 0 := funext fun v => hS' v not_false
  have := card_le_of_closed_winding hL cut closed hw
  omega

end Toric.TimeBoundary
