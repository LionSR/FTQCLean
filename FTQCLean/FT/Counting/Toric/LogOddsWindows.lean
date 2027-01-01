/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Toric.SlabSchedule

/-!
# The windowed toric memory with log-odds weights and two error rates

Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143. In §5.1 (toric.tex lines 751–772) the
decoder chooses, among the chains with the observed boundary, one of least weight
`H log((1-p)/p) + V log((1-q)/q)`, where `p` is the qubit error rate (horizontal links), `q` the
measurement error rate (vertical links), and `H`, `V` count the horizontal and vertical links. In
§6.2 ("Overlapping recovery method", lines 1043–1061) this minimal-weight chain is built in
overlapping windows of the syndrome history. This file states and proves the failure bound of
that windowed decoder with these weights and these two rates, on the toric spacetime lattice
`Toric.TimeBoundary` with the slab schedule of `FTQCLean.FT.Counting.Toric.SlabSchedule`.

* `LabelledCycles.minCostDec`, `LabelledCycles.isMinCostWindowDecoder_minCostDec`: **existence of
  minimum-cost window decoders** on any decoding graph, for any costs, under the solvability of
  the window targets.
* `Toric.TimeBoundary.prob_winding_windowed_le_cost`: the windowed toric memory for any window
  schedule meeting `ClusterSchedule`, minimum-cost window decoders with nonnegative costs `c`, and
  local stochastic noise with rates `r ≤ e ^ (-c)`, `e ^ (-c) ≤ ρ ^ 6`, `20 e ρ < 1`.
* `Toric.TimeBoundary.isMinCostWindowDecoder_slab`: the minimisers `minCostDec` are minimum-cost
  window decoders of the slab schedule, for any costs.
* `Toric.TimeBoundary.twoRate`, `Toric.TimeBoundary.logOddsCost`: the rate `p` of data links and
  `q` of readout links (and of the reference record), and their log-odds costs.
* `Toric.TimeBoundary.prob_winding_slab_le_logOdds`: **the windowed toric memory of DKLP §6.2
  with the weights of eq. (weight).** For local stochastic noise with rate `p` on data links and
  `q` on readout links, `0 < p, q < 1`, and any `ρ ≥ 0` with `p / (1 - p) ≤ ρ ^ 6`,
  `q / (1 - q) ≤ ρ ^ 6` and `20 e ρ < 1`, the windowed minimal-weight decoder with slabs of
  `s ≥ 2 ℓ` layers and a buffer of `B ≥ ℓ` layers fails with probability at most
  `n · 3 s L² / (10 e) · (20 e ρ) ^ ℓ / (1 - 20 e ρ)`, `n = ⌊(T + 1) / s⌋ + 1`, for
  `1 ≤ ℓ ≤ L`.

**Scope restriction (perfect final readout, one threshold for both rates):** as in
`FTQCLean.FT.Counting.Toric.SlabSchedule`, the two time boundaries are interior vertices (the
reference record errors are fault locations at rate `q`, and the memory ends in a perfect readout
of the checks); the threshold condition bounds both odds `p / (1 - p)` and `q / (1 - q)` by the
same `ρ ^ 6`, at the cluster-route fraction `1/6`. Documented in
`docs/paper-gaps/dklp02_window_recovery.tex`.
-/

namespace LabelledCycles

open Finset
open scoped symmDiff

variable {ι V : Type*} [DecidableEq ι] [DecidableEq V] {n : ℕ}

open scoped Classical in
/-- **The minimum-cost window decoder** (DKLP §6.2 with the weight of eq. (weight), toric.tex
lines 751–772, a finite minimisation): window `j` returns a candidate correction of least total
cost `∑ i, c i`, and `∅` when there is none. -/
noncomputable def minCostDec (ends : ι → V × V) (W : WindowSchedule ι V n) (c : ι → ℝ) :
    Fin n → (V → F2) → Finset ι := fun j τ =>
  if h : (windowCandidates ends W j τ).Nonempty then
    Classical.choose (exists_min_image _ (fun G => ∑ i ∈ G, c i) h) else ∅

omit [DecidableEq ι] in
/-- When window `j` has a candidate correction, `minCostDec` returns one of least cost (DKLP
§6.2). -/
theorem minCostDec_spec {ends : ι → V × V} {W : WindowSchedule ι V n} {c : ι → ℝ} {j : Fin n}
    {τ : V → F2} (h : (windowCandidates ends W j τ).Nonempty) :
    minCostDec ends W c j τ ∈ windowCandidates ends W j τ ∧
      ∀ G ∈ windowCandidates ends W j τ, ∑ i ∈ minCostDec ends W c j τ, c i ≤ ∑ i ∈ G, c i := by
  simp only [minCostDec, h, ↓reduceDIte]
  exact Classical.choose_spec (exists_min_image _ (fun G => ∑ i ∈ G, c i) h)

omit [DecidableEq ι] in
/-- The minimum-cost window decoder uses only the labels of its window (DKLP §6.2). -/
theorem minCostDec_subset (ends : ι → V × V) (W : WindowSchedule ι V n) (c : ι → ℝ) (j : Fin n)
    (τ : V → F2) : minCostDec ends W c j τ ⊆ W.lab j := by
  by_cases h : (windowCandidates ends W j τ).Nonempty
  · exact (mem_windowCandidates.mp (minCostDec_spec (c := c) h).1).1
  · simp [minCostDec, h]

/-- **Existence of minimum-cost window decoders** (DKLP §6.2). If, for every fault set, the
target of each window can be met by a subset of its labels as soon as the earlier windows have met
theirs, the decoder `minCostDec` is a minimum-cost window decoder for the costs `c`. -/
theorem isMinCostWindowDecoder_minCostDec (ends : ι → V × V) (W : WindowSchedule ι V n)
    (c : ι → ℝ)
    (solv : ∀ (F : Finset ι) (j : Fin n), (∀ m : Fin n, m < j → ∀ v, W.int m v →
        marks ends (windowOutput ends W (minCostDec ends W c) F m) v =
          windowTarget ends W (minCostDec ends W c) F m v) →
      ∃ G ⊆ W.lab j, ∀ v, W.int j v →
        marks ends G v = windowTarget ends W (minCostDec ends W c) F j v) :
    IsMinCostWindowDecoder ends W (minCostDec ends W c) c := by
  have syn : ∀ (F : Finset ι) (k : ℕ) (hk : k < n) (v : V), W.int ⟨k, hk⟩ v →
      marks ends (windowOutput ends W (minCostDec ends W c) F ⟨k, hk⟩) v =
        windowTarget ends W (minCostDec ends W c) F ⟨k, hk⟩ v := by
    intro F k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk v hv
      obtain ⟨G, hG, hGv⟩ := solv F ⟨k, hk⟩ fun m hm => ih m (Fin.lt_def.mp hm) m.isLt
      have hne : (windowCandidates ends W ⟨k, hk⟩
          (windowTarget ends W (minCostDec ends W c) F ⟨k, hk⟩)).Nonempty :=
        ⟨G, mem_windowCandidates.mpr ⟨hG, hGv⟩⟩
      exact (mem_windowCandidates.mp (minCostDec_spec (c := c) hne).1).2 v hv
  refine ⟨minCostDec_subset ends W c, fun F j v hv => syn F j j.isLt v hv, ?_⟩
  intro F j G hG hGv
  have hne : (windowCandidates ends W j
      (windowTarget ends W (minCostDec ends W c) F j)).Nonempty :=
    ⟨G, mem_windowCandidates.mpr ⟨hG, hGv⟩⟩
  exact (minCostDec_spec hne).2 G (mem_windowCandidates.mpr ⟨hG, hGv⟩)

end LabelledCycles

namespace Toric.TimeBoundary

open Finset LabelledCycles

variable {L T : ℕ}

open scoped Classical in
/-- **The windowed toric memory with costs** (DKLP §6.2, toric.tex lines 1043–1061, with the
window decoders minimising the weight of eq. (weight), lines 751–772). Take the time boundaries
as interior vertices, any window schedule meeting `ClusterSchedule`, and minimum-cost window
decoders for nonnegative costs `c`. For `1 ≤ ℓ ≤ L` and local stochastic noise with rates
`r ≤ e ^ (-c)`, `e ^ (-c) ≤ ρ ^ 6` at every link, `ρ ≥ 0`, `20 e ρ < 1`, the projected residual of
the committed corrections winds around the torus with probability at most
`(3T + 4) L² / (10 e) · (20 e ρ) ^ ℓ / (1 - 20 e ρ)`. -/
theorem prob_winding_windowed_le_cost (hL : 2 ≤ L) (cut : Site L) {n : ℕ}
    {W : WindowSchedule (Loc L T) _ n}
    {dec : Fin n → (Fin (T + 3) × Site L → F2) → Finset (Loc L T)} {ℓ : ℕ}
    {c : Loc L T → ℝ} (hS : ClusterSchedule ends (fun _ => False) W ℓ)
    (hD : IsMinCostWindowDecoder ends W dec c) (hc : ∀ i, 0 ≤ c i)
    (hℓ : 1 ≤ ℓ) (hℓL : ℓ ≤ L) {w : Finset (Loc L T) → ℝ} {r : Loc L T → ℝ} {ρ : ℝ}
    (noise : IsLocalStochastic w r) (hrc : ∀ i, r i ≤ Real.exp (-c i)) (hρ0 : 0 ≤ ρ)
    (hcρ : ∀ i, Real.exp (-c i) ≤ ρ ^ 6) (hr : 20 * Real.exp 1 * ρ < 1) :
    ∑ F with winding cut (project (ofSet (symmDiff F (committed ends W dec F n))) T) ≠ 0, w F ≤
      ((3 * T + 4) * L ^ 2 : ℝ) / (10 * Real.exp 1) * (20 * Real.exp 1 * ρ) ^ ℓ /
        (1 - 20 * Real.exp 1 * ρ) := by
  have dist : ∀ S : Finset (Loc L T), IsRelClosed ends (fun _ => False) S →
      (labelGraph ends).IsConnectedFinset S → S.card < ℓ →
        winding cut (project (ofSet S) T) = 0 := by
    intro S hS' _ hcard
    by_contra hw
    have closed : marks ends S = 0 := funext fun v => hS' v not_false
    have := card_le_of_closed_winding hL cut closed hw
    omega
  have h10 : (2 * Real.exp 1 * ((10 : ℕ) : ℝ) * ρ) = 20 * Real.exp 1 * ρ := by push_cast; ring
  have bound := prob_logical_windowed_le_cost (Δ := 10) hS hD hc _
    (winding_project_symmDiff cut) dist labelGraph_degree_le_ten (by norm_num) hℓ noise hrc hρ0
    hcρ (by rw [h10]; exact hr)
  rw [h10, card_loc] at bound
  refine le_trans (le_of_eq (sum_congr (by ext F; simp) fun _ _ => rfl))
    (bound.trans (le_of_eq ?_))
  push_cast
  ring

variable {n s B : ℕ}

/-- **Minimum-cost window decoders for the slab schedule** (DKLP §6.2): when slabs have at
least two layers and `(n - 1) s ≤ T + 1`, the finite minimisation `minCostDec` is a minimum-cost
window decoder of the slab schedule, for any costs `c`. -/
theorem isMinCostWindowDecoder_slab (c : Loc L T → ℝ) (hs : 2 ≤ s)
    (hnT : (n - 1) * s ≤ T + 1) :
    IsMinCostWindowDecoder ends (slabSchedule (L := L) (T := T) n s B)
      (minCostDec ends (slabSchedule n s B) c) c :=
  isMinCostWindowDecoder_minCostDec ends _ c fun F j hprev =>
    exists_window_solution hs hnT _ (minCostDec_subset ends _ c) F j hprev

/-- The two error rates of DKLP §4.1 and §5.1 on the spacetime lattice: rate `p` on data links
(qubit errors, horizontal links) and rate `q` on readout links and on the reference record
(measurement errors, vertical links). -/
def twoRate (p q : ℝ) : Loc L T → ℝ
  | .inl _ => p
  | .inr _ => q

/-- **The log-odds costs** of DKLP eq. (weight), toric.tex lines 751–772: a link of rate `x`
costs `log((1 - x) / x)`, so that a chain of `H` data links and `V` readout links costs
`H log((1-p)/p) + V log((1-q)/q)`. -/
noncomputable def logOddsCost (p q : ℝ) (i : Loc L T) : ℝ :=
  Real.log ((1 - twoRate p q i) / twoRate p q i)

/-- The exponential of minus the log-odds cost of a rate `0 < x < 1` is the odds `x / (1 - x)`. -/
theorem exp_neg_log_odds {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    Real.exp (-Real.log ((1 - x) / x)) = x / (1 - x) := by
  rw [Real.exp_neg, Real.exp_log (div_pos (by linarith) h0), inv_div]

open scoped Classical in
/-- **The windowed toric memory of DKLP §6.2 with log-odds weights and two rates** (toric.tex
lines 1043–1061, with the weight of eq. (weight), lines 751–772; cluster route of
`docs/paper-gaps/dklp02_window_recovery.tex`). Decode the links of rounds `0, …, T` with
`n = ⌊(T + 1) / s⌋ + 1` windows of the slab schedule (slabs of `s ≥ 2 ℓ` layers, buffer
`B ≥ ℓ`), each window decoder choosing a correction of least weight
`H log((1-p)/p) + V log((1-q)/q)`, with both time boundaries as interior vertices. For local
stochastic noise of rate `p` on data links and `q` on readout links, `0 < p, q < 1`, and any
`ρ ≥ 0` with `p / (1 - p) ≤ ρ ^ 6`, `q / (1 - q) ≤ ρ ^ 6` and `20 e ρ < 1`, the projected
residual of the committed corrections winds around the torus, for `1 ≤ ℓ ≤ L`, with probability
at most `n · 3 s L² / (10 e) · (20 e ρ) ^ ℓ / (1 - 20 e ρ)`: linear in the number of windows.

**Scope restriction (perfect final readout, one threshold for both rates):** the final time
boundary is read perfectly, and both odds are bounded by one `ρ ^ 6`
(`docs/paper-gaps/dklp02_window_recovery.tex`). -/
theorem prob_winding_slab_le_logOdds (hL : 2 ≤ L) (cut : Site L) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hℓL : ℓ ≤ L) (hs : 2 * ℓ ≤ s) (hB : ℓ ≤ B) {w : Finset (Loc L T) → ℝ} {p q ρ : ℝ}
    (noise : IsLocalStochastic w (twoRate p q)) (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q)
    (hq1 : q < 1) (hρ0 : 0 ≤ ρ) (hpρ : p / (1 - p) ≤ ρ ^ 6) (hqρ : q / (1 - q) ≤ ρ ^ 6)
    (hr : 20 * Real.exp 1 * ρ < 1) :
    ∑ F with winding cut (project (ofSet (symmDiff F
        (committed ends (slabSchedule ((T + 1) / s + 1) s B)
          (minCostDec ends (slabSchedule ((T + 1) / s + 1) s B) (logOddsCost p q)) F
          ((T + 1) / s + 1)))) T) ≠ 0, w F ≤
      ((T + 1) / s + 1 : ℕ) * ((3 * s * L ^ 2 : ℝ) / (10 * Real.exp 1) *
        (20 * Real.exp 1 * ρ) ^ ℓ / (1 - 20 * Real.exp 1 * ρ)) := by
  obtain ⟨h1, h2⟩ := slabCount_spec (T := T) (s := s) (by omega)
  set N := (T + 1) / s + 1
  have hρ1 : ρ ^ 6 ≤ 1 := by
    have : ρ ≤ 1 := by
      have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      nlinarith
    exact pow_le_one₀ hρ0 this
  have hexp : ∀ i : Loc L T, Real.exp (-logOddsCost p q i) =
      twoRate p q i / (1 - twoRate p q i) := by
    rintro (_ | _)
    · exact exp_neg_log_odds hp0 hp1
    · exact exp_neg_log_odds hq0 hq1
  have hodds : ∀ i : Loc L T, twoRate p q i / (1 - twoRate p q i) ≤ ρ ^ 6 := by
    rintro (_ | _)
    · exact hpρ
    · exact hqρ
  have hrate : ∀ i : Loc L T, 0 < twoRate p q i ∧ twoRate p q i < 1 := by
    rintro (_ | _)
    · exact ⟨hp0, hp1⟩
    · exact ⟨hq0, hq1⟩
  have hc : ∀ i : Loc L T, 0 ≤ logOddsCost p q i := by
    intro i
    obtain ⟨h0, h1⟩ := hrate i
    have hle : twoRate p q i / (1 - twoRate p q i) ≤ 1 := (hodds i).trans hρ1
    rw [div_le_one (by linarith)] at hle
    exact Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith)
  have hrc : ∀ i : Loc L T, twoRate p q i ≤ Real.exp (-logOddsCost p q i) := by
    intro i
    obtain ⟨h0, h1⟩ := hrate i
    rw [hexp i, le_div_iff₀ (by linarith)]
    nlinarith
  have bound := prob_winding_windowed_le_cost hL cut (clusterSchedule_slab hℓ hs hB
    (Nat.le_add_left 1 _)) (isMinCostWindowDecoder_slab (logOddsCost p q) (by omega) h1) hc hℓ
    hℓL noise hrc hρ0 (fun i => (hexp i).trans_le (hodds i)) hr
  refine bound.trans ?_
  have hden : 0 < 1 - 20 * Real.exp 1 * ρ := by linarith
  have hc' : ((3 * T + 4) * L ^ 2 : ℝ) ≤ N * (3 * s * L ^ 2) := by
    have h3 : (3 * T + 4 : ℝ) ≤ 3 * (N * s) := by
      exact_mod_cast (show 3 * T + 4 ≤ 3 * (N * s) by omega)
    nlinarith [sq_nonneg (L : ℝ)]
  calc ((3 * T + 4) * L ^ 2 : ℝ) / (10 * Real.exp 1) * (20 * Real.exp 1 * ρ) ^ ℓ /
        (1 - 20 * Real.exp 1 * ρ)
      ≤ (N * (3 * s * L ^ 2) : ℝ) / (10 * Real.exp 1) * (20 * Real.exp 1 * ρ) ^ ℓ /
        (1 - 20 * Real.exp 1 * ρ) := by gcongr
    _ = _ := by ring

end Toric.TimeBoundary
