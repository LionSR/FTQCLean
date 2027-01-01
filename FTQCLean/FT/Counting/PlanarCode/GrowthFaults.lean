/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.PlanarCode.RectSpacetimeCode

/-!
# Growth steps with faults in the growth CNOT layers

`SurfaceComputation.IsGrowthSector` (`FTQCLean.FT.Counting.PlanarCode.GrowthGadget`) has one fault
location per link of the growing spacetime graph: the phenomenological data and readout errors of
the rounds (DKLP §4.1). The growth circuit of `FTQCLean.FT.Counting.PlanarCode.GrowthMoves` acts by
two layers of CNOTs between two rounds; a fault in a CNOT acts on its two qubits, so it flips at
most two data links of the next layer (Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §7:
"a fault in a CNOT gate can damage both qubits"; §8.3 for the growth).

* `SurfaceComputation.IsNoisyGrowthSector k`: a growth sector whose links are flipped by
  *sources*: at most `k` physical locations per link (its own storage location, the CNOTs of the
  growth layers acting on its qubit), each location a source of at most two links. The CNOT
  locations are extra locations of the gadget, not links of the graph, so the graph and its degree
  bound are unchanged.
* `SurfaceComputation.walkBound_mono`: the path weight is monotone in the number of links.
* `SurfaceComputation.IsNoisyGrowthSector.witnessed`: **the failure of a growth sector with
  CNOT-layer faults is witnessed** under local stochastic noise of rate `p` with weight
  `walkBound (12 d³) 5 d (k √p)`, for `5 · 2 √(k √p) < 1` (DKLP §5.2–5.3; a fault set flipping
  `n` links has at least `n / 2` faulty locations).
* `SurfaceComputation.IsGrowthSector.isNoisyGrowthSector`: a growth sector without CNOT faults is
  the case `k = 1` (one source per link).

**Scope restriction (growth CNOT sources):** the sources of each link are structural data with
the stated counts; they are not derived from the CNOT schedule of
`FTQCLean.FT.Counting.PlanarCode.GrowthMoves` (which CNOT acts on which link's qubit), and a fault
that propagates through a later CNOT of the same growth step is counted only through the two links
it flips. See `docs/paper-gaps/dklp02_surgery_seams.tex`.
-/

open Finset LabelledCycles
open scoped symmDiff

namespace SurfaceComputation

variable {Loc Ω : Type*} {path : Ω → Finset Loc}

/-- **The path weight is monotone in the number of links** (DKLP §5.3). -/
theorem walkBound_mono {V V' : ℝ} {D ℓ : ℕ} {p : ℝ} (hD : 0 < D) (hV : V ≤ V')
    (hr : D * (2 * Real.sqrt p) < 1) : walkBound V D ℓ p ≤ walkBound V' D ℓ p := by
  unfold walkBound
  have h1 : 0 ≤ ((D : ℝ) * (2 * Real.sqrt p)) ^ ℓ := by positivity
  have h2 : 0 < 1 - (D : ℝ) * (2 * Real.sqrt p) := by linarith
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  gcongr

/-- **A growth sector with faults in the growth CNOT layers** (DKLP §7, §8.3, §5.3). As
`IsGrowthSector`, except that the links of the growing spacetime graph are not locations
themselves: each link has a set `src` of at most `k` source locations in `R` (its storage
location and the CNOTs of the growth layers acting on its qubit), each location is a source of at
most two links (a CNOT acts on two qubits), and a link of the run's fault set is flipped only if
one of its sources is faulty. Structural data only. -/
def IsNoisyGrowthSector [DecidableEq Loc] (k : ℕ) (path : Ω → Finset Loc) (R : Finset Loc)
    (E : Ω → Prop) (d : ℕ) : Prop :=
  ∃ (L W T : ℕ) (Lt Wt : ℕ → ℕ) (_ : ∀ t, t ≤ T → d ≤ Lt t) (_ : L ≤ d + 1) (_ : W ≤ d + 1)
    (_ : T ≤ d) (src : GrowSpacetime.Loc L W T Lt Wt → Finset Loc)
    (dec : Finset (GrowSpacetime.Loc L W T Lt Wt) → Finset (GrowSpacetime.Loc L W T Lt Wt))
    (loc : Ω → Finset (GrowSpacetime.Loc L W T Lt Wt)),
    (∀ s, (src s).card ≤ k) ∧ (∀ l, #(univ.filter fun s => l ∈ src s) ≤ 2) ∧
      (∀ s, src s ⊆ R) ∧ (∀ ω, ∀ s ∈ loc ω, ∃ l ∈ src s, l ∈ path ω) ∧
      (∀ F, IsRelClosed (GrowSpacetime.ends Lt Wt) (GrowSpacetime.bd Lt) (F ∆ dec F)) ∧
      (∀ F G, IsRelClosed (GrowSpacetime.ends Lt Wt) (GrowSpacetime.bd Lt) (F ∆ G) →
        (dec F).card ≤ G.card) ∧
      ∀ ω, E ω →
        crossing (GrowSpacetime.ends Lt Wt) RectSpacetime.col 0 (loc ω ∆ dec (loc ω)) ≠ 0

/-- **A growth sector with CNOT-layer faults is witnessed** (DKLP §5.2–5.3, §7, §8.3): with weight
`walkBound (12 d³) 5 d (k √p)` under local stochastic noise of rate `p`, for `d ≥ 1` and
`5 · 2 √(k √p) < 1`. -/
theorem IsNoisyGrowthSector.witnessed [DecidableEq Loc] {k : ℕ} {R : Finset Loc} {E : Ω → Prop}
    {d : ℕ} {p : ℝ} (hm : IsNoisyGrowthSector k path R E d) (hd : 1 ≤ d) (hp : 0 ≤ p)
    (hp1 : p ≤ 1) (hr : 5 * (2 * Real.sqrt (k * p ^ ((2 : ℕ) : ℝ)⁻¹)) < 1) :
    Witnessed path (fun _ => p) R E
      (walkBound (12 * (d : ℝ) ^ 3) 5 d (k * p ^ ((2 : ℕ) : ℝ)⁻¹)) := by
  classical
  obtain ⟨L, W, T, Lt, Wt, hdL, hL, hW, hT, src, dec, loc, hk, hmult, hsub, hloc, hsyn, hmin,
    hE⟩ := hm
  have w := Witnessed.ofWalkSetsSources (path := path) (GrowSpacetime.ends Lt Wt)
    GrowSpacetime.ends_ne (D := 5) (by norm_num) GrowSpacetime.degreeIn_le_six src (k := k)
    (m := 2) (by norm_num) hk hmult hp hp1 (by exact_mod_cast hr) hd loc hloc
    (E := fun ω => crossing (GrowSpacetime.ends Lt Wt) RectSpacetime.col 0
      (loc ω ∆ dec (loc ω)) ≠ 0)
    fun ω bad => by
      obtain ⟨C, sub, closed, walk, odd⟩ := exists_relPolygon_of_additive
        (GrowSpacetime.ends Lt Wt) (GrowSpacetime.bd Lt)
        (crossing (GrowSpacetime.ends Lt Wt) RectSpacetime.col 0)
        (fun _ _ hAB => crossing_union (GrowSpacetime.ends Lt Wt) RectSpacetime.col 0 hAB) _
        (fun i _ => GrowSpacetime.ends_ne i) (hsyn (loc ω)) bad
      have half := half_weight_of_minCost (GrowSpacetime.ends Lt Wt) (GrowSpacetime.bd Lt)
        (fun _ => 1) (hsyn (loc ω))
        (fun G hG => by rw [labelCost_one, labelCost_one]; exact hmin _ G hG) sub closed
      rw [labelCost_one, labelCost_one] at half
      exact ⟨C, walk, GrowSpacetime.card_le_of_crossing hdL closed odd, half⟩
  refine w.mono (fun l hl => ?_) hE (walkBound_mono (by norm_num) ?_ (by exact_mod_cast hr))
  · obtain ⟨s, -, hs⟩ := mem_biUnion.mp hl
    exact hsub s hs
  · exact_mod_cast card_growLoc_le (Lt := Lt) (Wt := Wt) hd hL hW hT

/-- **A growth sector without CNOT faults is the case `k = 1`** (DKLP §8.3): one source per
link, its embedded location. -/
theorem IsGrowthSector.isNoisyGrowthSector [DecidableEq Loc] {R : Finset Loc} {E : Ω → Prop}
    {d : ℕ} (hm : IsGrowthSector path R E d) : IsNoisyGrowthSector 1 path R E d := by
  classical
  obtain ⟨L, W, T, Lt, Wt, hdL, hL, hW, hT, emb, dec, loc, hR, hloc, hsyn, hmin, hE⟩ := hm
  refine ⟨L, W, T, Lt, Wt, hdL, hL, hW, hT, fun s => {emb s}, dec, loc, fun s => by simp,
    fun l => ?_, fun s => ?_, fun ω s hs => ⟨emb s, mem_singleton_self _,
      hloc ω (mem_map_of_mem emb hs)⟩, hsyn, hmin, hE⟩
  · refine (card_le_one.mpr fun a ha b hb => ?_).trans (by norm_num)
    simp only [mem_filter, mem_univ, mem_singleton, true_and] at ha hb
    exact emb.injective (ha.symm.trans hb)
  · intro l hl
    rw [mem_singleton] at hl
    exact hR (hl ▸ mem_map_of_mem emb (mem_univ s))

end SurfaceComputation
