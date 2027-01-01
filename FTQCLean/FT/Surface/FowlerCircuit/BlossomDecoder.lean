/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.Matching.GraphBlossom
import FTQCLean.FT.Surface.FowlerCircuit.MinWeightMatching
import FTQCLean.FT.Surface.FowlerCircuit.RefinedThreshold
import FTQCLean.FT.Surface.FowlerCircuit.Repeated.MinWeight
import FTQCLean.FT.Surface.FowlerCircuit.UnitWeight

/-!
# Edmonds' blossom decoders for Fowler's surface-code circuits

`FowlerCircuit.matchingGraph` and `FowlerCircuit.repeatedGraph` both use injective detector
positions (`detPos_injective`), so `MatchingGraph.blossomDecoder` and
`MatchingGraph.weightedBlossomDecoder` (`FTQCLean.FT.Decoding.Matching.GraphBlossom`) apply
directly: running Edmonds' blossom algorithm (`Blossom.algorithm_correct`) on the corrected
boundary graph (`Edmonds.boundaryGraph`)—with edge subdivision for integer weights—produces
concrete unit-weight and weighted minimum-cost matching decoders for both circuits, with no
existence assumption on the decoder.

## Unit-weight blossom decoders

* Printed eight-step (`1206.0800v2`, Fig. 2) and six-step circuits:
  `blossomDecoder` achieves `5 / 11616` (`eightStep_blossom_tvDist_memoryLaw_le`) and
  `15 / 25168` (`sixStep_blossom_tvDist_memoryLaw_le`).
* Repeated-measurement circuit without ancilla reset (`1009.3686`, Fig. 1):
  `repeatedBlossomDecoder` achieves Fowler's `5 / 6776` (`tvDist_repeatedLaw_blossom_le_fowler`)
  and **`3 / 2000 = 1.5 · 10⁻³`** (`tvDist_repeatedLaw_blossom_le`,
  `tendsto_tvDist_repeatedLaw_blossom`).

## Weighted blossom decoders (fixed, `p`-independent integer edge weights)

Choosing rational-power weights `y k s = α ^ n k s` turns `-log (y k s)` into
`(-log α) * n k s`, so `MatchingGraph.weightedBlossomDecoder` realizes exact minimum-cost
decoding via `Blossom.algorithm_correct` on an edge-subdivided boundary graph with small
constant integer edge weights:

* Printed eight-step circuit (`1206.0800v2`, Fig. 2): `eightStepBlossomDecoder` (weights `12`–`17`)
  achieves **`p ≤ 1 / 960 > 1.04 · 10⁻³`** (`eightStep_weightedBlossom_tvDist_memoryLaw_le`,
  `tendsto_eightStep_weightedBlossom_tvDist_memoryLaw`).
* Six-step circuit: `sixStepBlossomDecoder` (weights `12`–`16`) achieves
  **`p ≤ 1 / 740 > 1.35 · 10⁻³`** (`sixStep_weightedBlossom_tvDist_memoryLaw_le`,
  `tendsto_sixStep_weightedBlossom_tvDist_memoryLaw`).
* Repeated-measurement circuit (`1009.3686`, Fig. 1):
  * `repeatedWeightedBlossomDecoder` (weights `12`–`16`) achieves **`1.66 · 10⁻³`** for
    `standardRates` (`tvDist_repeatedLaw_weightedBlossom_le`,
    `tendsto_tvDist_repeatedLaw_weightedBlossom`);
  * `repeatedRegionBlossomDecoder` (weights `52`–`68`) achieves the entire threshold region
    `OpRates.InRegion`—covering **`1.5 · 10⁻³`** (standard), **`1.7 · 10⁻³`** (balanced), and
    **`2.16 · 10⁻³`** (ion-trap) (`OpRates.InRegion.tvDist_repeatedLaw_blossom_le`,
    `OpRates.InRegion.tendsto_tvDist_repeatedLaw_blossom`);
  * `repeatedMisreportBlossomDecoder` (weights `13`–`17`) achieves **`1.1 · 10⁻³`** under arbitrary
    splits between wrong projections and wrong reports (`tvDist_repeatedLaw_misreportBlossom_le`,
    `tendsto_tvDist_repeatedLaw_misreportBlossom`).

Source: A. G. Fowler, *Proof of finite surface code threshold for matching*, arXiv:1206.0800v2;
D. S. Wang, A. G. Fowler and L. C. L. Hollenberg, arXiv:1009.3686, Fig. 1;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft, §17.2.1–§17.2.2.
-/

open Finset ComposableFT

namespace FowlerCircuit

variable {m T : ℕ} {b : CheckBasis}

/-- Distinct detectors of Fowler's circuit occupy distinct lattice vertices. -/
theorem detPos_injective : Function.Injective (detPos (m := m) (T := T)) := by
  rintro ⟨t₁, i₁, Y₁⟩ ⟨t₂, i₂, Y₂⟩ h
  simp only [detPos, Prod.mk.injEq] at h
  have ht : t₁ = t₂ := Fin.ext (by omega)
  have hi : i₁ = i₂ := Fin.ext (by omega)
  have hY : Y₁ = Y₂ := Fin.ext (by omega)
  subst ht; subst hi; subst hY; rfl

/-! ### Unit-weight Edmonds blossom decoders -/

/-- **Edmonds' blossom decoder for Fowler's surface-code circuit**: runs `Blossom.algorithm_correct`
on the corrected boundary graph of `matchingGraph b m T` and routes the matching along shortest
paths. -/
noncomputable def blossomDecoder (b : CheckBasis) (m T : ℕ) : Decoder (problem b m T) :=
  (matchingGraph b m T).blossomDecoder

/-- `blossomDecoder` is a unit-weight matching decoder (`IsUnitMatchingDecoder`). -/
theorem isUnitMatchingDecoder_blossomDecoder :
    IsUnitMatchingDecoder (blossomDecoder b m T) :=
  (matchingGraph b m T).isMinCost_blossomDecoder detPos_injective

/-- `blossomDecoder` is a minimum-weight matching decoder (`IsMinWeightMatching`). -/
theorem isMinWeightMatching_blossomDecoder :
    IsMinWeightMatching (matchingGraph b m T) (blossomDecoder b m T) :=
  (matchingGraph b m T).isMinCost_blossomDecoder_elim detPos_injective

/-- **Circuit-level surface-code threshold with Edmonds' blossom decoder** (Fowler `1206.0800v2`,
Fig. 2, eight steps per round): for `p < 5/11616 ≈ 4.30 · 10⁻⁴`, the output of the quantum circuit
decoded by `blossomDecoder` is within
`5 (T + 2) (m + 1) √(11616 p / 5) ^ (m + 1) / (1 - √(11616 p / 5))` of the noiseless logical
operator. -/
theorem eightStep_blossom_tvDist_memoryLaw_le {p : ℝ} (hp : 0 < p) (hp0 : p < 5 / 11616)
    (hm : 1 ≤ m) :
    tvDist (memoryLaw p p (blossomDecoder b m T)) (pointDistOn (some 0)) ≤
      5 * (T + 2) * (m + 1) * √(11616 / 5 * p) ^ (m + 1) / (1 - √(11616 / 5 * p)) :=
  eightStep_unitWeight_tvDist_memoryLaw_le hp hp0 hm isUnitMatchingDecoder_blossomDecoder

/-- **Circuit-level threshold with Edmonds' blossom decoder for the six-step circuit**, with
threshold `p < 15/25168 ≈ 5.96 · 10⁻⁴`. -/
theorem sixStep_blossom_tvDist_memoryLaw_le {p : ℝ} (hp : 0 < p) (hp0 : p < 15 / 25168)
    (hm : 1 ≤ m) :
    tvDist (memoryLaw p 0 (blossomDecoder b m T)) (pointDistOn (some 0)) ≤
      5 * (T + 2) * (m + 1) * √(25168 / 15 * p) ^ (m + 1) / (1 - √(25168 / 15 * p)) :=
  sixStep_unitWeight_tvDist_memoryLaw_le hp hp0 hm isUnitMatchingDecoder_blossomDecoder

/-- **Below `5 / 11616`, the printed circuit decoded by Edmonds' blossom algorithm converges to its
noiseless output** as the code distance grows. -/
theorem tendsto_eightStep_blossom_tvDist_memoryLaw {p : ℝ} (hp : 0 < p) (hp0 : p < 5 / 11616) :
    Filter.Tendsto
      (fun n => tvDist (memoryLaw p p (blossomDecoder b (n + 1) (n + 1))) (pointDistOn (some 0)))
      Filter.atTop (nhds 0) :=
  squeeze_zero (fun _ => tvDist_nonneg _ _)
    (fun n => eightStep_blossom_tvDist_memoryLaw_le hp hp0 (Nat.succ_pos n))
    (tendsto_failureBound (Real.sqrt_nonneg _) ((Real.sqrt_lt' one_pos).2 (by linarith)))

/-- **Edmonds' blossom decoder for the repeated-measurement surface-code circuit** (`1009.3686`,
Fig. 1, with no wrong reports): runs `Blossom.algorithm_correct` on the corrected boundary graph of
`repeatedGraph b m T ∅`. -/
noncomputable def repeatedBlossomDecoder (b : CheckBasis) (m T : ℕ) :
    Decoder (repeatedProblem b m T ∅) :=
  (repeatedGraph b m T ∅).blossomDecoder

/-- `repeatedBlossomDecoder` is a minimum-weight matching decoder for `repeatedGraph b m T ∅`. -/
theorem isMinWeightMatching_repeatedBlossomDecoder :
    IsMinWeightMatching (repeatedGraph b m T ∅) (repeatedBlossomDecoder b m T) :=
  (repeatedGraph b m T ∅).isMinCost_blossomDecoder_elim detPos_injective

/-- **Fowler's bound with Edmonds' blossom decoder** (`1206.0800v2`, `p < 5/6776 ≈ 7.4 · 10⁻⁴`) on
the repeated-measurement circuit (`1009.3686`, Fig. 1). -/
theorem tvDist_repeatedLaw_blossom_le_fowler {p : ℝ} (hp : 0 < p) (hp0 : p < 5 / 6776)
    (hm : 1 ≤ m) :
    tvDist (repeatedLaw (standardRates p) ∅ (repeatedBlossomDecoder b m T)) (pointDistOn (some 0)) ≤
      5 * (T + 2) * (m + 1) * (22 * √(14 / 5 * p)) ^ (m + 1) / (1 - 22 * √(14 / 5 * p)) :=
  tvDist_repeatedLaw_le_of_minWeight hp hp0 hm isMinWeightMatching_repeatedBlossomDecoder

/-- **Circuit-level surface-code threshold `1.5 · 10⁻³` with Edmonds' blossom decoder**
(`1009.3686`, Fig. 1): if all operations fail with probability `p ≤ 3 / 2000`, the output decoded
by `repeatedBlossomDecoder` is within `(2500 / 3) (T + 2) (m + 1) (497 / 500) ^ (m + 1)` of its
noiseless value, in both bases `b`. -/
theorem tvDist_repeatedLaw_blossom_le {p : ℝ} (hp : 0 ≤ p) (hp0 : p ≤ 3 / 2000) (hm : 1 ≤ m) :
    tvDist (repeatedLaw (standardRates p) ∅ (repeatedBlossomDecoder b m T)) (pointDistOn (some 0)) ≤
      2500 / 3 * (T + 2) * (m + 1) * (497 / 500) ^ (m + 1) :=
  tvDist_repeatedLaw_minWeight_le hp hp0 hm isMinWeightMatching_repeatedBlossomDecoder

/-- **Edmonds' blossom decoder at `p ≤ 10⁻³`**: decay factor `33 / 40` per unit of distance. -/
theorem tvDist_repeatedLaw_blossom_le_of_le_thousandth {p : ℝ} (hp : 0 ≤ p) (hp0 : p ≤ 1 / 1000)
    (hm : 1 ≤ m) :
    tvDist (repeatedLaw (standardRates p) ∅ (repeatedBlossomDecoder b m T)) (pointDistOn (some 0)) ≤
      200 / 7 * (T + 2) * (m + 1) * (33 / 40) ^ (m + 1) :=
  tvDist_repeatedLaw_minWeight_le_of_le_thousandth hp hp0 hm
    isMinWeightMatching_repeatedBlossomDecoder

/-- **Edmonds' blossom algorithm achieves a circuit-level threshold of at least `1.5 · 10⁻³`** on
the repeated-measurement surface-code circuit (`1009.3686`, Fig. 1). -/
theorem tendsto_tvDist_repeatedLaw_blossom {p : ℝ} (hp : 0 ≤ p) (hp0 : p ≤ 3 / 2000) :
    Filter.Tendsto
      (fun n => tvDist (repeatedLaw (standardRates p) ∅ (repeatedBlossomDecoder b (n + 1) (n + 1)))
        (pointDistOn (some 0)))
      Filter.atTop (nhds 0) :=
  tendsto_tvDist_repeatedLaw_minWeight hp hp0 fun _ => isMinWeightMatching_repeatedBlossomDecoder

/-! ### Weighted Edmonds blossom bridge for `PatchGraph` -/

/-- Integer link weights by line kind, matching the indexing of `lineVal`. -/
def lineWeight (b : CheckBasis) (m : ℕ) (n : LineKind → Bool → ℕ) :
    Sym2 (ℤ × ℤ × ℤ) → ℕ :=
  Sym2.lift ⟨fun u v => ∑ k, if (v - u = LineKind.dir b k ∨ u - v = LineKind.dir b k) ∧
      (0 ≤ u.2.2 ∧ u.2.2 ≤ m) ∧ 0 ≤ v.2.2 ∧ v.2.2 ≤ m then
        n k (decide (v.2.2 = u.2.2 ∧ (u.2.2 = 0 ∨ u.2.2 = m))) else 0, fun u v => by
    refine sum_congr rfl fun k _ => ?_
    refine if_congr (and_congr or_comm and_comm) (congrArg _ (decide_eq_decide.2 ?_)) rfl
    constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨h.symm, h ▸ h'⟩⟩

theorem lineWeight_mk (n : LineKind → Bool → ℕ) (u v : ℤ × ℤ × ℤ) : lineWeight b m n s(u, v) =
    ∑ k, if (v - u = LineKind.dir b k ∨ u - v = LineKind.dir b k) ∧
      (0 ≤ u.2.2 ∧ u.2.2 ≤ m) ∧ 0 ≤ v.2.2 ∧ v.2.2 ≤ m then
        n k (decide (v.2.2 = u.2.2 ∧ (u.2.2 = 0 ∨ u.2.2 = m))) else 0 := rfl

theorem lineWeight_add (n : LineKind → Bool → ℕ) (u : ℤ × ℤ × ℤ) {x : ℤ × ℤ × ℤ} {k : LineKind}
    (hx : x = LineKind.dir b k ∨ x = -LineKind.dir b k) : lineWeight b m n s(u, u + x) =
      if (0 ≤ u.2.2 ∧ u.2.2 ≤ m) ∧ 0 ≤ u.2.2 + x.2.2 ∧ u.2.2 + x.2.2 ≤ m then
        n k (decide (x.2.2 = 0 ∧ (u.2.2 = 0 ∨ u.2.2 = m))) else 0 := by
  rw [lineWeight_mk, sum_eq_single k]
  · simp only [add_sub_cancel_left, sub_add_cancel_left, Prod.snd_add, add_eq_left]
    refine if_congr (and_iff_right ?_) rfl rfl
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (neg_neg _)
  · intro k' _ hk'
    refine ite_eq_right fun h => hk' ?_
    simp only [add_sub_cancel_left, sub_add_cancel_left] at h
    rcases hx with rfl | rfl <;> rcases h.1 with h | h
    · exact (LineKind.dir_injective h).symm
    · exact absurd h.symm (LineKind.dir_ne_neg k' k)
    · exact absurd h.symm (LineKind.dir_ne_neg k' k)
    · exact (LineKind.dir_injective ((neg_neg _).symm.trans h)).symm
  · simp

/-- Rational-power link weights `α ^ n k s` (or `0` when `n k s = 0`). -/
def powWeight (α : ℝ) (n : LineKind → Bool → ℕ) (k : LineKind) (s : Bool) : ℝ :=
  if n k s = 0 then 0 else α ^ n k s

private theorem long_dir_notMem_directions (b : CheckBasis) :
    LineKind.dir b .long ∉ directions b ∧ -LineKind.dir b .long ∉ directions b := by
  cases b <;> decide

section PatchWeighted

variable {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι]
  {P : DistProblem Con Obs ι} {G : MatchingGraph P (ℤ × ℤ × ℤ)}

/-- Every linked fault of a patch graph has positive `lineWeight` and satisfies
`lineVal (powWeight α n) e = α ^ lineWeight e`. -/
theorem IsPatchGraph.lineWeight_pos_and_powWeight (hG : IsPatchGraph b m T G)
    {n : LineKind → Bool → ℕ} (hn : ∀ k s, k ≠ .long → 0 < n k s)
    (hlong : (∀ s, 0 < n .long s) ∨ ∀ μ u v, G.lab μ = some s(u, v) → v - u ∈ directions b)
    (α : ℝ) {μ : ι} {e : Sym2 (ℤ × ℤ × ℤ)} (hμ : G.lab μ = some e) :
    0 < lineWeight b m n e ∧ lineVal b m (powWeight α n) e = α ^ lineWeight b m n e := by
  induction e with
  | _ u v =>
    have hdir := hG.dir μ u v hμ
    obtain ⟨k, hk⟩ : ∃ k, v - u = LineKind.dir b k ∨ v - u = -LineKind.dir b k := by
      rcases mem_union.1 hdir with h | h <;> obtain ⟨k, -, hk⟩ := mem_image.1 h
      · exact ⟨k, Or.inl hk.symm⟩
      · exact ⟨k, Or.inr hk.symm⟩
    have hu := hG.box μ s(u, v) hμ u (Sym2.mem_mk_left u v)
    have hv := hG.box μ s(u, v) hμ v (Sym2.mem_mk_right u v)
    have hcond : (0 ≤ u.2.2 ∧ u.2.2 ≤ m) ∧ 0 ≤ u.2.2 + (v - u).2.2 ∧ u.2.2 + (v - u).2.2 ≤ m := by
      simpa using ⟨hu.2, hv.2⟩
    have h1 := lineWeight_add (b := b) (m := m) n u hk
    have h2 := lineVal_add (b := b) (m := m) (powWeight α n) u hk
    rw [add_sub_cancel, ite_eq_left hcond] at h1 h2
    have hpos : 0 < n k (decide ((v - u).2.2 = 0 ∧ (u.2.2 = 0 ∨ u.2.2 = m))) := by
      by_cases hkl : k = .long
      · subst hkl
        rcases hlong with hl | hno
        · exact hl _
        · have hmem := hno μ u v hμ
          have hnot := long_dir_notMem_directions b
          rcases hk with h | h <;> rw [h] at hmem
          · exact absurd hmem hnot.1
          · exact absurd hmem hnot.2
      · exact hn k _ hkl
    rw [h1, h2, powWeight, ite_eq_right hpos.ne']
    exact ⟨hpos, rfl⟩

/-- Concrete weighted Edmonds blossom decoder on any patch graph with integer kind weights `n`. -/
noncomputable def IsPatchGraph.weightedBlossomDecoder (hG : IsPatchGraph b m T G)
    (n : LineKind → Bool → ℕ) (hn : ∀ k s, k ≠ .long → 0 < n k s)
    (hlong : (∀ s, 0 < n .long s) ∨ ∀ μ u v, G.lab μ = some s(u, v) → v - u ∈ directions b) :
    Decoder P :=
  G.weightedBlossomDecoder (fun μ => (G.lab μ).elim 1 (lineWeight b m n)) fun μ h => by
    cases hμ : G.lab μ with
    | none => simp [hμ] at h
    | some e => exact (hG.lineWeight_pos_and_powWeight hn hlong 0 hμ).1

theorem IsPatchGraph.isMinCost_weightedBlossomDecoder (hG : IsPatchGraph b m T G)
    (hpos : Function.Injective G.pos) {n : LineKind → Bool → ℕ} (hn : ∀ k s, k ≠ .long → 0 < n k s)
    (hlong : (∀ s, 0 < n .long s) ∨ ∀ μ u v, G.lab μ = some s(u, v) → v - u ∈ directions b)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (hG.weightedBlossomDecoder n hn hlong).IsMinCost
      (G.linkCost (lineVal b m (powWeight α n))) := by
  refine G.isMinCost_linkCost_weightedBlossomDecoder hpos _ hα0 hα1 fun μ e hμ => ?_
  simpa [hμ] using (hG.lineWeight_pos_and_powWeight hn hlong α hμ).2

end PatchWeighted

/-! ### Printed eight-step (`1/960`) and six-step (`1/740`) weighted Edmonds blossom thresholds -/

/-- Integer edge weights (`12`–`17`, base `4 / 5`) for Fowler's printed eight-step circuit
(`1206.0800v2`, Fig. 2). -/
def eightStepExp (b : CheckBasis) : LineKind → Bool → ℕ
  | .h, _ => match b with | .Z => 12 | .X => 13
  | .v, _ => match b with | .Z => 13 | .X => 12
  | .s, _ => 12
  | .hs, _ => match b with | .Z => 17 | .X => 15
  | .vs, _ => match b with | .Z => 15 | .X => 17
  | .ds, _ => 17
  | .long, _ => 0

/-- Integer edge weights (`12`–`16`, base `4 / 5`) for the six-step circuit. -/
def sixStepExp (b : CheckBasis) : LineKind → Bool → ℕ
  | .h, _ => match b with | .Z => 12 | .X => 13
  | .v, _ => match b with | .Z => 13 | .X => 12
  | .s, _ => 12
  | .hs, side => match b with | .Z => 16 | .X => if side then 14 else 15
  | .vs, _ => match b with | .Z => 15 | .X => 16
  | .ds, _ => 16
  | .long, _ => 0

/-- **Weighted Edmonds' blossom decoder for Fowler's printed eight-step circuit** (`1206.0800v2`,
Fig. 2), using fixed `p`-independent integer edge weights `12`–`17`. -/
noncomputable def eightStepBlossomDecoder (b : CheckBasis) (m T : ℕ) : Decoder (problem b m T) :=
  isPatchGraph_matchingGraph.weightedBlossomDecoder (eightStepExp b)
    (fun k s hk => by
      cases k <;> cases b <;> cases s <;> first | exact absurd rfl hk | decide)
    (Or.inr fun _ _ _ => sub_mem_directions)

/-- **Weighted Edmonds' blossom decoder for the six-step circuit**, using fixed `p`-independent
integer edge weights `12`–`16`. -/
noncomputable def sixStepBlossomDecoder (b : CheckBasis) (m T : ℕ) : Decoder (problem b m T) :=
  isPatchGraph_matchingGraph.weightedBlossomDecoder (sixStepExp b)
    (fun k s hk => by
      cases k <;> cases b <;> cases s <;> first | exact absurd rfl hk | decide)
    (Or.inr fun _ _ _ => sub_mem_directions)

theorem sideRates_mono {p₁ p₂ h₁ h₂ : ℝ} (hp : p₁ ≤ p₂) (hh : h₁ ≤ h₂)
    (k : LineKind) (s : Bool) : sideRates b p₁ h₁ k s ≤ sideRates b p₂ h₂ k s := by
  cases k <;> cases b <;> cases s <;> simp only [sideRates, ite_true, ite_false,
    Bool.false_eq_true] <;> linarith

/-- **Circuit-level threshold `1 / 960 > 1.04 · 10⁻³` with weighted Edmonds' blossom decoder** on
Fowler's printed eight-step circuit (`1206.0800v2`, Fig. 2). The decoder uses fixed integer edge
weights `12`–`17` independent of `p`. -/
theorem eightStep_weightedBlossom_tvDist_memoryLaw_le {p : ℝ} (hp : 0 ≤ p) (hp0 : p ≤ 1 / 960)
    (hm : 1 ≤ m) :
    tvDist (memoryLaw p p (eightStepBlossomDecoder b m T)) (pointDistOn (some 0)) ≤
      50000 / 9 * (T + 2) * (m + 1) * (9991 / 10000) ^ (m + 1) := by
  have hdec : (eightStepBlossomDecoder b m T).IsMinCost
      ((matchingGraph b m T).linkCost (lineVal b m (powWeight (4 / 5) (eightStepExp b)))) :=
    isPatchGraph_matchingGraph.isMinCost_weightedBlossomDecoder (b := b) (m := m) (T := T)
      detPos_injective
      (fun k s hk => by cases k <;> cases b <;> cases s <;> first | exact absurd rfl hk | decide)
      (Or.inr fun _ _ _ => sub_mem_directions) (α := 4 / 5) (by norm_num) (by norm_num)
  have hfail : logicalFail p p (eightStepBlossomDecoder b m T) ≤
      5 * (T + 2) * (m + 1) * (9991 / 10000) ^ (m + 1) / (1 - 9991 / 10000) := by
    rw [logicalFail, hdec.1.failProb_eq_failProb]
    refine isPatchGraph_matchingGraph.failProb_le_of_weights'
      ((circuit b m T).isLocalStochastic_depolWeight (strength_nonneg hp hp) fun _ => by
        unfold strength; split_ifs <;> linarith)
      (sideRates_nonneg (by norm_num) (by norm_num))
      (fun k s => by cases k <;> cases b <;> cases s <;> norm_num [powWeight, eightStepExp])
      (fun k s => by cases k <;> cases b <;> cases s <;> norm_num [powWeight, eightStepExp])
      (fun k s hk => by
        cases k <;> cases b <;> cases s <;> first | exact absurd rfl hk |
          norm_num [powWeight, eightStepExp])
      (Or.inr fun _ _ _ => sub_mem_directions)
      (fun e => (rate_le_sideRates hp hp hm e).trans (mul_le_mul_of_nonneg_left
        (lineVal_mono (sideRates_mono hp0 hp0) e)
        (by unfold MatchingGraph.boundaryFactor; split_ifs <;> norm_num)))
      (by norm_num) (by norm_num)
      (fun k s => by
        cases k <;> cases b <;> cases s <;> norm_num [sideRates, powWeight, eightStepExp])
      (by cases b <;> norm_num [bulkSum, sideRates, powWeight, eightStepExp])
      (by cases b <;> norm_num [sideSum, sideRates, powWeight, eightStepExp])
      hdec
  refine ((tvDist_memoryLaw_eq hp (by linarith) hp (by linarith) _).le.trans hfail).trans_eq ?_
  norm_num
  ring

/-- **Weighted Edmonds' blossom algorithm achieves threshold `1 / 960`** on Fowler's printed
eight-step circuit (`1206.0800v2`, Fig. 2). -/
theorem tendsto_eightStep_weightedBlossom_tvDist_memoryLaw {p : ℝ} (hp : 0 ≤ p)
    (hp0 : p ≤ 1 / 960) :
    Filter.Tendsto
      (fun n => tvDist (memoryLaw p p (eightStepBlossomDecoder b (n + 1) (n + 1))) (pointDistOn
          (some 0)))
      Filter.atTop (nhds 0) := by
  refine squeeze_zero (fun _ => tvDist_nonneg _ _) (fun n => ?_)
    (tendsto_failureBound (ρ := 9991 / 10000) (by norm_num) (by norm_num))
  refine (eightStep_weightedBlossom_tvDist_memoryLaw_le hp hp0 (Nat.succ_pos n)).trans_eq ?_
  norm_num
  ring

/-- **Circuit-level threshold `1 / 740 > 1.35 · 10⁻³` with weighted Edmonds' blossom decoder** on
the six-step circuit, using fixed integer edge weights `12`–`16`. -/
theorem sixStep_weightedBlossom_tvDist_memoryLaw_le {p : ℝ} (hp : 0 ≤ p) (hp0 : p ≤ 1 / 740)
    (hm : 1 ≤ m) :
    tvDist (memoryLaw p 0 (sixStepBlossomDecoder b m T)) (pointDistOn (some 0)) ≤
      5000 * (T + 2) * (m + 1) * (999 / 1000) ^ (m + 1) := by
  have hdec : (sixStepBlossomDecoder b m T).IsMinCost
      ((matchingGraph b m T).linkCost (lineVal b m (powWeight (4 / 5) (sixStepExp b)))) :=
    isPatchGraph_matchingGraph.isMinCost_weightedBlossomDecoder (b := b) (m := m) (T := T)
      detPos_injective
      (fun k s hk => by cases k <;> cases b <;> cases s <;> first | exact absurd rfl hk | decide)
      (Or.inr fun _ _ _ => sub_mem_directions) (α := 4 / 5) (by norm_num) (by norm_num)
  have hfail : logicalFail p 0 (sixStepBlossomDecoder b m T) ≤
      5 * (T + 2) * (m + 1) * (999 / 1000) ^ (m + 1) / (1 - 999 / 1000) := by
    rw [logicalFail, hdec.1.failProb_eq_failProb]
    refine isPatchGraph_matchingGraph.failProb_le_of_weights'
      ((circuit b m T).isLocalStochastic_depolWeight (strength_nonneg hp le_rfl) fun _ => by
        unfold strength; split_ifs <;> linarith)
      (sideRates_nonneg (by norm_num) le_rfl)
      (fun k s => by cases k <;> cases b <;> cases s <;> norm_num [powWeight, sixStepExp])
      (fun k s => by cases k <;> cases b <;> cases s <;> norm_num [powWeight, sixStepExp])
      (fun k s hk => by
        cases k <;> cases b <;> cases s <;> first | exact absurd rfl hk |
          norm_num [powWeight, sixStepExp])
      (Or.inr fun _ _ _ => sub_mem_directions)
      (fun e => (rate_le_sideRates hp le_rfl hm e).trans (mul_le_mul_of_nonneg_left
        (lineVal_mono (sideRates_mono hp0 le_rfl) e)
        (by unfold MatchingGraph.boundaryFactor; split_ifs <;> norm_num)))
      (by norm_num) (by norm_num)
      (fun k s => by
        cases k <;> cases b <;> cases s <;> norm_num [sideRates, powWeight, sixStepExp])
      (by cases b <;> norm_num [bulkSum, sideRates, powWeight, sixStepExp])
      (by cases b <;> norm_num [sideSum, sideRates, powWeight, sixStepExp])
      hdec
  refine ((tvDist_memoryLaw_eq hp (by linarith) le_rfl zero_le_one _).le.trans hfail).trans_eq ?_
  norm_num
  ring

/-- **Weighted Edmonds' blossom algorithm achieves threshold `1 / 740`** on the six-step circuit. -/
theorem tendsto_sixStep_weightedBlossom_tvDist_memoryLaw {p : ℝ} (hp : 0 ≤ p)
    (hp0 : p ≤ 1 / 740) :
    Filter.Tendsto
      (fun n => tvDist (memoryLaw p 0 (sixStepBlossomDecoder b (n + 1) (n + 1))) (pointDistOn
          (some 0)))
      Filter.atTop (nhds 0) := by
  refine squeeze_zero (fun _ => tvDist_nonneg _ _) (fun n => ?_)
    (tendsto_failureBound (ρ := 999 / 1000) (by norm_num) (by norm_num))
  refine (sixStep_weightedBlossom_tvDist_memoryLaw_le hp hp0 (Nat.succ_pos n)).trans_eq ?_
  norm_num
  ring

/-! ### Repeated-measurement weighted Edmonds blossom thresholds (`1009.3686`, Fig. 1) -/

/-- Integer edge weights (`12`–`16`, base `4 / 5`) for `standardRates` at `1.66 · 10⁻³`. -/
def repeatedStandardExp (b : CheckBasis) : LineKind → Bool → ℕ
  | .h, _ => match b with | .Z => 12 | .X => 14
  | .v, _ => match b with | .Z => 14 | .X => 12
  | .s, side => if side then 12 else 13
  | .hs, side => match b with | .Z => 16 | .X => if side then 13 else 14
  | .vs, _ => match b with | .Z => 14 | .X => 16
  | .ds, _ => 16
  | .long, _ => 0

/-- **Weighted Edmonds' blossom decoder for `standardRates` (`1009.3686`, Fig. 1)**, using fixed
integer edge weights `12`–`16`. -/
noncomputable def repeatedWeightedBlossomDecoder (b : CheckBasis) (m T : ℕ) :
    Decoder (repeatedProblem b m T ∅) :=
  isPatchGraph_repeatedGraph.weightedBlossomDecoder (repeatedStandardExp b)
    (fun k s hk => by cases k <;> cases b <;> cases s <;> first | exact absurd rfl hk | decide)
    (Or.inr fun _ _ _ => sub_mem_directions_of_repeatedGraph)

theorem isAdmissible_repeatedStandardPow : IsAdmissible
    (repeatedRates b (166 / 100000) (166 / 100000) (166 / 100000) (166 / 100000) 0)
    (powWeight (4 / 5) (repeatedStandardExp b)) (2497 / 2500) := by
  obtain ⟨a, a'⟩ := max_rates (p := 166 / 100000) (by norm_num)
  refine ⟨fun k s => ?_, fun k s => ?_, fun k s hk => ?_, by norm_num, by norm_num, fun k s => ?_,
    ?_, ?_⟩
  · cases k <;> cases s <;> cases b <;> norm_num [powWeight, repeatedStandardExp]
  · cases k <;> cases s <;> cases b <;> norm_num [powWeight, repeatedStandardExp]
  · cases k <;> cases s <;> cases b <;> first | exact absurd rfl hk |
      norm_num [powWeight, repeatedStandardExp]
  · cases k <;> cases s <;> cases b <;>
      simp only [repeatedRates, powWeight, repeatedStandardExp, a, a'] <;> norm_num
  · cases b <;> simp only [bulkSum, repeatedRates, powWeight, repeatedStandardExp, a, a'] <;>
      norm_num
  · cases b <;> simp only [sideSum, repeatedRates, powWeight, repeatedStandardExp, a, a'] <;>
      norm_num

/-- **Circuit-level surface-code threshold `1.66 · 10⁻³` with weighted Edmonds' blossom decoder**
(`1009.3686`, Fig. 1, noiseless input state, fixed integer edge weights `12`–`16`). -/
theorem tvDist_repeatedLaw_weightedBlossom_le {p : ℝ} (hp : 0 ≤ p) (hp0 : p ≤ 166 / 100000)
    (hm : 1 ≤ m) :
    tvDist (repeatedLaw (standardRates p) ∅ (repeatedWeightedBlossomDecoder b m T))
        (pointDistOn (some 0)) ≤
      12500 / 3 * (T + 2) * (m + 1) * (2497 / 2500) ^ (m + 1) := by
  have hdec : IsWeightedMatching (powWeight (4 / 5) (repeatedStandardExp b))
      (repeatedWeightedBlossomDecoder b m T) :=
    isPatchGraph_repeatedGraph.isMinCost_weightedBlossomDecoder detPos_injective
      (fun k s hk => by cases k <;> cases b <;> cases s <;> first | exact absurd rfl hk | decide)
      (Or.inr fun _ _ _ => sub_mem_directions_of_repeatedGraph) (by norm_num) (by norm_num)
  refine (tvDist_repeatedLaw_le_of_isAdmissible (isValid_standardRates hp (by linarith))
    (isBounded_standardRates hp hp0) hm isAdmissible_repeatedStandardPow (Or.inr rfl)
    hdec).trans_eq ?_
  norm_num
  ring

/-- **Weighted Edmonds' blossom algorithm achieves a threshold of at least `1.66 · 10⁻³`** on
`1009.3686`, Fig. 1 (`standardRates`). -/
theorem tendsto_tvDist_repeatedLaw_weightedBlossom {p : ℝ} (hp : 0 ≤ p) (hp0 : p ≤ 166 / 100000) :
    Filter.Tendsto
      (fun n => tvDist (repeatedLaw (standardRates p) ∅
        (repeatedWeightedBlossomDecoder b (n + 1) (n + 1))) (pointDistOn (some 0)))
      Filter.atTop (nhds 0) := by
  refine squeeze_zero (fun _ => tvDist_nonneg _ _) (fun n => ?_)
    (tendsto_failureBound (ρ := 2497 / 2500) (by norm_num) (by norm_num))
  refine (tvDist_repeatedLaw_weightedBlossom_le hp hp0 (Nat.succ_pos n)).trans_eq ?_
  norm_num
  ring

/-! ### Threshold region `OpRates.InRegion` (`1.5–2.16 · 10⁻³`) with Edmonds' blossom decoder -/

/-- Integer edge weights (`52`–`68`, base `19 / 20`) covering the full `OpRates.InRegion`. -/
def repeatedRegionExp (b : CheckBasis) : LineKind → Bool → ℕ
  | .h, _ => match b with | .Z => 53 | .X => 60
  | .v, _ => match b with | .Z => 60 | .X => 53
  | .s, _ => 52
  | .hs, side => match b with | .Z => 68 | .X => if side then 60 else 63
  | .vs, _ => match b with | .Z => 63 | .X => 68
  | .ds, _ => 68
  | .long, _ => 0

/-- **Weighted Edmonds' blossom decoder for the full threshold region `OpRates.InRegion`**
(`1009.3686`, Fig. 1), using fixed integer edge weights `52`–`68`. -/
noncomputable def repeatedRegionBlossomDecoder (b : CheckBasis) (m T : ℕ) :
    Decoder (repeatedProblem b m T ∅) :=
  isPatchGraph_repeatedGraph.weightedBlossomDecoder (repeatedRegionExp b)
    (fun k s hk => by cases k <;> cases b <;> cases s <;> first | exact absurd rfl hk | decide)
    (Or.inr fun _ _ _ => sub_mem_directions_of_repeatedGraph)

theorem powWeight_nonneg {α : ℝ} (hα : 0 ≤ α) (n : LineKind → Bool → ℕ)
    (k : LineKind) (s : Bool) : 0 ≤ powWeight α n k s := by
  unfold powWeight
  split_ifs
  · exact le_rfl
  · exact pow_nonneg hα _

theorem powWeight_le_one {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (n : LineKind → Bool → ℕ)
    (k : LineKind) (s : Bool) : powWeight α n k s ≤ 1 := by
  unfold powWeight
  split_ifs
  · exact zero_le_one
  · exact pow_le_one₀ h0 h1

theorem powWeight_pos {α : ℝ} (hα : 0 < α) {n : LineKind → Bool → ℕ}
    {k : LineKind} {s : Bool} (hn : 0 < n k s) : 0 < powWeight α n k s := by
  rw [powWeight, ite_eq_right hn.ne']
  exact pow_pos hα _

private theorem regionPow_pos {k : LineKind} (hk : k ≠ .long) (s : Bool) :
    0 < powWeight (19 / 20) (repeatedRegionExp b) k s :=
  powWeight_pos (by norm_num) (by
    cases k <;> cases s <;> cases b <;> first | exact absurd rfl hk | decide)

private theorem bulkSum_regionPow_le {p i q : ℝ} (hp : 0 ≤ p) (hi : 0 ≤ i) (hq : 0 ≤ q)
    (h1 : 460 * p + 93 * i + 100 * q ≤ 1) (h2 : 438 * p + 37 * i + 184 * q ≤ 1)
    (h3 : 380 * p + 238 * q ≤ 1) :
    bulkSum (fun k s => (repeatedRates b p i q (2 * q) 0 k s /
        powWeight (19 / 20) (repeatedRegionExp b) k s +
        powWeight (19 / 20) (repeatedRegionExp b) k s) /
      (1 + (repeatedRates b p i q (2 * q) 0 k s /
        powWeight (19 / 20) (repeatedRegionExp b) k s +
        powWeight (19 / 20) (repeatedRegionExp b) k s))) ≤ 999 / 1000 := by
  have hR := repeatedRates_nonneg (b := b) (f := q) hp hi (by linarith : 0 ≤ 2 * q) le_rfl
  have t (k : LineKind) (hk : k ≠ .long) (t : ℝ) (ht : 0 < t) :=
    lineTerm_le_tangent t (hR k false) (regionPow_pos (b := b) hk false) ht
  have t3 := t .s nofun (57 / 50) (by norm_num)
  have t6 := t .ds nofun (53 / 50) (by norm_num)
  obtain ⟨A, hA, hA'⟩ := exists_max_eq (16 / 15 * p + 2 / 3 * i) q
  obtain ⟨B, hB, hB'⟩ := exists_max_eq (4 / 15 * p + 2 / 3 * i) q
  cases b
  · have t1 := t .h nofun (109 / 100) (by norm_num)
    have t2 := t .v nofun (113 / 100) (by norm_num)
    have t4 := t .hs nofun (27 / 25) (by norm_num)
    have t5 := t .vs nofun (53 / 50) (by norm_num)
    clear t hR
    simp only [bulkSum, repeatedRates, powWeight, repeatedRegionExp, hA, hB,
      Bool.false_eq_true, ite_false] at t1 t2 t3 t4 t5 t6 ⊢
    norm_num at t1 t2 t3 t4 t5 t6 ⊢
    rcases hA' with rfl | rfl <;> rcases hB' with rfl | rfl <;> linarith
  · have t1 := t .h nofun (113 / 100) (by norm_num)
    have t2 := t .v nofun (109 / 100) (by norm_num)
    have t4 := t .hs nofun (53 / 50) (by norm_num)
    have t5 := t .vs nofun (27 / 25) (by norm_num)
    clear t hR
    simp only [bulkSum, repeatedRates, powWeight, repeatedRegionExp, hA, hB,
      Bool.false_eq_true, ite_false] at t1 t2 t3 t4 t5 t6 ⊢
    norm_num at t1 t2 t3 t4 t5 t6 ⊢
    rcases hA' with rfl | rfl <;> rcases hB' with rfl | rfl <;> linarith

private theorem sideSum_regionPow_le {p i q : ℝ} (hp : 0 ≤ p) (hi : 0 ≤ i) (hq : 0 ≤ q)
    (h0 : i ≤ 6 / 5 * p) (h1 : 460 * p + 93 * i + 100 * q ≤ 1)
    (h2 : 438 * p + 37 * i + 184 * q ≤ 1) (h3 : 380 * p + 238 * q ≤ 1) :
    sideSum (fun k s => (repeatedRates b p i q (2 * q) 0 k s /
        powWeight (19 / 20) (repeatedRegionExp b) k s +
        powWeight (19 / 20) (repeatedRegionExp b) k s) /
      (1 + (repeatedRates b p i q (2 * q) 0 k s /
        powWeight (19 / 20) (repeatedRegionExp b) k s +
        powWeight (19 / 20) (repeatedRegionExp b) k s))) ≤ 999 / 1000 := by
  have hR := repeatedRates_nonneg (b := b) (f := q) hp hi (by linarith : 0 ≤ 2 * q) le_rfl
  have t (k : LineKind) (hk : k ≠ .long) (s : Bool) (t : ℝ) (ht : 0 < t) :=
    lineTerm_le_tangent t (hR k s) (regionPow_pos (b := b) hk s) ht
  have t3 := t .s nofun true (57 / 50) (by norm_num)
  have t6 := t .ds nofun false (53 / 50) (by norm_num)
  obtain ⟨A, hA, hA'⟩ := exists_max_eq (16 / 15 * p + 2 / 3 * i) q
  obtain ⟨B, hB, hB'⟩ := exists_max_eq (4 / 15 * p + 2 / 3 * i) q
  cases b
  · have t1 := t .h nofun true (109 / 100) (by norm_num)
    have t2 := t .v nofun false (113 / 100) (by norm_num)
    have t4 := t .hs nofun true (109 / 100) (by norm_num)
    have t5 := t .vs nofun false (53 / 50) (by norm_num)
    clear t hR
    simp only [sideSum, repeatedRates, powWeight, repeatedRegionExp, hA, hB,
      ite_true] at t1 t2 t3 t4 t5 t6 ⊢
    norm_num at t1 t2 t3 t4 t5 t6 ⊢
    rcases hA' with rfl | rfl <;> rcases hB' with rfl | rfl <;> linarith
  · have t1 := t .h nofun true (113 / 100) (by norm_num)
    have t2 := t .v nofun false (109 / 100) (by norm_num)
    have t4 := t .hs nofun true (53 / 50) (by norm_num)
    have t5 := t .vs nofun false (27 / 25) (by norm_num)
    clear t hR
    simp only [sideSum, repeatedRates, powWeight, repeatedRegionExp, hB,
      ite_true] at t1 t2 t3 t4 t5 t6 ⊢
    norm_num at t1 t2 t3 t4 t5 t6 ⊢
    rcases hB' with rfl | rfl <;> linarith

theorem isAdmissible_regionPow {p i q : ℝ} (hp : 0 ≤ p) (hi : 0 ≤ i) (hq : 0 ≤ q)
    (h0 : i ≤ 6 / 5 * p) (h1 : 460 * p + 93 * i + 100 * q ≤ 1)
    (h2 : 438 * p + 37 * i + 184 * q ≤ 1) (h3 : 380 * p + 238 * q ≤ 1) :
    IsAdmissible (repeatedRates b p i q (2 * q) 0)
      (powWeight (19 / 20) (repeatedRegionExp b)) (999 / 1000) := by
  refine ⟨powWeight_nonneg (by norm_num) _, powWeight_le_one (by norm_num) (by norm_num) _,
    fun k s hk => regionPow_pos hk s, by norm_num, by norm_num, fun k s => ?_,
    bulkSum_regionPow_le hp hi hq h1 h2 h3, sideSum_regionPow_le hp hi hq h0 h1 h2 h3⟩
  · obtain ⟨A, hA, hA'⟩ := exists_max_eq (16 / 15 * p + 2 / 3 * i) q
    obtain ⟨B, hB, hB'⟩ := exists_max_eq (4 / 15 * p + 2 / 3 * i) q
    have hA1 : A ≤ 1 / 200 := by rcases hA' with rfl | rfl <;> linarith
    have hB1 : B ≤ 1 / 200 := by rcases hB' with rfl | rfl <;> linarith
    cases k <;> cases s <;> cases b <;>
      simp only [repeatedRates, powWeight, repeatedRegionExp, hA, hB,
        ite_true, ite_false, Bool.false_eq_true] <;>
      norm_num <;> linarith

/-- **The entire threshold region `OpRates.InRegion` with weighted Edmonds' blossom decoder**
(`1009.3686`, Fig. 1): covers `1.5 · 10⁻³` (standard), `1.7 · 10⁻³` (balanced), and
`2.16 · 10⁻³` (ion-trap) directly with `Blossom.algorithm_correct` and no decoder-existence
assumption. -/
theorem OpRates.InRegion.tvDist_repeatedLaw_blossom_le {e : OpRates} {p i q : ℝ}
    (h : e.InRegion p i q) (he : e.IsValid) (hm : 1 ≤ m) :
    tvDist (repeatedLaw e ∅ (repeatedRegionBlossomDecoder b m T)) (pointDistOn (some 0)) ≤
      5000 * (T + 2) * (m + 1) * (999 / 1000) ^ (m + 1) := by
  have hdec : IsWeightedMatching (powWeight (19 / 20) (repeatedRegionExp b))
      (repeatedRegionBlossomDecoder b m T) :=
    isPatchGraph_repeatedGraph.isMinCost_weightedBlossomDecoder detPos_injective
      (fun k s hk => by cases k <;> cases b <;> cases s <;> first | exact absurd rfl hk | decide)
      (Or.inr fun _ _ _ => sub_mem_directions_of_repeatedGraph) (by norm_num) (by norm_num)
  refine (tvDist_repeatedLaw_le_of_isAdmissible he h.isBounded hm (isAdmissible_regionPow
    (he.gate_nonneg.trans h.gate_le) (he.idle_nonneg.trans h.idle_le)
    (he.project_nonneg.trans h.project_le) h.idle_le_gate h.side₁ h.side₂ h.side₃) (Or.inr rfl)
    hdec).trans_eq ?_
  norm_num
  ring

/-- **Weighted Edmonds' blossom algorithm converges to the noiseless output throughout
`OpRates.InRegion`**. -/
theorem OpRates.InRegion.tendsto_tvDist_repeatedLaw_blossom {e : OpRates} {p i q : ℝ}
    (h : e.InRegion p i q) (he : e.IsValid) :
    Filter.Tendsto
      (fun n => tvDist (repeatedLaw e ∅ (repeatedRegionBlossomDecoder b (n + 1) (n + 1)))
        (pointDistOn (some 0)))
      Filter.atTop (nhds 0) := by
  refine squeeze_zero (fun _ => tvDist_nonneg _ _) (fun n => ?_)
    (tendsto_failureBound (ρ := 999 / 1000) (by norm_num) (by norm_num))
  refine (h.tvDist_repeatedLaw_blossom_le he (Nat.succ_pos n)).trans_eq ?_
  norm_num
  ring

/-! ### Arbitrary wrong-report splits (`1.1 × 10⁻³`) with Edmonds' blossom decoder -/

/-- Integer edge weights (`13`–`17`, base `4 / 5`) including two-round `.long` edges for wrong
reports at `1.1 · 10⁻³`. -/
def repeatedMisreportExp (b : CheckBasis) : LineKind → Bool → ℕ
  | .h, _ => match b with | .Z => 13 | .X => 15
  | .v, _ => match b with | .Z => 15 | .X => 13
  | .s, _ => 13
  | .hs, side => match b with | .Z => 17 | .X => if side then 14 else 15
  | .vs, _ => match b with | .Z => 15 | .X => 17
  | .ds, _ => 17
  | .long, _ => 15

/-- **Weighted Edmonds' blossom decoder with wrong reports** (`1009.3686`, Fig. 1, any set `S` of
wrong-report locations), using fixed integer edge weights `13`–`17`. -/
noncomputable def repeatedMisreportBlossomDecoder (b : CheckBasis) (m T : ℕ)
    (S : Finset (RepeatedReport b m T)) : Decoder (repeatedProblem b m T S) :=
  isPatchGraph_repeatedGraph.weightedBlossomDecoder (repeatedMisreportExp b)
    (fun k s _ => by cases k <;> cases b <;> cases s <;> decide)
    (Or.inl fun s => by cases b <;> cases s <;> decide)

theorem isAdmissible_misreportPow : IsAdmissible
    (repeatedRates b (11 / 10000) (11 / 10000) (11 / 10000) (22 / 10000) (11 / 10000))
    (powWeight (4 / 5) (repeatedMisreportExp b)) (493 / 500) := by
  obtain ⟨a, a'⟩ := max_rates (p := 11 / 10000) (by norm_num)
  refine ⟨fun k s => ?_, fun k s => ?_, fun k s _ => ?_, by norm_num, by norm_num, fun k s => ?_,
    ?_, ?_⟩
  · cases k <;> cases s <;> cases b <;> norm_num [powWeight, repeatedMisreportExp]
  · cases k <;> cases s <;> cases b <;> norm_num [powWeight, repeatedMisreportExp]
  · cases k <;> cases s <;> cases b <;> norm_num [powWeight, repeatedMisreportExp]
  · cases k <;> cases s <;> cases b <;>
      simp only [repeatedRates, powWeight, repeatedMisreportExp, a, a'] <;> norm_num
  · cases b <;> simp only [bulkSum, repeatedRates, powWeight, repeatedMisreportExp, a, a'] <;>
      norm_num
  · cases b <;> simp only [sideSum, repeatedRates, powWeight, repeatedMisreportExp, a, a'] <;>
      norm_num

/-- **Wrong reports at `1.1 · 10⁻³` with weighted Edmonds' blossom decoder** (`1009.3686`, Fig. 1):
for any division `S` of measurement failures into wrong projections and wrong reports, the output
decoded by `repeatedMisreportBlossomDecoder` is within
`(2500 / 7) (T + 2) (m + 1) (493 / 500) ^ (m + 1)` of its noiseless value. -/
theorem tvDist_repeatedLaw_misreportBlossom_le {e : OpRates}
    {S : Finset (RepeatedReport b m T)}
    (hg : e.gate ≤ 11 / 10000) (hi : e.idle ≤ 11 / 10000)
    (hM : e.project + e.misread ≤ 11 / 10000) (hP : e.prep ≤ 11 / 10000) (he : e.IsValid)
    (hm : 1 ≤ m) :
    tvDist (repeatedLaw e S (repeatedMisreportBlossomDecoder b m T S)) (pointDistOn (some 0)) ≤
      2500 / 7 * (T + 2) * (m + 1) * (493 / 500) ^ (m + 1) := by
  have hdec : IsWeightedMatching (powWeight (4 / 5) (repeatedMisreportExp b))
      (repeatedMisreportBlossomDecoder b m T S) :=
    isPatchGraph_repeatedGraph.isMinCost_weightedBlossomDecoder detPos_injective
      (fun k s _ => by cases k <;> cases b <;> cases s <;> decide)
      (Or.inl fun s => by cases b <;> cases s <;> decide) (by norm_num) (by norm_num)
  refine (tvDist_repeatedLaw_le_of_isAdmissible he ⟨hg, hi, hM, hP, by linarith,
    by linarith [he.project_nonneg], by norm_num⟩ hm
    isAdmissible_misreportPow
    (Or.inl fun _ => by cases b <;> norm_num [powWeight, repeatedMisreportExp]) hdec).trans_eq ?_
  norm_num
  ring

/-- **Weighted Edmonds' blossom algorithm achieves threshold `1.1 · 10⁻³` under arbitrary wrong
reports**. -/
theorem tendsto_tvDist_repeatedLaw_misreportBlossom {e : OpRates}
    (hg : e.gate ≤ 11 / 10000) (hi : e.idle ≤ 11 / 10000)
    (hM : e.project + e.misread ≤ 11 / 10000) (hP : e.prep ≤ 11 / 10000) (he : e.IsValid)
    (S : ∀ n, Finset (RepeatedReport b (n + 1) (n + 1))) :
  Filter.Tendsto
    (fun n => tvDist
      (repeatedLaw e (S n) (repeatedMisreportBlossomDecoder b (n + 1) (n + 1) (S n)))
      (pointDistOn (some 0)))
    Filter.atTop (nhds 0) := by
  refine squeeze_zero (fun _ => tvDist_nonneg _ _) (fun n => ?_)
    (tendsto_failureBound (ρ := 493 / 500) (by norm_num) (by norm_num))
  refine (tvDist_repeatedLaw_misreportBlossom_le hg hi hM hP he (Nat.succ_pos n)).trans_eq ?_
  norm_num
  ring

end FowlerCircuit
