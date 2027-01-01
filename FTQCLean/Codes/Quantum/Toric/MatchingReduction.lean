/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Matching.Blossom.EdmondsMatching
import FTQCLean.Codes.Quantum.Toric.Matching

/-!
# The toric decoder's minimum pairing is a maximum-weight matching

§17.2.1 reduces minimum-weight decoding of the toric code to a maximum-weight matching problem:
take the complete graph on the defects, give the edge between two defects the weight `C - d`
with `d` their toric distance and `C` larger than every distance, and look for a
maximum-weight matching. `FTQCLean.Binary.Matching.Blossom.EdmondsMatching` proves the reduction for
an abstract complete graph (`Edmonds.isMaxWeight_complete_iff_minCost`), and
`FTQCLean.Codes.Quantum.Toric.Matching` states the decoder's optimization problem for lists of
ordered pairs of sites (`Toric.IsMinimumPairing`, with costs `Toric.pairCost`). This file
connects the two.

## Main results

* `Toric.Defect`, `Toric.defectDist`: the defects of a syndrome as a vertex type and their
  toric distance on unordered pairs.
* `Toric.isPerfectPairing_pairsOf`, `Toric.isPerfect_matchingOf`: perfect matchings of the
  complete defect graph and perfect pairings of the defects correspond, with equal costs
  (`Toric.matchingCost_pairsOf`, `Toric.weight_matchingOf`).
* `Toric.isMinimumPairing_of_isMaxWeight`: **every maximum-weight matching** of the defect
  graph with weights `C - d` gives a minimum pairing, as soon as `C` exceeds every distance.
  `Toric.isMaxWeight_of_isMinimumPairing` is the converse.
* `Toric.even_card_defect`, `Toric.exists_isMaxWeight`: an even syndrome has an even number of
  defects and the defect graph has a maximum-weight matching.
* `Toric.decode_via_maxWeight`: for an even syndrome and `C = 2 L² + 1`, routing the pairs of any
  maximum-weight matching gives a correction with the measured syndrome and minimum Hamming
  weight among all chains with that syndrome.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.2.1.
-/

namespace Toric

open Finset Edmonds

variable {L : ℕ}

/-- The defects of a syndrome. -/
abbrev Defect (s : Site L → F2) : Type := {v : Site L // s v ≠ 0}

/-- The toric distance between two defects, on unordered pairs. -/
def defectDist (hL : 2 ≤ L) (s : Site L → F2) : Sym2 (Defect s) → ℚ :=
  Sym2.lift ⟨fun a b => (pairCost a.val b.val : ℚ), fun a b => by dsimp only; rw [pairCost_comm hL]⟩

@[simp] theorem defectDist_mk (hL : 2 ≤ L) (s : Site L → F2) (a b : Defect s) :
    defectDist hL s s(a, b) = pairCost a.val b.val := rfl

/-- The ordered pairs of sites underlying a set of unordered pairs of defects. -/
noncomputable def pairsOf {s : Site L → F2} (M : Finset (Sym2 (Defect s))) :
    List (Site L × Site L) :=
  M.toList.map fun e => (e.out.1.val, e.out.2.val)

theorem endpoints_pairsOf {s : Site L → F2} (M : Finset (Sym2 (Defect s))) :
    endpoints (pairsOf M) = M.toList.flatMap fun e => [e.out.1.val, e.out.2.val] := by
  simp [endpoints, pairsOf, List.flatMap_map]

/-- Perfect matchings give perfect pairings. -/
theorem isPerfectPairing_pairsOf {s : Site L → F2} {M : Finset (Sym2 (Defect s))}
    (hM : IsPerfect completeEdges M) : IsPerfectPairing s (pairsOf M) := by
  have hloop := completeEdges_loopless (V := Defect s)
  have hnd : (endpoints (pairsOf M)).Nodup := by
    rw [endpoints_pairsOf, List.nodup_flatMap]
    refine ⟨fun e he => ?_, ?_⟩
    · have hne : e.out.1 ≠ e.out.2 := by
        intro h
        apply hloop e (hM.1.subset (mem_toList.mp he))
        rw [← Sym2.mk_fst_out_snd_out e, h]
        exact Sym2.mk_isDiag_iff.mpr rfl
      simpa using fun h => hne (Subtype.ext h)
    · refine (M.nodup_toList.pairwise_of_forall_ne fun e he f hf hef => ?_)
      rw [Function.onFun, List.disjoint_left]
      intro v hve hvf
      apply hef
      have hmem : ∀ g : Sym2 (Defect s), v ∈ [g.out.1.val, g.out.2.val] →
          ∃ d : Defect s, d ∈ g ∧ d.val = v := by
        intro g hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with h | h
        · exact ⟨g.out.1, Sym2.out_fst_mem g, h.symm⟩
        · exact ⟨g.out.2, Sym2.out_snd_mem g, h.symm⟩
      obtain ⟨d, hde, rfl⟩ := hmem e hve
      obtain ⟨d', hdf, hd'⟩ := hmem f hvf
      rw [Subtype.ext hd'] at hdf
      exact hM.1.disjoint e (mem_toList.mp he) f (mem_toList.mp hf) d hde hdf
  refine (List.perm_ext_iff_of_nodup hnd (nodup_defects s)).mpr fun v => ?_
  rw [mem_defects, endpoints_pairsOf, List.mem_flatMap]
  constructor
  · rintro ⟨e, -, hv⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact e.out.1.property
    · exact e.out.2.property
  · intro hv
    have hcov : (⟨v, hv⟩ : Defect s) ∈ cover M := hM.2 ▸ mem_univ _
    obtain ⟨e, he, hde⟩ := Edmonds.mem_cover.mp hcov
    refine ⟨e, mem_toList.mpr he, ?_⟩
    rw [← Sym2.mk_fst_out_snd_out e, Sym2.mem_iff] at hde
    rcases hde with h | h
    · simp [← h]
    · simp [← h]

/-- The cost of the pairing of a matching is its weight for the toric distance. -/
theorem matchingCost_pairsOf (hL : 2 ≤ L) {s : Site L → F2} (M : Finset (Sym2 (Defect s))) :
    (matchingCost (pairsOf M) : ℚ) = weight (defectDist hL s) M := by
  rw [matchingCost, pairsOf, List.map_map, weight, ← Finset.sum_map_toList, Nat.cast_list_sum,
    List.map_map]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  simp only [Function.comp_apply]
  conv_rhs => rw [← Sym2.mk_fst_out_snd_out e]
  rfl

/-- The unordered pairs of defects of a perfect pairing. -/
noncomputable def matchingOf {s : Site L → F2} (qs : List (Site L × Site L))
    (H : ∀ p ∈ qs, s p.1 ≠ 0 ∧ s p.2 ≠ 0) : Finset (Sym2 (Defect s)) :=
  (qs.pmap (fun p h => s((⟨p.1, h.1⟩ : Defect s), ⟨p.2, h.2⟩)) H).toFinset

theorem endpoints_defects {s : Site L → F2} {qs : List (Site L × Site L)}
    (h : IsPerfectPairing s qs) : ∀ p ∈ qs, s p.1 ≠ 0 ∧ s p.2 ≠ 0 := by
  intro p hp
  have hmem : ∀ v, v ∈ endpoints qs → s v ≠ 0 := fun v hv =>
    (mem_defects s v).mp (h.mem_iff.mp hv)
  exact ⟨hmem _ (List.mem_flatMap.mpr ⟨p, hp, by simp⟩),
    hmem _ (List.mem_flatMap.mpr ⟨p, hp, by simp⟩)⟩

private theorem pairwise_disjoint {s : Site L → F2} {qs : List (Site L × Site L)}
    (h : IsPerfectPairing s qs) :
    (∀ p ∈ qs, p.1 ≠ p.2) ∧ qs.Pairwise fun p q => [p.1, p.2].Disjoint [q.1, q.2] := by
  have hnd := h.nodup_iff.mpr (nodup_defects s)
  rw [endpoints, List.nodup_flatMap] at hnd
  exact ⟨fun p hp => by simpa using hnd.1 p hp, hnd.2⟩

/-- Perfect pairings give perfect matchings. -/
theorem isPerfect_matchingOf {s : Site L → F2} {qs : List (Site L × Site L)}
    (h : IsPerfectPairing s qs) :
    IsPerfect completeEdges (matchingOf qs (endpoints_defects h)) := by
  obtain ⟨hne, hpw⟩ := pairwise_disjoint h
  have hmem : ∀ {e}, e ∈ matchingOf qs (endpoints_defects h) ↔
      ∃ p, ∃ hp : p ∈ qs, e = s((⟨p.1, (endpoints_defects h p hp).1⟩ : Defect s),
        ⟨p.2, (endpoints_defects h p hp).2⟩) := by
    intro e
    simp only [matchingOf, List.mem_toFinset, List.mem_pmap]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩
  refine ⟨⟨fun e he => ?_, fun e he f hf d hde hdf => ?_⟩, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := hmem.mp he
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [Sym2.mk_isDiag_iff]
    intro heq
    exact hne p hp (congrArg Subtype.val heq)
  · obtain ⟨p, hp, rfl⟩ := hmem.mp he
    obtain ⟨q, hq, rfl⟩ := hmem.mp hf
    by_cases hpq : p = q
    · subst hpq; rfl
    · exfalso
      have : Std.Symm fun p q : Site L × Site L => [p.1, p.2].Disjoint [q.1, q.2] :=
        ⟨fun _ _ h => h.symm⟩
      have hdis := hpw.forall hp hq hpq
      have h1 : d.val ∈ [p.1, p.2] := by
        rcases Sym2.mem_iff.mp hde with rfl | rfl <;> simp
      have h2 : d.val ∈ [q.1, q.2] := by
        rcases Sym2.mem_iff.mp hdf with rfl | rfl <;> simp
      exact List.disjoint_left.mp hdis h1 h2
  · refine eq_univ_of_forall fun d => ?_
    have hd : d.val ∈ endpoints qs := h.mem_iff.mpr ((mem_defects s d.val).mpr d.property)
    obtain ⟨p, hp, hdp⟩ := List.mem_flatMap.mp hd
    refine Edmonds.mem_cover.mpr ⟨_, hmem.mpr ⟨p, hp, rfl⟩, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdp
    rcases hdp with h' | h'
    · rw [show d = ⟨p.1, (endpoints_defects h p hp).1⟩ from Subtype.ext h']
      exact Sym2.mem_mk_left _ _
    · rw [show d = ⟨p.2, (endpoints_defects h p hp).2⟩ from Subtype.ext h']
      exact Sym2.mem_mk_right _ _

/-- The matching of a perfect pairing has the cost of the pairing. -/
theorem weight_matchingOf (hL : 2 ≤ L) {s : Site L → F2} {qs : List (Site L × Site L)}
    (h : IsPerfectPairing s qs) :
    weight (defectDist hL s) (matchingOf qs (endpoints_defects h)) = matchingCost qs := by
  obtain ⟨-, hpw⟩ := pairwise_disjoint h
  have hnd : (qs.pmap (fun p h => s((⟨p.1, h.1⟩ : Defect s), ⟨p.2, h.2⟩))
      (endpoints_defects h)).Nodup := by
    refine hpw.pmap (endpoints_defects h) fun p hp q hq hdis heq => ?_
    have h1 : (⟨p.1, hp.1⟩ : Defect s) ∈ s((⟨q.1, hq.1⟩ : Defect s), ⟨q.2, hq.2⟩) :=
      heq ▸ Sym2.mem_mk_left _ _
    have h2 : p.1 ∈ [q.1, q.2] := by
      rcases Sym2.mem_iff.mp h1 with h | h <;>
        · have h' := congrArg Subtype.val h
          simp only at h'
          simp [h']
    exact List.disjoint_left.mp hdis (by simp) h2
  rw [weight, matchingOf, List.sum_toFinset _ hnd, List.map_pmap, matchingCost,
    Nat.cast_list_sum, List.map_map]
  simp only [defectDist_mk]
  rw [List.pmap_eq_map]
  rfl

/-- An even syndrome has an even number of defects. -/
theorem even_card_defect (hL : 2 ≤ L) {s : Site L → F2} (hs : ∑ v, s v = 0) :
    Even (Fintype.card (Defect s)) := by
  obtain ⟨ps, hp⟩ := Option.isSome_iff_exists.mp ((minimumMatching_isSome_iff hL s).mpr hs)
  have hperf := isPerfect_matchingOf (minimumMatching_spec hL hp).1
  have := (cover_eq_univ_iff completeEdges_loopless hperf.1).mp hperf.2
  exact ⟨_, this.symm.trans (two_mul _)⟩

/-- **The reduction of §17.2.1 for the toric decoder.** If `C` exceeds every toric distance,
every maximum-weight matching of the complete defect graph with weights `C - d` yields a
minimum pairing of the defects. -/
theorem isMinimumPairing_of_isMaxWeight (hL : 2 ≤ L) {s : Site L → F2} (hs : ∑ v, s v = 0)
    {C : ℚ} (hC : ∀ a b : Site L, (pairCost a b : ℚ) < C) {M : Finset (Sym2 (Defect s))}
    (hM : IsMaxWeight completeEdges (fun e => C - defectDist hL s e) M) :
    IsMinimumPairing s (pairsOf M) := by
  have hd : ∀ e ∈ (completeEdges : Finset (Sym2 (Defect s))), defectDist hL s e < C := by
    intro e _
    induction e using Sym2.ind with
    | mk a b => exact hC a.val b.val
  obtain ⟨hperf, hmin⟩ := (isMaxWeight_complete_iff_minCost (even_card_defect hL hs) hd M).mp hM
  refine ⟨isPerfectPairing_pairsOf hperf, fun qs hqs => ?_⟩
  have h := hmin _ (isPerfect_matchingOf hqs)
  rw [weight_matchingOf hL hqs, ← matchingCost_pairsOf hL] at h
  exact_mod_cast h

/-- Conversely, the matching of a minimum pairing is a maximum-weight matching. -/
theorem isMaxWeight_of_isMinimumPairing (hL : 2 ≤ L) {s : Site L → F2} (hs : ∑ v, s v = 0)
    {C : ℚ} (hC : ∀ a b : Site L, (pairCost a b : ℚ) < C) {ps : List (Site L × Site L)}
    (hp : IsMinimumPairing s ps) :
    IsMaxWeight completeEdges (fun e => C - defectDist hL s e)
      (matchingOf ps (endpoints_defects hp.1)) := by
  have hd : ∀ e ∈ (completeEdges : Finset (Sym2 (Defect s))), defectDist hL s e < C := by
    intro e _
    induction e using Sym2.ind with
    | mk a b => exact hC a.val b.val
  refine (isMaxWeight_complete_iff_minCost (even_card_defect hL hs) hd _).mpr
    ⟨isPerfect_matchingOf hp.1, fun N hN => ?_⟩
  rw [weight_matchingOf hL hp.1, ← matchingCost_pairsOf hL]
  exact_mod_cast hp.2 _ (isPerfectPairing_pairsOf hN)

/-- A maximum-weight matching of the defect graph exists. -/
theorem exists_isMaxWeight (s : Site L → F2) (w : Sym2 (Defect s) → ℚ) :
    ∃ M, IsMaxWeight completeEdges w M := by
  classical
  obtain ⟨M, hM, hmax⟩ := (completeEdges.powerset.filter
    (IsMatching completeEdges)).exists_max_image (weight w)
      ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, IsMatching.empty _⟩⟩
  refine ⟨M, (mem_filter.mp hM).2, fun M' hM' => hmax M' (mem_filter.mpr
    ⟨mem_powerset.mpr hM'.subset, hM'⟩)⟩

/-- Every toric distance is below `2 L² + 1`. -/
theorem pairCost_lt (a b : Site L) : (pairCost a b : ℚ) < 2 * L ^ 2 + 1 := by
  have h : pairCost a b ≤ Fintype.card (Edge L) := hammingNorm_le_card_fintype
  have hc : Fintype.card (Edge L) = 2 * L ^ 2 := by simp [Edge, Site]; ring
  have : (pairCost a b : ℚ) ≤ 2 * L ^ 2 := by exact_mod_cast hc ▸ h
  linarith

/-- **Decoding by maximum-weight matching.** For an even syndrome, route the pairs of any
maximum-weight matching of the defect graph with weights `2 L² + 1 - d`: the resulting chain
has the measured syndrome and minimum Hamming weight among all chains with that syndrome. -/
theorem decode_via_maxWeight (hL : 2 ≤ L) {s : Site L → F2} (hs : ∑ v, s v = 0)
    {M : Finset (Sym2 (Defect s))}
    (hM : IsMaxWeight completeEdges (fun e => (2 * L ^ 2 + 1 : ℚ) - defectDist hL s e) M) :
    boundary (correctionOfPairs (pairsOf M)) = s ∧
      ∀ e, boundary e = s → hammingNorm (correctionOfPairs (pairsOf M)) ≤ hammingNorm e := by
  have hp := isMinimumPairing_of_isMaxWeight hL hs pairCost_lt hM
  obtain ⟨hb, hw⟩ := correctionOfPairs_minimum hL hp
  exact ⟨hb, fun e he => (weight_eq_matchingCost hL hp).symm ▸ hw e he⟩

end Toric
