/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Matching.EndpointPairing
import FTQCLean.Codes.Quantum.Toric.PairDecoding
import Mathlib.Data.List.Nodup

/-!
# Matching all primal defects of a toric Z error

Each occupied edge starts as a pair of adjacent endpoints. Two occurrences of a common
endpoint can be spliced using the triangle inequality, or removed if they form a loop.
This gives a pairing of the odd vertices whose total cost is at most the edge weight.
The executable reference solver fixes one unmatched vertex at a time and recursively tries
every possible mate. Its search grows combinatorially with the number of defects. Only
one perfect vertex syndrome is measured; all corrections and logical claims are Z type.

Gottesman, *Surviving as a Quantum Computer in a Classical World*, §17.2, pp. 335–336.
-/

namespace Toric

variable {L : ℕ}

/-- All endpoints with multiplicity, retaining the order of each pair. -/
def endpoints {α : Type*} (ps : List (α × α)) : List α :=
  ps.flatMap fun p => [p.1, p.2]

/-- Total toric distance charged for the supplied pairs. -/
def matchingCost (ps : List (Site L × Site L)) : ℕ :=
  (ps.map fun p => pairCost p.1 p.2).sum

/-- Endpoint syndrome of a list of pairs, allowing repeated occurrences. -/
def matchingSyndrome (ps : List (Site L × Site L)) : Site L → F2 :=
  (ps.map fun p => pairSyndrome p.1 p.2).sum

/-- Shorten any list of paths to a pairing of distinct odd endpoints with no greater cost.
A repeated vertex in one pair drops out. A vertex shared by two pairs joins their other ends. -/
theorem exists_nodup_pairing (hL : 2 ≤ L) (ps : List (Site L × Site L)) :
    ∃ qs, (endpoints qs).Nodup ∧ matchingSyndrome qs = matchingSyndrome ps ∧
      matchingCost qs ≤ matchingCost ps := by
  apply EndpointPairing.normalize id (fun p : Site L × Site L => pairCost p.1 p.2)
    (fun _ => Nat.zero_le _) _ _ ps
  · intro p
    exact ⟨p.swap,rfl,pairCost_comm hL _ _⟩
  · rintro ⟨x,a⟩ ⟨y,b⟩ eq
    change x = y at eq
    subst y
    exact ⟨(a,b),rfl,(pairCost_comm hL x a) ▸ pairCost_triangle hL a x b⟩

/-- The two incident vertices of a horizontal or vertical HGP qubit. -/
def edgeEnds : Edge L → Site L × Site L
  | .inl (i, j) => (((finRotate L).symm i, j), (i, j))
  | .inr (i, j) => ((i, j), (i, finRotate L j))

theorem boundary_single_edge (q : Edge L) :
    boundary (Pi.single q 1) = pairSyndrome (edgeEnds q).1 (edgeEnds q).2 := by
  rcases q with ⟨i, j⟩ | ⟨i, j⟩
  · simpa only [Axis.edge, Axis.site, Equiv.apply_symm_apply, edgeEnds, pairSyndrome] using
      boundary_edge .horizontal j ((finRotate L).symm i)
  · exact boundary_edge .vertical i j

private theorem pairs_of_edges (hL : 2 ≤ L) (S : Finset (Edge L)) :
    ∃ ps, matchingSyndrome ps = boundary (∑ q ∈ S, Pi.single q 1) ∧
      matchingCost ps ≤ S.card := by
  induction S using Finset.induction_on with
  | empty => exact ⟨[], by simp [matchingSyndrome], by simp [matchingCost]⟩
  | @insert q S hq ih =>
    obtain ⟨ps, hs, hc⟩ := ih
    refine ⟨edgeEnds q :: ps, ?_, ?_⟩
    · rw [Finset.sum_insert hq, map_add, boundary_single_edge, ← hs]
      rfl
    · have h := pairCorrection_minimal hL _ _ (boundary_single_edge q)
      rw [hammingNorm_single q one_ne_zero] at h
      change pairCost _ _ + matchingCost ps ≤ _
      rw [Finset.card_insert_of_notMem hq]
      change pairCost _ _ ≤ 1 at h
      omega

/-- Every error chain yields a pairing of exactly its defects, each occurring once,
whose total shortest-path cost is bounded by its physical Hamming weight. -/
theorem exists_pairing_of_error (hL : 2 ≤ L) (e : Edge L → F2) :
    ∃ ps, (endpoints ps).Nodup ∧ matchingSyndrome ps = boundary e ∧
      matchingCost ps ≤ hammingNorm e := by
  let S := Finset.univ.filter fun q => e q ≠ 0
  have he : ∑ q ∈ S, Pi.single q (1 : F2) = e := by
    funext q
    by_cases h : e q = 0
    · simp [S, Finset.sum_apply, Pi.single_apply, h]
    · simp [S, Finset.sum_apply, Pi.single_apply, F2.eq_one_of_ne_zero h]
  obtain ⟨initial, hs, hc⟩ := pairs_of_edges hL S
  obtain ⟨ps, hn, hsp, hcp⟩ := exists_nodup_pairing hL initial
  exact ⟨ps, hn, hsp.trans (he ▸ hs), hcp.trans hc⟩

/-- Distinct vertices at which the syndrome is nonzero, in coordinate order. -/
def defects (s : Site L → F2) : List (Site L) :=
  ((List.finRange L) ×ˢ (List.finRange L)).filter fun v => s v ≠ 0

theorem mem_defects (s : Site L → F2) (v : Site L) : v ∈ defects s ↔ s v ≠ 0 := by
  rcases v with ⟨i, j⟩
  simp [defects, List.mem_finRange]

theorem nodup_defects (s : Site L → F2) : (defects s).Nodup :=
  ((List.nodup_finRange L).product (List.nodup_finRange L)).filter _

private theorem matchingSyndrome_count (ps : List (Site L × Site L)) (v : Site L) :
    matchingSyndrome ps v = ((endpoints ps).count v : F2) :=
  EndpointPairing.syndrome_count id ps v

/-- Every measured defect belongs to exactly one pair and no other vertex is used. -/
def IsPerfectPairing (s : Site L → F2) (ps : List (Site L × Site L)) : Prop :=
  (endpoints ps).Perm (defects s)

theorem isPerfectPairing_iff (s : Site L → F2) (ps : List (Site L × Site L)) :
    IsPerfectPairing s ps ↔ (endpoints ps).Nodup ∧ matchingSyndrome ps = s := by
  constructor
  · intro h
    have hn := h.nodup_iff.mpr (nodup_defects s)
    refine ⟨hn, funext fun v => ?_⟩
    rw [matchingSyndrome_count, hn.count]
    have hv := h.mem_iff.trans (mem_defects s v)
    rcases F2.eq_zero_or_eq_one (s v) with hz | ho <;> simp [*]
  · rintro ⟨hn, hs⟩
    apply (List.perm_ext_iff_of_nodup hn (nodup_defects s)).mpr
    intro v
    rw [mem_defects, ← hs, matchingSyndrome_count, hn.count]
    by_cases h : v ∈ endpoints ps <;> simp [h]

/-- Exhaustive enumeration. Fix the first unmatched vertex and try every remaining mate.
The empty set admits one empty pairing; a singleton admits none. -/
def pairings {α : Type*} [DecidableEq α] : List α → List (List (α × α))
  | [] => [[]]
  | x :: xs => xs.flatMap fun y => (pairings (xs.erase y)).map ((x, y) :: ·)
termination_by vs => vs.length
decreasing_by simpa only [List.length_cons] using
  Nat.lt_succ_of_le (List.length_erase_le (a := y) (l := xs))

private theorem endpoints_of_mem_pairings {α : Type*} [DecidableEq α] (vs : List α)
    {ps : List (α × α)} (hp : ps ∈ pairings vs) : (endpoints ps).Perm vs := by
  cases hvs : vs with
  | nil =>
    rw [hvs] at hp
    rw [pairings, List.mem_singleton] at hp
    subst ps
    rfl
  | cons x xs =>
    rw [hvs, pairings] at hp
    obtain ⟨y, hy, hm⟩ := List.mem_flatMap.mp hp
    obtain ⟨qs, hq, rfl⟩ := List.mem_map.mp hm
    exact (((endpoints_of_mem_pairings (xs.erase y) hq).cons y).trans
      (List.perm_cons_erase hy).symm).cons x
termination_by vs.length
decreasing_by simpa only [hvs, List.length_cons] using
  Nat.lt_succ_of_le (List.length_erase_le (a := y) (l := xs))

private theorem exists_enumerated_of_perm (hL : 2 ≤ L) (vs : List (Site L))
    {ps : List (Site L × Site L)} (hp : (endpoints ps).Perm vs) :
    ∃ qs ∈ pairings vs, matchingCost qs = matchingCost ps := by
  cases hvs : vs with
  | nil =>
    rw [hvs] at hp
    cases ps with
    | nil => exact ⟨[], by simp [pairings], rfl⟩
    | cons p ps => simp [endpoints] at hp
  | cons x xs =>
    rw [hvs] at hp
    obtain ⟨⟨u,y⟩,rs,hu,hr,_,hc,_⟩ := EndpointPairing.take_endpoint id
      (fun p : Site L × Site L => pairCost p.1 p.2)
      (fun p => ⟨p.swap,rfl,pairCost_comm hL _ _⟩) (ps := ps) (x := x)
      (hp.mem_iff.mpr List.mem_cons_self)
    change u = x at hu
    subst u
    change (endpoints ps).Perm (x :: y :: endpoints rs) at hr
    change matchingCost ps = pairCost x y + matchingCost rs at hc
    have ht := (hr.symm.trans hp).cons_inv
    have hy := ht.mem_iff.mp List.mem_cons_self
    have hr' := (ht.trans (List.perm_cons_erase hy)).cons_inv
    obtain ⟨qs, hq, heq⟩ := exists_enumerated_of_perm hL (xs.erase y) hr'
    refine ⟨(x, y) :: qs, ?_, ?_⟩
    · rw [pairings]
      exact List.mem_flatMap.mpr ⟨y, hy, List.mem_map.mpr ⟨qs, hq, rfl⟩⟩
    · change pairCost x y + matchingCost qs = _
      rw [heq, hc]
termination_by vs.length
decreasing_by simpa only [hvs, List.length_cons] using
  Nat.lt_succ_of_le (List.length_erase_le (a := y) (l := xs))

/-- A perfect pairing of least total toric distance among all perfect pairings. -/
def IsMinimumPairing (s : Site L → F2) (ps : List (Site L × Site L)) : Prop :=
  IsPerfectPairing s ps ∧ ∀ qs, IsPerfectPairing s qs → matchingCost ps ≤ matchingCost qs

/-- An executable reference solver by exhaustive pairing enumeration; ties follow list order. -/
def minimumMatching (s : Site L → F2) : Option (List (Site L × Site L)) :=
  (pairings (defects s)).minOn? matchingCost

theorem minimumMatching_spec (hL : 2 ≤ L) {s : Site L → F2} {ps : List (Site L × Site L)}
    (h : minimumMatching s = some ps) : IsMinimumPairing s ps := by
  refine ⟨endpoints_of_mem_pairings _ (List.minOn?_mem h), ?_⟩
  intro qs hq
  obtain ⟨rs, hr, heq⟩ := exists_enumerated_of_perm hL _ hq
  rw [← heq, ← List.minOn_eq_of_minOn?_eq_some h]
  exact List.apply_minOn_le_of_mem hr

/-- The solver accepts exactly the even syndromes. -/
theorem minimumMatching_isSome_iff (hL : 2 ≤ L) (s : Site L → F2) :
    (minimumMatching s).isSome ↔ ∑ v, s v = 0 := by
  have : NeZero L := ⟨by omega⟩
  rw [← exists_boundary_iff]
  constructor
  · intro h
    obtain ⟨ps, hp⟩ := Option.isSome_iff_exists.mp h
    exact ⟨correctionOfPairs ps, (boundary_correctionOfPairs ps).trans
      ((isPerfectPairing_iff _ _).mp (minimumMatching_spec hL hp).1).2⟩
  · rintro ⟨e, rfl⟩
    obtain ⟨ps, hn, hs, _⟩ := exists_pairing_of_error hL e
    obtain ⟨qs, hq, _⟩ := exists_enumerated_of_perm hL _ ((isPerfectPairing_iff _ _).mpr ⟨hn, hs⟩)
    exact List.isSome_minOn?_of_mem hq

/-- For every optimal pairing, the routed correction has the requested syndrome and
minimum weight among all physical chains having that syndrome. -/
theorem correctionOfPairs_minimum (hL : 2 ≤ L) {s : Site L → F2} {ps : List (Site L × Site L)}
    (hp : IsMinimumPairing s ps) : boundary (correctionOfPairs ps) = s ∧
      ∀ e, boundary e = s → matchingCost ps ≤ hammingNorm e := by
  refine ⟨(boundary_correctionOfPairs ps).trans ((isPerfectPairing_iff _ _).mp hp.1).2, ?_⟩
  intro e he
  obtain ⟨qs, hn, hs, hc⟩ := exists_pairing_of_error hL e
  exact (hp.2 qs ((isPerfectPairing_iff _ _).mpr ⟨hn, hs.trans he⟩)).trans hc

/-- Routing an optimal matching attains its cost exactly, even if shortest paths have ties. -/
theorem weight_eq_matchingCost (hL : 2 ≤ L) {s : Site L → F2} {ps : List (Site L × Site L)}
    (hp : IsMinimumPairing s ps) : hammingNorm (correctionOfPairs ps) = matchingCost ps := by
  obtain ⟨hs, hmin⟩ := correctionOfPairs_minimum hL hp
  exact le_antisymm (hammingNorm_correctionOfPairs_le _) (hmin _ hs)

/-- Decode one perfect vertex syndrome, reporting failure on impossible measurements. -/
def decodeMatching (s : Site L → F2) : Option (Edge L → F2) :=
  (minimumMatching s).map correctionOfPairs

/-- An odd vertex syndrome has no physical correction and the decoder reports this. -/
theorem decodeMatching_eq_none_iff (hL : 2 ≤ L) (s : Site L → F2) :
    decodeMatching s = none ↔ ∑ v, s v ≠ 0 := by
  simpa [decodeMatching] using not_congr (minimumMatching_isSome_iff hL s)

/-- On an even syndrome, the exhaustive decoder returns a syndrome-consistent chain of
globally minimum physical Hamming weight. -/
theorem decodeMatching_even (hL : 2 ≤ L) {s : Site L → F2} (hs : ∑ v, s v = 0) :
    ∃ c, decodeMatching s = some c ∧ boundary c = s ∧
      ∀ e, boundary e = s → hammingNorm c ≤ hammingNorm e := by
  obtain ⟨ps, hp⟩ := Option.isSome_iff_exists.mp ((minimumMatching_isSome_iff hL s).mpr hs)
  have hm := minimumMatching_spec hL hp
  obtain ⟨hb, hw⟩ := correctionOfPairs_minimum hL hm
  exact ⟨_, by simp [decodeMatching, hp], hb, (weight_eq_matchingCost hL hm).symm ▸ hw⟩

/-- Every Z error strictly below half the toric distance is recovered up to a Z stabilizer
from its one perfect syndrome, for any number of observed defects. -/
theorem decodeMatching_corrects (hL : 2 ≤ L) (e : Edge L → F2) (hw : 2 * hammingNorm e < L) :
    ∃ c, decodeMatching (boundary e) = some c ∧ e + c ∈ (toricCode L hL).C_Z := by
  obtain ⟨c, hc, hs, hmin⟩ := decodeMatching_even hL (sum_boundary e)
  exact ⟨c, hc, corrects_of_weight_le hL hs (hmin e rfl) hw⟩

end Toric
