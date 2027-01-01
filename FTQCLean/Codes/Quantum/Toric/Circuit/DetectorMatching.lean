/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Toric.Circuit.DetectorJoins

/-!
# Matching the actual toric circuit star detectors

The metric is the cost of shortest walks on the labelled circuit graph.
Each hop uses a realizable incidence at one specific charged location.
Unreachable pairs have no walk. The proof works for positive real location
costs and does not require choosing a numerical distance for those pairs.
-/

namespace Toric.Extraction.DetectorGraph

open Finset DetectorCover

variable {L T : ℕ} {hL : 2 ≤ L} {w : ChargedLocation L T → ℝ}

/-- Existence of a finite labelled graph walk with this exact cost. -/
inductive Walk (hL : 2 ≤ L) (w : ChargedLocation L T → ℝ) : Detector L T → Detector L T → ℝ → Prop
  | stay (u) : Walk hL w u u 0
  | edge {u v} (i) (label : AtEdge hL i u v) : Walk hL w u v (w i)
  | append {u v z a b} : Walk hL w u v a → Walk hL w v z b → Walk hL w u z (a+b)

private theorem Walk.nonneg {u v a} (p : Walk hL w u v a) (hw : ∀ i, 0 ≤ w i) : 0 ≤ a := by
  induction p with
  | stay => exact le_rfl
  | edge i _ => exact hw i
  | append _ _ hp hq => exact add_nonneg hp hq

private theorem Walk.reverse {u v a} (p : Walk hL w u v a) : Walk hL w v u a := by
  induction p with
  | stay => exact .stay _
  | edge i e => exact .edge i (AtEdge.symm e)
  | append _ _ hp hq => simpa [add_comm] using hq.append hp

/-- A pair of detector endpoints with a realizable path cost. -/
structure RoutedPair (hL : 2 ≤ L) (w : ChargedLocation L T → ℝ) where
  ends : Detector L T × Detector L T
  charge : ℝ
  path : Walk hL w ends.1 ends.2 charge

/-- Each odd detector occurs exactly once among these path endpoints. -/
def Perfect (ps : List (RoutedPair hL w)) (D : Word L T) : Prop :=
  (EndpointPairing.points RoutedPair.ends ps).Nodup ∧
    EndpointPairing.syndrome RoutedPair.ends ps = D

theorem Perfect.mem_iff {ps : List (RoutedPair hL w)} {D : Word L T} (h : Perfect ps D)
    (v : Detector L T) : v ∈ EndpointPairing.points RoutedPair.ends ps ↔ D v ≠ 0 := by
  rw [← h.2, EndpointPairing.syndrome_count, h.1.count]
  by_cases hv : v ∈ EndpointPairing.points RoutedPair.ends ps <;> simp [hv]

private theorem pair_normalize (hw : ∀ i, 0 ≤ w i) (ps : List (RoutedPair hL w)) :
    ∃ qs : List (RoutedPair hL w), Perfect qs (EndpointPairing.syndrome RoutedPair.ends ps) ∧
      EndpointPairing.cost RoutedPair.charge qs ≤ EndpointPairing.cost RoutedPair.charge ps := by
  obtain ⟨qs,hn,hd,hc⟩ := EndpointPairing.normalize RoutedPair.ends RoutedPair.charge
    (fun p => p.path.nonneg hw)
    (fun p => ⟨⟨p.ends.swap,p.charge,p.path.reverse⟩,rfl,rfl⟩)
    (fun p q eq => ⟨⟨(p.ends.2,q.ends.2),_,p.path.reverse.append (eq ▸ q.path)⟩,rfl,le_rfl⟩) ps
  exact ⟨qs,⟨hn,hd⟩,hc⟩

/-- Route the odd vertices of a labelled join without increasing its cost. -/
theorem pairing_of_join (hw : ∀ i, 0 ≤ w i) (J : Selection hL T) :
    ∃ ps : List (RoutedPair hL w), Perfect ps (oddBoundary J) ∧
      EndpointPairing.cost RoutedPair.charge ps ≤ edgeCost w J := by
  classical
  let ends := @RoutedPair.ends L T hL w
  let charge := @RoutedPair.charge L T hL w
  have fibre (i : ChargedLocation L T) (S : Finset (LocalEdge hL i)) :
      ∃ ps, EndpointPairing.syndrome ends ps = ∑ e ∈ S, e.val ∧
        EndpointPairing.cost charge ps = (S.card : ℝ) * w i := by
    induction S using Finset.induction_on with
    | empty => exact ⟨[],by simp [EndpointPairing.syndrome],by simp [EndpointPairing.cost]⟩
    | @insert e S he ih =>
      obtain ⟨ps,hp,hc⟩ := ih
      obtain ⟨u,v,ne,eq⟩ := e.endpoints
      obtain ⟨f,hf⟩ := e.property.2
      let p : RoutedPair hL w := ⟨(u,v),w i,.edge i ⟨ne,f,hf.trans eq⟩⟩
      refine ⟨p :: ps,?_,?_⟩
      · change incidence u v + EndpointPairing.syndrome ends ps = _
        rw [sum_insert he,hp,eq]
      · change w i + EndpointPairing.cost charge ps = _
        rw [hc,card_insert_of_notMem he,Nat.cast_add_one,add_mul,one_mul,add_comm]
  have collect (S : Finset (ChargedLocation L T)) :
      ∃ ps, EndpointPairing.syndrome ends ps = ∑ i ∈ S, ∑ e ∈ J i, e.val ∧
        EndpointPairing.cost charge ps = ∑ i ∈ S, ((J i).card : ℝ) * w i := by
    induction S using Finset.induction_on with
    | empty => exact ⟨[],by simp [EndpointPairing.syndrome],by simp [EndpointPairing.cost]⟩
    | @insert i S hi ih =>
      obtain ⟨ps,hp,hc⟩ := ih
      obtain ⟨qs,hq,hd⟩ := fibre i (J i)
      refine ⟨qs ++ ps,?_,?_⟩
      · simpa only [EndpointPairing.syndrome, List.map_append, List.sum_append, sum_insert hi]
          using congrArg₂ (· + ·) hq hp
      · simpa only [EndpointPairing.cost, List.map_append, List.sum_append, sum_insert hi]
          using congrArg₂ (· + ·) hd hc
  obtain ⟨ps,hp,hc⟩ := collect univ
  obtain ⟨qs,hq,le⟩ := pair_normalize hw ps
  exact ⟨qs,⟨hq.1,hq.2.trans hp⟩,le.trans_eq hc⟩

private def Within (hL : 2 ≤ L) (w : ChargedLocation L T → ℝ) (D : Word L T) (c : ℝ) :=
  ∃ A : FaultAssignment L T, historyWord hL A = D ∧ historyCost w A ≤ c

private theorem within_zero : Within hL w 0 0 :=
  ⟨fun _ => none, by simp [historyWord, localWord, fromLabel], by simp [historyCost]⟩

private theorem within_edge {u v} {i : ChargedLocation L T} (e : AtEdge hL i u v) :
    Within hL w (incidence u v) (w i) := by
  classical
  obtain ⟨_,f,hf⟩ := e
  let A : FaultAssignment L T := Function.update (fun _ => none) i (some f)
  refine ⟨A,?_,?_⟩
  · unfold historyWord
    rw [Finset.sum_eq_single i] <;> simp_all [A,localWord,fromLabel,Function.update_of_ne]
  · unfold historyCost
    rw [Finset.sum_eq_single i] <;> simp_all [A,Function.update_of_ne]

private theorem within_add {D E : Word L T} {a b : ℝ} (hw : ∀ i, 0 ≤ w i)
    (p : Within hL w D a) (q : Within hL w E b) : Within hL w (D+E) (a+b) := by
  classical
  obtain ⟨A,hA,ca⟩ := p
  obtain ⟨B,hB,cb⟩ := q
  choose m hm using fun i => localWord_add hL (A i) (B i)
  let R : FaultAssignment L T := fun i => if A i = none then B i else m i
  refine ⟨R,?_,le_trans ?_ (add_le_add ca cb)⟩
  · rw [← hA, ← hB, historyWord, historyWord, historyWord, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases ha : A i = none
    · simp [R,ha,localWord,fromLabel]
    · simpa [R,ha] using hm i
  · simp only [historyCost, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    cases ha : A i with
    | none => simp [R,ha]
    | some f =>
      simp only [R,ha,reduceCtorEq,ite_false,Option.isSome_some,ite_true]
      cases (m i) <;> cases (B i) <;> simp [hw i]

private theorem Walk.within {u v a} (p : Walk hL w u v a) (hw : ∀ i, 0 ≤ w i) :
    Within hL w (incidence u v) a := by
  induction p with
  | stay => simpa [incidence,F2.vec_add_self] using (within_zero (hL := hL) (w := w))
  | edge i e => exact within_edge e
  | append _ _ hp hq =>
    simpa [incidence,add_assoc,← add_assoc (Pi.single _ 1) (Pi.single _ 1),F2.vec_add_self]
      using within_add hw hp hq

private theorem within_pairs (hw : ∀ i, 0 ≤ w i) (ps : List (RoutedPair hL w)) :
    Within hL w (EndpointPairing.syndrome RoutedPair.ends ps)
      (EndpointPairing.cost RoutedPair.charge ps) := by
  induction ps with
  | nil => exact within_zero
  | cons p ps ih => exact within_add hw (p.path.within hw) ih

/-- Lift any supplied routed perfect matching to a purely Z-sector physical
history. This also applies to a matching found by an external algorithm. -/
theorem realize_pairing (hw : ∀ i, 0 ≤ w i) {ps : List (RoutedPair hL w)} {D : Word L T}
    (pairing : Perfect ps D) : ∃ A : FaultAssignment L T, (∀ i, projectLabel (A i) = A i) ∧
      historyWord hL A = D ∧ historyCost w A ≤ EndpointPairing.cost RoutedPair.charge ps := by
  obtain ⟨A,ha,le⟩ := within_pairs hw ps
  obtain ⟨J,hj,cj⟩ := history_to_join hL w hw A
  obtain ⟨B,hz,hb,cb⟩ := join_to_history hL w hw J
  exact ⟨B,hz,hb.trans (hj.trans (ha.trans pairing.2)),cb.trans (cj.trans le)⟩

/-- An optimal physical assignment and a perfect matching by shortest labelled
walks attain the same cost. Every alternative routed perfect matching costs
at least this much, including in a graph with disconnected components. -/
theorem shortest_matching_optimum (hL : 2 ≤ L) (w : ChargedLocation L T → ℝ)
    (hw : ∀ i, 0 < w i) (D : Word L T) (attainable : ∃ A, historyWord hL A = D) :
    ∃ (A : FaultAssignment L T) (ps : List (RoutedPair hL w)),
      (∀ i, projectLabel (A i) = A i) ∧ historyWord hL A = D ∧ Perfect ps D ∧
      historyCost w A = EndpointPairing.cost RoutedPair.charge ps ∧
      (∀ B, historyWord hL B = D → historyCost w A ≤ historyCost w B) ∧
      (∀ qs : List (RoutedPair hL w), Perfect qs D →
        historyCost w A ≤ EndpointPairing.cost RoutedPair.charge qs) ∧
      ∀ p ∈ ps, ∀ c, Walk hL w p.ends.1 p.ends.2 c → p.charge ≤ c := by
  classical
  obtain ⟨A,J,hz,ha,hj,cost,hmin,_⟩ := common_minimum hL w hw D attainable
  obtain ⟨ps,hp,hle⟩ := pairing_of_join (fun i => (hw i).le) J
  rw [hj] at hp
  have optimal (qs : List (RoutedPair hL w)) (hq : Perfect qs D) :
      historyCost w A ≤ EndpointPairing.cost RoutedPair.charge qs := by
    obtain ⟨B,_,hB,le⟩ := realize_pairing (fun i => (hw i).le) hq
    exact (hmin B hB).trans le
  have eq := le_antisymm (optimal ps hp) (hle.trans_eq cost.symm)
  refine ⟨A,ps,hz,ha,hp,eq,hmin,optimal,?_⟩
  intro p hmem c walk
  obtain ⟨as,bs,rfl⟩ := List.mem_iff_append.mp hmem
  let q : RoutedPair hL w := ⟨p.ends,c,walk⟩
  have hp' : Perfect (as ++ q :: bs) D := by
    simpa [Perfect,EndpointPairing.points,EndpointPairing.syndrome,q] using hp
  have le := eq.symm.trans_le (optimal _ hp')
  simpa [EndpointPairing.cost,q] using le

end Toric.Extraction.DetectorGraph
