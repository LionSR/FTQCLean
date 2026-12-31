/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2

/-!
# Pairing odd endpoints of weighted paths

A path can be reversed without changing its cost. Two paths starting at a
shared vertex can be spliced or replaced by a path between their other ends
at no greater cost. Removing repeated endpoints under these hypotheses
applies both to toric distances and to walks in a labelled circuit graph.
-/

namespace EndpointPairing

variable {P V C : Type*} [DecidableEq V] [AddCommMonoid C]

def points (ends : P → V × V) (ps : List P) : List V :=
  ps.flatMap fun p => [(ends p).1,(ends p).2]

def mark (a b : V) : V → F2 := Pi.single a 1 + Pi.single b 1

def syndrome (ends : P → V × V) (ps : List P) : V → F2 :=
  (ps.map fun p => mark (ends p).1 (ends p).2).sum

theorem syndrome_count (ends : P → V × V) (ps : List P) (v : V) :
    syndrome ends ps v = ((points ends ps).count v : F2) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change ((Pi.single (ends p).1 1 : V → F2) v + (Pi.single (ends p).2 1 : V → F2) v) +
      syndrome ends ps v = (((ends p).1 :: (ends p).2 :: points ends ps).count v : F2)
    by_cases ha : (ends p).1 = v <;> by_cases hb : (ends p).2 = v <;>
      simp [ih, ha, hb, Ne.symm, add_comm, add_left_comm, one_add_one_eq_two]

def cost (w : P → C) (ps : List P) : C := (ps.map w).sum

/-- Remove the first endpoint and orient its path outwards. -/
theorem take_endpoint (ends : P → V × V) (w : P → C)
    (rev : ∀ p, ∃ q, ends q = (ends p).swap ∧ w q = w p)
    {ps : List P} {x : V} (hx : x ∈ points ends ps) :
    ∃ p qs, (ends p).1 = x ∧
      (points ends ps).Perm (x :: (ends p).2 :: points ends qs) ∧
      ps.length = qs.length + 1 ∧ cost w ps = w p + cost w qs ∧
      syndrome ends ps = mark x (ends p).2 + syndrome ends qs := by
  classical
  obtain ⟨p,hp,hx⟩ := List.mem_flatMap.mp hx
  let qs := ps.erase p
  have hp' := List.perm_cons_erase hp
  have perm : (points ends ps).Perm ((ends p).1 :: (ends p).2 :: points ends qs) :=
    hp'.flatMap_right fun a => [(ends a).1,(ends a).2]
  have hc : cost w ps = w p + cost w qs := (hp'.map w).sum_eq
  have hs : syndrome ends ps = mark (ends p).1 (ends p).2 + syndrome ends qs :=
    (hp'.map fun a => mark (ends a).1 (ends a).2).sum_eq
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨p,qs,rfl,perm,hp'.length_eq,hc,hs⟩
  · obtain rfl := List.mem_singleton.mp hx
    obtain ⟨q,eq,wq⟩ := rev p
    refine ⟨q,qs,by simp [eq],by simpa [eq] using perm.trans (.swap _ _ _),
      hp'.length_eq,by rwa [wq],?_⟩
    simpa [eq,mark,add_comm (Pi.single (ends p).2 1) (Pi.single (ends p).1 1)] using hs

/-- Split a collection into a perfect pairing of its odd endpoints, with
the same binary boundary and no greater total cost. -/
theorem normalize [PartialOrder C] [IsOrderedAddMonoid C] (ends : P → V × V) (w : P → C)
    (hw : ∀ p, 0 ≤ w p)
    (rev : ∀ p, ∃ q, ends q = (ends p).swap ∧ w q = w p)
    (join : ∀ p q, (ends p).1 = (ends q).1 →
      ∃ r, ends r = ((ends p).2, (ends q).2) ∧ w r ≤ w p + w q)
    (ps : List P) : ∃ qs, (points ends qs).Nodup ∧ syndrome ends qs = syndrome ends ps ∧
      cost w qs ≤ cost w ps := by
  classical
  by_cases hn : (points ends ps).Nodup
  · exact ⟨ps,hn,rfl,le_rfl⟩
  rw [List.nodup_iff_count_le_one, not_forall] at hn
  obtain ⟨x,hx⟩ := hn
  obtain ⟨p,rs,hp,perm,len,hc,hs⟩ := take_endpoint ends w rev
    (List.count_pos_iff.mp (show 0 < (points ends ps).count x by omega))
  by_cases closed : (ends p).2 = x
  · obtain ⟨qs,hq,hD,hW⟩ := normalize ends w hw rev join rs
    refine ⟨qs,hq,by simpa [hs,closed,mark,F2.vec_add_self] using hD,?_⟩
    rw [hc]
    exact hW.trans (le_add_of_nonneg_left (hw p))
  · have count := List.perm_iff_count.mp perm x
    simp only [List.count_cons_self, List.count_cons_of_ne closed] at count
    obtain ⟨q,ts,hq,_,len',hc',hs'⟩ := take_endpoint ends w rev
      (List.count_pos_iff.mp (show 0 < (points ends rs).count x by omega))
    obtain ⟨r,hr,hwr⟩ := join p q (hp.trans hq.symm)
    have shorter : (r :: ts).length < ps.length := by simp only [List.length_cons]; omega
    obtain ⟨us,hu,hD,hW⟩ := normalize ends w hw rev join (r :: ts)
    refine ⟨us,hu,hD.trans ?_,hW.trans ?_⟩
    · change mark (ends r).1 (ends r).2 + syndrome ends ts = _
      rw [hr,hs,hs']
      simp only [mark, add_left_comm (Pi.single x 1) (Pi.single (ends p).2 1), add_assoc,
        ← add_assoc (Pi.single x 1) (Pi.single x 1), F2.vec_add_self, zero_add]
    · change w r + cost w ts ≤ _
      rw [hc,hc',← add_assoc]
      exact add_le_add_left hwr _
termination_by ps.length
decreasing_by all_goals omega

/-- The mark of a pair of endpoints does not depend on their order. -/
theorem mark_comm (a b : V) : (mark a b : V → F2) = mark b a :=
  add_comm _ _

end EndpointPairing
