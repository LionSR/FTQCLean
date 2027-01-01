/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.ToricCircuit.ReadoutDetectors
import FTQCLean.FT.Counting.ToricCircuit.MatchingThreshold

/-!
# Locality of charged destructive readout

At a terminal detector four additional physical data reads can contribute.
A read flip touches at most two detectors, even on the size-two torus.
The extraction-slot geometry retains the three-port and sixty-slot bounds.
-/

namespace Toric.Extraction.Destructive

open DetectorCover DetectorGraph Finset

variable {L T : ℕ}

private def readPorts (s : Sector) (e : Edge L) : Finset (Detector L T) :=
  univ.filter fun v => v.1 = Fin.last T ∧ s.checkBoundary (Pi.single e 1) v.2 ≠ 0

private def coord (s : Sector) : Equiv.Perm (Site L) :=
  match s with | .x => Equiv.prodComm _ _ | .z => Equiv.refl _

private def dualEdge (s : Sector) (e : Edge L) : Edge L :=
  match s with
  | .x => (hgpSwapEquiv (Fin L) (Fin L) (Fin L) (Fin L)).symm e
  | .z => e

private theorem boundary_at (s : Sector) (e : Edge L) (u : Site L) :
    s.checkBoundary (Pi.single e 1) u =
      boundary (Pi.single (dualEdge s e) 1) (coord s u) := by
  cases s with
  | z => rfl
  | x =>
    change boundary (dualChain _) u.swap = _
    have h : dualChain (Pi.single e 1) = Pi.single (dualEdge .x e) 1 := by
      funext j
      simp [dualChain,dualEdge,Pi.single_apply,Equiv.eq_symm_apply]
    rw [h]
    rfl

private theorem readPorts_le (s : Sector) (e : Edge L) :
    (readPorts (T := T) s e).card ≤ 2 := by
  let p := edgeEnds (dualEdge s e)
  let loc (u : Site L) : Detector L T := (Fin.last T,(coord s).symm u)
  apply le_trans (card_le_card (t := {loc p.1,loc p.2}) ?_) (card_le_two ..)
  rintro ⟨k,u⟩ hv
  obtain ⟨rfl,nz⟩ := (mem_filter.mp hv).2
  rw [boundary_at,boundary_single_edge] at nz
  by_cases h : coord s u = p.1
  · simp [loc,← h]
  · have h₂ : coord s u = p.2 := by
      by_contra ne
      exact nz (by simp [pairSyndrome,h,ne,p] at *)
    simp [loc,← h₂]

private def readsAt (s : Sector) (u : Site L) : List (Edge L) :=
  match s with
  | .z => [.inl u,.inl (finRotate L u.1,u.2),.inr u,.inr (u.1,(finRotate L).symm u.2)]
  | .x => [.inl u,.inl (u.1,finRotate L u.2),.inr u,.inr ((finRotate L).symm u.1,u.2)]

private theorem source_read (s : Sector) (e : Edge L) (v : Detector L T)
    (hv : v ∈ readPorts s e) : e ∈ readsAt s v.2 := by
  have nz := (mem_filter.mp hv).2.2
  rcases v with ⟨k,i,j⟩
  by_contra no
  cases s <;> simp [readsAt] at no
  · apply nz
    change plaquetteBoundary _ (i,j) = 0
    simp [plaquetteBoundary_apply,no, Ne.symm]
  · apply nz
    change boundary _ (i,j) = 0
    simp [boundary,no,Ne.symm]

noncomputable def ports (s : Sector) (hL : 2 ≤ L) :
    Location L T → Finset (Detector L T)
  | .inl i => activeVertices hL (sectorLocation s i)
  | .inr e => readPorts s e

def overlap (s : Sector) (hL : 2 ≤ L) (T : ℕ) : SimpleGraph (Location L T) where
  Adj i j := i ≠ j ∧ ∃ v, v ∈ ports s hL i ∧ v ∈ ports s hL j
  symm := ⟨fun _ _ ⟨ne,v,hi,hj⟩ => ⟨ne.symm,v,hj,hi⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable instance (s : Sector) (hL : 2 ≤ L) : DecidableRel (overlap s hL T).Adj :=
  Classical.decRel _

theorem degree_le (s : Sector) (hL : 2 ≤ L) (i : Location L T) :
    ((overlap s hL T).neighborFinset i).card ≤ 192 := by
  classical
  let sources (v : Detector L T) := univ.filter (fun j : Location L T => v ∈ ports s hL j)
  have bound (v : Detector L T) : (sources v).card ≤ 64 := by
    have left : (sources v).toLeft.card ≤ 60 := by
      have eq : (sources v).toLeft = univ.filter (fun j : ChargedLocation L T =>
          v ∈ activeVertices hL (sectorLocation s j)) := by
        ext j
        rw [mem_toLeft,mem_filter,mem_filter]
        simp [ports]
      rw [eq,← Fintype.card_subtype,← Nat.card_eq_fintype_card]
      exact touching_le s hL v
    have right : (sources v).toRight ⊆ (readsAt s v.2).toFinset := by
      intro e he
      exact List.mem_toFinset.mpr (source_read s e v ((mem_filter.mp (mem_toRight.mp he)).2))
    have hr := (card_le_card right).trans (List.toFinset_card_le _)
    have four : (readsAt s v.2).length = 4 := by cases s <;> rfl
    have eq := (sources v).card_toLeft_add_card_toRight
    omega
  have hp : (ports s hL i).card ≤ 3 := by
    cases i with
    | inl i => exact card_active_le hL _
    | inr e => exact (readPorts_le s e).trans (by decide)
  apply le_trans (card_le_card (t := (ports s hL i).biUnion sources) ?_)
    ((card_biUnion_le_card_mul _ _ 64 (fun v _ => bound v)).trans (Nat.mul_le_mul_right 64 hp))
  intro j hj
  obtain ⟨_,v,hi,hj⟩ := (SimpleGraph.mem_neighborFinset _ _ _).mp hj
  exact mem_biUnion.mpr ⟨v,hi,mem_filter.mpr ⟨mem_univ _,hj⟩⟩

theorem port_of_disagreement (s : Sector) (hL : 2 ≤ L) (A B : History L T) (i : Location L T)
    (v : Detector L T) (hit : (col s hL i (A i) + col s hL i (B i)) v ≠ 0) :
    v ∈ ports s hL i := by
  cases i with
  | inl i => exact active_of_discrepancy s hL (extraction A) (extraction B) i v hit
  | inr e =>
    change (terminal (s.checkBoundary (bitData e _)) v +
      terminal (s.checkBoundary (bitData e _)) v) ≠ 0 at hit
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    by_cases ht : v.1 = Fin.last T
    · refine ⟨ht,?_⟩
      intro hz
      apply hit
      unfold bitData terminal
      split_ifs <;> simp_all
    · simp [terminal,ht] at hit

end Toric.Extraction.Destructive
