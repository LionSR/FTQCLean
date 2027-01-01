/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.ToricCircuit.ReadoutDetectors
import FTQCLean.FT.Counting.ToricCircuit.MatchingThreshold

/-!
# Matching with a charged destructive read at each edge

At positive duration a final data idle and the following read flip have the
same sector detector column. For the unit location objective one may combine
the two labels at that idle. Conversely every ordinary matching history
embeds with no read flips. These maps establish equality of the optimum
costs while retaining the larger physical support for the noise law.
-/

namespace Toric.Extraction.Destructive

open DetectorGraph DetectorCover Finset

variable {L T : ℕ}

def embed (F : FaultAssignment L T) : History L T
  | .inl i => F i
  | .inr _ => none

private theorem record_split (s : Sector) (hL : 2 ≤ L) (A : History L T) :
    record s hL A = sectorRecord s hL (extraction A) +
      ∑ e ∈ flips A, terminal (s.checkBoundary (Pi.single e 1)) := by
  rw [record,Fintype.sum_sum_type,flips,sum_filter]
  apply congrArg₂ (· + ·) rfl
  apply sum_congr rfl
  intro e _
  change terminal (s.checkBoundary (bitData e _)) = _
  cases A (.inr e) with
  | none =>
    change terminal (s.checkBoundary (0 : Edge L → F2)) = (0 : Word L T)
    rw [map_zero]
    funext v
    simp [terminal]
  | some u => rfl

private theorem count_split (A : History L T) :
    (support A).card = occupied (extraction A) univ + (flips A).card := by
  have left : (support A).toLeft = occupiedSites (extraction A) := by
    ext i
    rw [mem_toLeft,support,occupiedSites,mem_filter,mem_filter]
    simp [extraction]
    rfl
  have right : (support A).toRight = flips A := by
    ext e
    rw [mem_toRight,support,flips,mem_filter,mem_filter]
    simp
  rw [← (support A).card_toLeft_add_card_toRight,left,right]
  rfl

private theorem embed_record (s : Sector) (hL : 2 ≤ L) (F : FaultAssignment L T) :
    record s hL (embed F) = sectorRecord s hL F := by
  simp [record_split,flips,embed]
  rfl

private theorem embed_count (F : FaultAssignment L T) :
    (support (embed F)).card = occupied F univ := by
  simp [count_split,flips,embed]
  rfl

private def lastIdle (e : Edge L) : ChargedLocation L (T + 1) := ⟨(Fin.last T,.finalIdle e),rfl⟩

private def pulse : Sector → Pauli Unit
  | .x => Pauli.X ()
  | .z => Pauli.Z ()

private theorem last_column (s : Sector) (hL : 2 ≤ L) (e : Edge L) :
    let f : LocationLabel (lastIdle (T := T) e) := ⟨.finalIdle e (pulse s),rfl⟩
    sectorColumn s hL (some f) = terminal (s.checkBoundary (Pi.single e 1)) := by
  let f : Fault L := .finalIdle e (pulse s)
  have hf : f.insert.flip = 0 := quiet_flip
  have bit : s.component (pulse s) () = 1 := by cases s <;> simp [pulse,Sector.component]
  have parity (u : Site L) : f.insert.nextDetector hL (s.measuredCheck u) =
      s.checkBoundary (Pi.single e 1) u := by
    simp only [Insertions.nextDetector,hf,add_zero,syndrome_checks]
    have out := (finalIdle_component s e (pulse s)).trans (congrArg (Pi.single e) bit)
    cases s with
    | x => exact congrFun (congrArg plaquetteBoundary out) u
    | z => exact congrFun (congrArg boundary out) u
  funext ⟨k,u⟩
  change (if k = (Fin.last T).castSucc then f.insert.flip _ else 0) +
      (if k = (Fin.last T).succ then f.insert.nextDetector hL _ else 0) = _
  simp [hf,parity,terminal]

/-- Collapse the terminal read columns into the old final-idle columns for
fitting purposes. A complete two-output label still costs one slot. -/
theorem compress (s : Sector) (hL : 2 ≤ L) (A : History L (T + 1)) :
    ∃ F : FaultAssignment L (T + 1), sectorRecord s hL F = record s hL A ∧
      occupied F univ ≤ (support A).card := by
  classical
  have addReads (S : Finset (Edge L)) :
      ∃ F : FaultAssignment L (T + 1),
        sectorRecord s hL F = sectorRecord s hL (extraction A) +
          ∑ e ∈ S, terminal (s.checkBoundary (Pi.single e 1)) ∧
        occupied F univ ≤ occupied (extraction A) univ + S.card := by
    induction S using Finset.induction_on with
    | empty => exact ⟨extraction A,by simp,by simp⟩
    | @insert e S he ih =>
      obtain ⟨F,hF,cost⟩ := ih
      let i := lastIdle (T := T) e
      let f : LocationLabel i := ⟨.finalIdle e (pulse s),rfl⟩
      let G : FaultAssignment L (T + 1) := Function.update F i (labelProduct (F i) (some f))
      have eq : sectorRecord s hL G = sectorRecord s hL F + sectorColumn s hL (some f) := by
        have one : ∑ j : ChargedLocation L (T + 1),
            (if j = i then sectorColumn s hL (some f) else 0) = sectorColumn s hL (some f) := by
          simp
        rw [← one,sectorRecord,sectorRecord,← sum_add_distrib]
        apply sum_congr rfl
        intro j _
        by_cases h : j = i
        · subst j
          simp [G,sectorColumn_product]
        · simp [G,h]
      have sub : occupiedSites G ⊆ insert i (occupiedSites F) := by
        intro j hj
        by_cases h : j = i
        · simp [h]
        · exact mem_insert_of_mem (by simpa [occupiedSites,G,Function.update_of_ne h] using hj)
      have size := (card_le_card sub).trans (card_insert_le ..)
      change occupied G univ ≤ occupied F univ + 1 at size
      refine ⟨G,?_,?_⟩
      · rw [eq,hF,sum_insert he]
        have last : sectorColumn s hL (some f) = terminal (s.checkBoundary (Pi.single e 1)) :=
          last_column s hL e
        rw [last]
        abel
      · rw [card_insert_of_notMem he]
        omega
  simpa only [record_split,count_split] using addReads (flips A)

/-- For positive duration, the sector matching of the physical four-layer
graph attains the minimum on all destructive histories fitting the data.
A zero-round destructive experiment uses the direct extended minimum. -/
theorem exists_matching (s : Sector) (hL : 2 ≤ L) (A : History L (T + 1)) :
    ∃ (B : FaultAssignment L (T + 1)) (ps : List (RoutedPair hL (fun _ => 1))),
      record s hL (embed B) = record s hL A ∧ Perfect ps (record s hL A) ∧
      ((support (embed B)).card : ℝ) = EndpointPairing.cost RoutedPair.charge ps ∧
      ∀ F : History L (T + 1), record s hL F = record s hL A →
        (support (embed B)).card ≤ (support F).card := by
  obtain ⟨G,hG,_⟩ := compress s hL A
  obtain ⟨B,ps,hb,hp,hc,least⟩ := exists_sector_matching s hL G
  refine ⟨B,ps,(embed_record ..).trans (hb.trans hG),hG ▸ hp,embed_count B ▸ hc,?_⟩
  intro F hF
  obtain ⟨Q,hQ,cQ⟩ := compress s hL F
  rw [embed_count]
  exact (least Q (hQ.trans (hF.trans (hb.trans hG).symm))).trans cQ

end Toric.Extraction.Destructive
