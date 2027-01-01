/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.ToricCircuit.ReadoutOverlap

/-!
# Connected witnesses for destructive logical measurement

Switching two candidate histories on a closed detector component preserves
the extended record. Every slot discrepancy costs at most one intersection
per family of cuts, including a change between two nonidentity CNOT labels.
-/

namespace Toric.Extraction.Destructive

open Finset DetectorGraph

variable {L T : ℕ}

private def delta {α : Type*} (f : (i : Location L T) → Option (Label i) → (α → F2))
    (A B : History L T) (i : Location L T) := f i (A i) + f i (B i)

private theorem cut_slot (s : Sector) (hL : 2 ≤ L) (o : Bool) (A B : History L T)
    (i : Location L T) : hammingNorm (cutWord s o (delta (data s) A B i)) ≤ 1 := by
  cases i with
  | inl i =>
    let v (h : Insertions L) := s.component h.output
    have h := labelProduct_add (extraction A i) (extraction B i) v (output_combine s)
    change labelData s (labelProduct (extraction A i) (extraction B i)) =
      labelData s (extraction A i) + labelData s (extraction B i) at h
    change hammingNorm (cutWord s o (labelData s (extraction A i) +
      labelData s (extraction B i))) ≤ 1
    rw [← h]
    cases he : labelProduct (extraction A i) (extraction B i) with
    | none => simp [labelData,fromLabel,cut_zero]
    | some f => exact f.val.cutWeight hL s o
  | inr e =>
    change hammingNorm (cutWord s o (bitData e _ + bitData e _)) ≤ 1
    unfold bitData
    split_ifs <;> simp [F2.vec_add_self,cut_zero,support_cut s o (oneEach_single e 1)]

private theorem long_of_closed (s : Sector) (hL : 2 ≤ L) (cut : Site L) (A B : History L T)
    (C : Finset (Location L T)) (hc : ∑ i ∈ C, delta (col s hL) A B i = 0)
    (bad : ∑ i ∈ C, s.logicalLabel cut (delta (data s) A B i) ≠ 0) : L ≤ C.card := by
  let e := ∑ i ∈ C, delta (data s) A B i
  have bd : s.checkBoundary e = 0 := by
    have h := congrArg timeSum hc
    change timeSum (∑ i ∈ C, delta (col s hL) A B i) = timeSum 0 at h
    simpa only [e,delta,map_sum,map_add,map_zero,timeSum_col] using h
  have primalClosed : boundary (primal s e) = 0 := by
    cases s with
    | z => exact bd
    | x => exact funext fun u => congrFun bd u.swap
  by_contra! small
  apply bad
  rw [← map_sum]
  change s.logicalLabel cut e = 0
  have limit (o : Bool) (K : Finset (Location L T)) :
      hammingNorm (cutWord s o (∑ i ∈ K, delta (data s) A B i)) ≤ K.card := by
    induction K using Finset.induction_on with
    | empty => simp [cut_zero]
    | @insert i K hi ih =>
      rw [sum_insert hi,card_insert_of_notMem hi,cut_add]
      exact (hammingNorm_add_le _ _).trans ((Nat.add_le_add (cut_slot s hL o A B i) ih).trans_eq
        (Nat.add_comm ..))
  have hz := short_closed hL s e primalClosed (fun o => lt_of_le_of_lt (limit o C) small)
  cases s with
  | x => exact (winding_eq_of_closed hL cut.swap _ primalClosed).trans hz
  | z => exact (winding_eq_of_closed hL cut _ primalClosed).trans hz

private def switchOn (C : Finset (Location L T)) (A B : History L T) : History L T :=
  fun i => if i ∈ C then A i else B i

private theorem switch_fit (s : Sector) (hL : 2 ≤ L) (A B : History L T)
    (C : Finset (Location L T)) (hc : ∑ i ∈ C, delta (col s hL) A B i = 0) :
    record s hL (switchOn C A B) = record s hL B := by
  have same : ∑ i ∈ C, col s hL i (A i) = ∑ i ∈ C, col s hL i (B i) := by
    simp only [delta,sum_add_distrib] at hc
    exact add_right_cancel (hc.trans (F2.vec_add_self _).symm)
  unfold record
  rw [← sum_add_sum_compl C,← sum_add_sum_compl C (fun i => col s hL i (B i))]
  apply congrArg₂ (· + ·)
  · exact (sum_congr rfl (fun i hi => by rw [switchOn,ite_eq_left hi])).trans same
  · exact sum_congr rfl fun i hi => by rw [switchOn,ite_eq_right (mem_compl.mp hi)]

private theorem mem_support (A : History L T) (i : Location L T) :
    i ∈ support A ↔ (A i).isSome := by rw [support,mem_filter]; simp

private theorem half (C : Finset (Location L T)) (A B : History L T)
    (ne : ∀ i ∈ C, A i ≠ B i) (le : (support B).card ≤ (support (switchOn C A B)).card) :
    C.card ≤ 2 * (C ∩ support A).card := by
  have inside : support (switchOn C A B) ∩ C = support A ∩ C := by
    ext i
    by_cases h : i ∈ C <;> simp [mem_support,switchOn,h]
  have outside : support (switchOn C A B) \ C = support B \ C := by
    ext i
    by_cases h : i ∈ C <;> simp [mem_support,switchOn,h]
  have a := card_sdiff_add_card_inter (support (switchOn C A B)) C
  rw [inside,outside,inter_comm] at a
  have b := card_sdiff_add_card_inter (support B) C
  rw [inter_comm] at b
  have sub : C ⊆ (C ∩ support A) ∪ (C ∩ support B) := by
    intro i hi
    have h := ne i hi
    cases ha : A i <;> cases hb : B i <;> simp_all [support]
  have card := (card_le_card sub).trans (card_union_le _ _)
  omega

/-- A winding discrepancy forces a connected set of at least `L` distinct
physical locations, half of them actually occupied. Isolated invisible
columns and two occupied labels at a shared slot are both allowed. -/
theorem connected_witness (s : Sector) (hL : 2 ≤ L) (cut : Site L) (A B : History L T)
    (fit : record s hL A = record s hL B)
    (minimum : ∀ F, record s hL F = record s hL B → (support B).card ≤ (support F).card)
    (bad : s.logicalLabel cut ((physical A).effective s) ≠
      s.logicalLabel cut ((physical B).effective s)) :
    ∃ C : Finset (Location L T), L ≤ C.card ∧ (overlap s hL T).IsConnectedFinset C ∧
      C.card ≤ 2 * (C ∩ support A).card := by
  classical
  let S := univ.filter fun i => A i ≠ B i
  let d := delta (col s hL) A B
  let g (i) := s.logicalLabel cut (delta (data s) A B i)
  have restrictSum {M : Type} [AddCommMonoid M] (f : Location L T → M)
      (silent : ∀ i, A i = B i → f i = 0) : ∑ i ∈ S, f i = ∑ i, f i :=
    sum_subset (subset_univ _) fun i _ hi => silent i (by simpa [S] using hi)
  have closed : ∑ i ∈ S, d i = 0 := by
    rw [restrictSum d (fun i eq => by simp [d,delta,eq,F2.vec_add_self])]
    change (∑ i, (col s hL i (A i) + col s hL i (B i))) = 0
    rw [sum_add_distrib]
    change record s hL A + record s hL B = 0
    rw [fit,F2.vec_add_self]
  have shift : ∑ i ∈ S, g i ≠ 0 := by
    have cancel (x : F2 × F2) : x + x = 0 := Prod.ext (F2.add_self _) (F2.add_self _)
    rw [restrictSum g (fun i eq => by
      change s.logicalLabel cut (data s i (A i) + data s i (B i)) = 0
      rw [eq,F2.vec_add_self,map_zero])]
    simp only [g,delta,map_add,sum_add_distrib,← map_sum,← effective_eq]
    intro eq
    exact bad (add_right_cancel (eq.trans (cancel _).symm))
  obtain ⟨C,sub,conn,apart,nonzero⟩ :=
    (overlap s hL T).exists_isolated_connected_sum_ne_zero S g shift
  have hc : ∑ i ∈ C, d i = 0 := by
    funext v
    rw [Finset.sum_apply]
    by_cases hit : ∃ i ∈ C, d i v ≠ 0
    · obtain ⟨i,hi,nz⟩ := hit
      have rest : ∑ j ∈ S \ C, d j v = 0 := by
        apply sum_eq_zero
        intro j hj
        by_contra hn
        exact apart i hi j hj ⟨fun eq => (mem_sdiff.mp hj).2 (eq ▸ hi),v,
          port_of_disagreement s hL A B i v nz,port_of_disagreement s hL A B j v hn⟩
      have total := congrFun closed v
      rw [Finset.sum_apply] at total
      have split := sum_sdiff (f := fun i => d i v) sub
      rw [rest,zero_add] at split
      exact split.trans total
    · exact sum_eq_zero fun i hi => Classical.byContradiction fun hn => hit ⟨i,hi,hn⟩
  exact ⟨C,long_of_closed s hL cut A B C hc nonzero,conn,
    half C A B (fun i hi => (mem_filter.mp (sub hi)).2)
      (minimum _ (switch_fit s hL A B C hc))⟩

end Toric.Extraction.Destructive
