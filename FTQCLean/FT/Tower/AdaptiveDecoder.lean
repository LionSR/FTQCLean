/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.AdaptiveBorn

/-!
# The decoder of `FT(C)` reads the record in time order

The decoder `STower.decRecS` of the Steane simulation `FT(C)` (`STower.sft`) of a Clifford
circuit `C` tracks the Pauli frames of the data blocks location by location, and writes the
decoded outcome of a measurement `l` of `C` when it reaches the block of `l`. For a controller
that applies classically controlled gates (feed-forward), this decoder must be usable in real
time: the decoded outcome of `l` must depend only on what happened up to the block of `l`. This
file proves it.

## Main statements

* `ATower.trStepS_congr_block`: the decoder step through the block of a location `x` reads the
  records only on the sites of that block (`CSSTower.owner`), and the flags only at `x`.
* `ATower.trStepS_reg_of_ne`: the step through the block of `x` writes the decoded record at
  `x` only.
* `ATower.decRecS_causal` (**the decoder is causal**): if the program of `C` is sorted by a rank
  `rk`, the decoded outcome of `l` depends only on the Hadamard and phase flags of the locations
  of rank at most `rk l`, and on the records of the sites of their blocks.
* `ATower.pairwise_ftProg`: the program of `FT(C)` is sorted by the rank of the owners of its
  sites.
* `ATower.ftHad_congr`: the flags of the transversal gates of `FT(C)` are those of their owners.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.6, Sections 12.2 and 13.2 (decoding and classical control).
-/

open Finset

namespace ATower

open CSSTower HTower STower

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

/-! ### The decoder step reads the block of its location -/

section Congr

theorem trHalf_congr_es (t : Bool) (k : Lnk P) (h : Bool) {r r' : Site P → Bool}
    (hr : ∀ g, r (es P k h g) = r' (es P k h g)) (tr : TrSt Q L) :
    trHalf P t k h r tr = trHalf P t k h r' tr := by
  have hp : pRec (es P k h) r = pRec (es P k h) r' := funext fun _ => funext fun _ => hr _
  have hh : hRec (es P k h) r = hRec (es P k h) r' := funext fun _ => hr _
  simp only [trHalf, hp, hh]

theorem trEcs_congr_owner (o : Bool) (l : L) {r r' : Site P → Bool}
    (hr : ∀ s, owner P s = l → r s = r' s) (qs : List Q) (tr : TrSt Q L) :
    trEcs P o l r tr qs = trEcs P o l r' tr qs := by
  unfold trEcs
  refine foldl_congr_mem (fun q _ tr' => ?_) tr
  by_cases hl : BitTower.IsLink (skel P) (l, q)
  · simp only [hl, ↓reduceDIte, trEC]
    have he : ∀ h g, r (es P ⟨(l, q), hl⟩ h g) = r' (es P ⟨(l, q), hl⟩ h g) :=
      fun _ _ => hr _ rfl
    rw [trHalf_congr_es _ _ _ (he false), trHalf_congr_es _ _ _ (he true)]
  · simp only [hl, ↓reduceDIte]

theorem trGad_congr_owner (b : Bool) (l : L) {r r' : Site P → Bool}
    (hr : ∀ s, owner P s = l → r s = r' s) (tr : TrSt Q L) (op : Op Q) :
    trGad P b l r tr op = trGad P b l r' tr op := by
  have hg : ∀ g, r (gs P l g) = r' (gs P l g) := fun _ => hr _ rfl
  have hp : pRec (gs P l) r = pRec (gs P l) r' := funext fun _ => funext fun _ => hg _
  have hh : hRec (gs P l) r = hRec (gs P l) r' := funext fun _ => hg _
  cases op <;> simp only [trGad, hp, hh]

theorem trStep_congr_owner (β : L → Bool) (o : Bool) {r r' : Site P → Bool} (tr : TrSt Q L)
    (x : L × Op Q) (hr : ∀ s, owner P s = x.1 → r s = r' s) :
    trStep P β o r tr x = trStep P β o r' tr x := by
  unfold trStep
  rw [trGad_congr_owner _ _ hr, trEcs_congr_owner _ _ hr]

/-- **The decoder step through the block of `x` reads the block of `x` only**, and the flags of
`x` only. -/
theorem trStepS_congr_block {had ph had' ph' : L → Bool} (β : L → Bool) (o : Bool)
    {rX rZ rX' rZ' : Site P → Bool} (t : TrSt Q L × TrSt Q L) (x : L × Op Q)
    (hh : had x.1 = had' x.1) (hp : ph x.1 = ph' x.1)
    (hX : ∀ s, owner P s = x.1 → rX s = rX' s) (hZ : ∀ s, owner P s = x.1 → rZ s = rZ' s) :
    trStepS P had ph β o rX rZ t x = trStepS P had' ph' β o rX' rZ' t x := by
  obtain ⟨l, op⟩ := x
  simp only at hh hp hX hZ
  cases op with
  | wait q =>
    simp only [trStepS, trStepH, hh, hp, trEcs_congr_owner (r := rX) (r' := rX') o l hX,
      trEcs_congr_owner (r := rZ) (r' := rZ') (!o) l hZ,
      trStep_congr_owner (r := rX) (r' := rX') β o t.1 (l, .wait q) hX,
      trStep_congr_owner (r := rZ) (r' := rZ') (fun l => !β l) (!o) t.2 (l, .wait q) hZ]
  | _ =>
    simp only [trStepS, trStepH]
    rw [trStep_congr_owner (r := rX) (r' := rX') _ _ _ _ hX,
      trStep_congr_owner (r := rZ) (r' := rZ') _ _ _ _ hZ]

end Congr

/-! ### The decoder step writes the record of its location only -/

section Reg

theorem trHalf_reg (t : Bool) (k : Lnk P) (h : Bool) (r : Site P → Bool) (tr : TrSt Q L) :
    (trHalf P t k h r tr).reg = tr.reg := by
  unfold trHalf
  split_ifs <;> rfl

theorem trEcs_reg (o : Bool) (l : L) (r : Site P → Bool) (qs : List Q) (tr : TrSt Q L) :
    (trEcs P o l r tr qs).reg = tr.reg := by
  unfold trEcs
  induction qs generalizing tr with
  | nil => rfl
  | cons q qs ih =>
    rw [List.foldl_cons, ih]
    by_cases hl : BitTower.IsLink (skel P) (l, q)
    · simp only [hl, ↓reduceDIte, trEC, trHalf_reg]
    · simp only [hl, ↓reduceDIte]

theorem trGad_reg_of_ne (b : Bool) {l j : L} (hj : j ≠ l) (r : Site P → Bool) (tr : TrSt Q L)
    (op : Op Q) : (trGad P b l r tr op).reg j = tr.reg j := by
  cases op <;> simp only [trGad] <;> split_ifs <;> simp [Function.update_of_ne hj]

theorem trStep_reg_of_ne (β : L → Bool) (o : Bool) (r : Site P → Bool) (tr : TrSt Q L)
    (x : L × Op Q) {j : L} (hj : j ≠ x.1) : (trStep P β o r tr x).reg j = tr.reg j := by
  unfold trStep
  rw [trEcs_reg, trGad_reg_of_ne _ hj]

/-- **The decoder step through the block of `x` writes the decoded record at `x` only.** -/
theorem trStepS_reg_of_ne (had ph β : L → Bool) (o : Bool) (rX rZ : Site P → Bool)
    (t : TrSt Q L × TrSt Q L) (x : L × Op Q) {j : L} (hj : j ≠ x.1) :
    (trStepS P had ph β o rX rZ t x).1.reg j = t.1.reg j ∧
      (trStepS P had ph β o rX rZ t x).2.reg j = t.2.reg j := by
  obtain ⟨l, op⟩ := x
  cases op with
  | wait q =>
    simp only [trStepS, trStepH]
    split_ifs <;> simp [trEcs_reg, trStep_reg_of_ne _ _ _ _ _ hj]
  | _ =>
    simp only [trStepS, trStepH]
    exact ⟨trStep_reg_of_ne _ _ _ _ _ hj, trStep_reg_of_ne _ _ _ _ _ hj⟩

theorem trackS_reg_of_notMem (had ph β : L → Bool) (o : Bool) (rX rZ : Site P → Bool) {j : L} :
    ∀ (xs : List (L × Op Q)) (t : TrSt Q L × TrSt Q L), j ∉ xs.map Prod.fst →
      (trackS P had ph β o rX rZ xs t).1.reg j = t.1.reg j ∧
        (trackS P had ph β o rX rZ xs t).2.reg j = t.2.reg j
  | [], _, _ => ⟨rfl, rfl⟩
  | x :: xs, t, hj => by
    simp only [List.map_cons, List.mem_cons, not_or] at hj
    simp only [trackS, List.foldl_cons]
    have ih := trackS_reg_of_notMem had ph β o rX rZ xs (trStepS P had ph β o rX rZ t x) hj.2
    have h1 := trStepS_reg_of_ne had ph β o rX rZ t x hj.1
    exact ⟨ih.1.trans h1.1, ih.2.trans h1.2⟩

end Reg

/-! ### The decoder is causal -/

section Causal

/-- **The decoder of `FT(C)` is causal.** If the program of `C` is sorted by the rank `rk`, the
decoded outcome of `j` depends only on the Hadamard and phase flags of the locations of rank at
most `rk j`, and on the records of the sites of their blocks. -/
theorem decRecS_causal (hP : (P.map Prod.fst).Nodup) (rk : L → ℕ)
    (hs : P.Pairwise fun x y => rk x.1 ≤ rk y.1) (β : L → Bool) (o : Bool)
    {had ph had' ph' : L → Bool} {ρ ρ' : Site P → Bool} (j : L)
    (hf : ∀ l, rk l ≤ rk j → had l = had' l ∧ ph l = ph' l)
    (hr : ∀ s, rk (owner P s) ≤ rk j → ρ s = ρ' s) :
    decRecS P had ph β o ρ j = decRecS P had' ph' β o ρ' j := by
  by_cases hj : j ∈ P.map Prod.fst
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hj
    obtain ⟨A, B, hAB⟩ := List.append_of_mem hx
    -- the locations up to `x` have rank at most that of `x`
    have hA : ∀ y ∈ A ++ [x], rk y.1 ≤ rk x.1 := by
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · rw [hAB] at hs
        exact (List.pairwise_append.mp hs).2.2 y hy x List.mem_cons_self
      · rw [List.mem_singleton.mp hy]
    have hB : x.1 ∉ B.map Prod.fst := by
      rw [hAB, List.map_append, List.map_cons] at hP
      exact (List.nodup_cons.mp (List.nodup_append.mp hP).2.1).1
    have hfold' : ∀ (had ph : L → Bool) (ρ : Site P → Bool) (xs : List (L × Op Q)),
        xs = A ++ x :: B → trackS P had ph β o ρ ρ xs (⟨0, 0⟩, ⟨0, 0⟩) =
          trackS P had ph β o ρ ρ B (trackS P had ph β o ρ ρ (A ++ [x]) (⟨0, 0⟩, ⟨0, 0⟩)) := by
      intro had ph ρ xs hxs
      rw [hxs]
      simp only [trackS, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hfold := fun had ph ρ => hfold' had ph ρ P hAB
    have hpre : trackS P had ph β o ρ ρ (A ++ [x]) (⟨0, 0⟩, ⟨0, 0⟩) =
        trackS P had' ph' β o ρ' ρ' (A ++ [x]) (⟨0, 0⟩, ⟨0, 0⟩) := by
      unfold trackS
      refine foldl_congr_mem (fun y hy t => ?_) _
      have hy' := hA y hy
      refine trStepS_congr_block β o t y (hf _ hy').1 (hf _ hy').2 (fun s hs => hr s ?_)
        (fun s hs => hr s ?_) <;> rw [hs] <;> exact hy'
    unfold decRecS
    have h1 := trackS_reg_of_notMem had ph β o ρ ρ B
      (trackS P had ph β o ρ ρ (A ++ [x]) (⟨0, 0⟩, ⟨0, 0⟩)) hB
    have h2 := trackS_reg_of_notMem had' ph' β o ρ' ρ' B
      (trackS P had' ph' β o ρ' ρ' (A ++ [x]) (⟨0, 0⟩, ⟨0, 0⟩)) hB
    rw [hfold, hfold, h1.1, h1.2, h2.1, h2.2, hpre]
  · unfold decRecS
    have h1 := trackS_reg_of_notMem had ph β o ρ ρ P (⟨0, 0⟩, ⟨0, 0⟩) hj
    have h2 := trackS_reg_of_notMem had' ph' β o ρ' ρ' P (⟨0, 0⟩, ⟨0, 0⟩) hj
    rw [h1.1, h1.2, h2.1, h2.2]

end Causal

/-! ### The program of `FT(C)` is sorted by the owners of its sites -/

section Sorted

/-- **The program of `FT(C)` is sorted by the rank of the owners of its sites**, if the program
of `C` is sorted by the rank. -/
theorem pairwise_ftProg (rk : L → ℕ) (hs : P.Pairwise fun x y => rk x.1 ≤ rk y.1) :
    (ftProg P).Pairwise fun a b => rk (owner P a.1) ≤ rk (owner P b.1) := by
  unfold ftProg
  rw [List.pairwise_flatMap]
  refine ⟨fun x _ => ?_, hs.imp_of_mem fun {x y} _ _ hxy a ha b hb => ?_⟩
  · refine List.pairwise_of_forall_mem_list fun a ha b hb => ?_
    rw [owner_of_mem_block (List.mem_map_of_mem ha), owner_of_mem_block (List.mem_map_of_mem hb)]
  · rw [owner_of_mem_block (List.mem_map_of_mem ha), owner_of_mem_block (List.mem_map_of_mem hb)]
    exact hxy

omit [DecidableEq L] in
/-- The waits turned into preparations keep the order of the locations. -/
theorem pairwise_fixP (rk : L → ℕ) (T : Finset Q) (hs : P.Pairwise fun x y => rk x.1 ≤ rk y.1) :
    (fixP T P).Pairwise fun x y => rk x.1 ≤ rk y.1 := by
  have h : (P.map Prod.fst).Pairwise fun a b => rk a ≤ rk b := List.pairwise_map.mpr hs
  rw [← map_fst_fixP T P] at h
  exact (List.pairwise_map (f := Prod.fst)).mp h

/-- **The flag of a transversal gate of `FT(C)` is the flag of its owner.** -/
theorem ftHad_congr (had had' : L → Bool) (s : Site P) (h : had (owner P s) = had' (owner P s)) :
    ftHad P had s = ftHad P had' s := by
  rcases s with ⟨k, a⟩ | ⟨l, (p | ⟨_ | _, i⟩)⟩
  · rfl
  · rfl
  · simp only [ftHad, isHAt]
    change had l = had' l at h
    rw [h]
  · rfl

end Sorted

end ATower
