/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.D5.ECFrag

/-!
# Propagation through the error-correction fragment of `[[17, 1, 5]]`

The Pauli error at the end of `D5.ecFrag` and the flips of its measurements, location by
location (Gottesman, Section 6.3, Table 6.1), in terms of the two verified preparations and the
columns of Steane error correction:

* after the two preparations the data block carries the input error, the `|0̄⟩` block the final
  error of `D5.zeroFrag` and the `|+̄⟩` block that of `D5.plusFrag`
  (`D5.comap_inl_prepFold`, `D5.comap_zEmb_prepFold`, `D5.comap_pEmb_prepFold`);
* each column `i` of Steane error correction sees only its three qubits `D5.colE i`, so the
  final error on the column and the two flips of the column are the propagation through the four
  operations `D5.tOp` of the column, from the error on the column after the preparations
  (`D5.comap_colE_outFrame`, `D5.flipIn_tl`);
* the propagation through one column, in closed form (`D5.colOut_inl`, `D5.colOut_inr`,
  `D5.colFlipX`, `D5.colFlipZ`).

These are the identities of Gottesman, Table 12.1 (the records `a_z + e_z + c'_z + f` and
`b_x + e_x + a_x + c_x + d'_x + g`, and the output of eq. (12.40)) for this fragment.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 6.3
(Table 6.1), Section 12.3.1 (Table 12.1, eq. (12.40)); Delfosse–Paetznick, arXiv:2304.05943,
Proposition 1.
-/

open Finset

namespace FTQCLean.Tower.D5

/-! ### One column -/

/-- The first step of a column is the `CNOT` from the `|0̄⟩` ancilla to the data qubit. -/
theorem tOp_act0 (u : Symp (Fin 3) F2) : (tOp 0).act u = Symp.cnotAct 1 0 u := rfl

/-- The second step of a column (an `X` measurement) does not propagate errors. -/
theorem tOp_act1 (u : Symp (Fin 3) F2) : (tOp 1).act u = u := rfl

/-- The third step of a column is the `CNOT` from the data qubit to the `|+̄⟩` ancilla. -/
theorem tOp_act2 (u : Symp (Fin 3) F2) : (tOp 2).act u = Symp.cnotAct 0 2 u := rfl

/-- The fourth step of a column (a `Z` measurement) does not propagate errors. -/
theorem tOp_act3 (u : Symp (Fin 3) F2) : (tOp 3).act u = u := rfl

/-- The `X` measurement of the `|0̄⟩` ancilla flips on a `Z` error. -/
theorem tOp_bit1 (u : Symp (Fin 3) F2) : (tOp 1).bit u = u (.inr 1) := rfl

/-- The `Z` measurement of the `|+̄⟩` ancilla flips on an `X` error. -/
theorem tOp_bit3 (u : Symp (Fin 3) F2) : (tOp 3).bit u = u (.inl 2) := rfl

/-- The `x` part on the data qubit after one column (Gottesman, Table 12.1). -/
theorem colOut_inl (u : Symp (Fin 3) F2) (f : Fin 4 → Symp (Fin 3) F2) :
    ((List.finRange 4).foldl (errStep tOp f) u) (.inl 0) =
      u (.inl 0) + u (.inl 1) + f 0 (.inl 0) + f 1 (.inl 0) + f 2 (.inl 0) + f 3 (.inl 0) := by
  rw [show List.finRange 4 = [0, 1, 2, 3] by decide]
  simp [errStep, tOp_act0, tOp_act1, tOp_act2, tOp_act3, Symp.cnotAct]

/-- The `z` part on the data qubit after one column (Gottesman, Table 12.1). -/
theorem colOut_inr (u : Symp (Fin 3) F2) (f : Fin 4 → Symp (Fin 3) F2) :
    ((List.finRange 4).foldl (errStep tOp f) u) (.inr 0) =
      u (.inr 0) + f 0 (.inr 0) + f 1 (.inr 0) + (u (.inr 2) + f 0 (.inr 2) + f 1 (.inr 2)) +
        f 2 (.inr 0) + f 3 (.inr 0) := by
  rw [show List.finRange 4 = [0, 1, 2, 3] by decide]
  simp [errStep, tOp_act0, tOp_act1, tOp_act2, tOp_act3, Symp.cnotAct]

/-- The flip of the `X` measurement of a column (Gottesman, Table 12.1). -/
theorem colFlipX (u : Symp (Fin 3) F2) (f : Fin 4 → Symp (Fin 3) F2) :
    (tOp 1).bit (((List.finRange 4).take (1 : Fin 4)).foldl (errStep tOp f) u + f 1) =
      u (.inr 1) + u (.inr 0) + f 0 (.inr 1) + f 1 (.inr 1) := by
  rw [show (List.finRange 4).take (1 : Fin 4) = [0] by decide]
  simp [errStep, tOp_act0, tOp_bit1, Symp.cnotAct]

/-- The flip of the `Z` measurement of a column (Gottesman, Table 12.1). -/
theorem colFlipZ (u : Symp (Fin 3) F2) (f : Fin 4 → Symp (Fin 3) F2) :
    (tOp 3).bit (((List.finRange 4).take (3 : Fin 4)).foldl (errStep tOp f) u + f 3) =
      u (.inl 2) + f 0 (.inl 2) + f 1 (.inl 2) +
        (u (.inl 0) + u (.inl 1) + f 0 (.inl 0) + f 1 (.inl 0)) + f 2 (.inl 2) + f 3 (.inl 2) := by
  rw [show (List.finRange 4).take (3 : Fin 4) = [0, 1, 2] by decide]
  simp [errStep, tOp_act0, tOp_act1, tOp_act2, tOp_bit3, Symp.cnotAct]

/-! ### Lists of locations -/

/-- A list of the elements of `Fin n`, split at `i`. -/
theorem finRange_split {n : ℕ} (i : Fin n) :
    List.finRange n = (List.finRange n).take i ++ i :: (List.finRange n).drop (i + 1) := by
  have h : i.val < (List.finRange n).length := by simp
  conv_lhs => rw [← List.take_append_drop i.val (List.finRange n)]
  rw [List.drop_eq_getElem_cons h, List.getElem_finRange]
  rfl

/-- The elements before `i` differ from `i`. -/
theorem ne_of_mem_take_finRange {n : ℕ} {i j : Fin n} (h : j ∈ (List.finRange n).take i) :
    j ≠ i := by
  have hnd := List.nodup_finRange n
  rw [finRange_split i] at hnd
  exact (List.nodup_append.1 hnd).2.2 j h i List.mem_cons_self

/-- The elements after `i` differ from `i`. -/
theorem ne_of_mem_drop_finRange {n : ℕ} {i j : Fin n}
    (h : j ∈ (List.finRange n).drop (i + 1)) : j ≠ i := by
  have hnd := List.nodup_finRange n
  rw [finRange_split i] at hnd
  rintro rfl
  exact (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1 h

/-- The columns before `i`, the column `i` and the columns after it. -/
theorem tailOrder_split (i : Fin 17) :
    tailOrder = ((List.finRange 17).take i).flatMap chunk ++ chunk i ++
      ((List.finRange 17).drop (i + 1)).flatMap chunk := by
  unfold tailOrder
  conv_lhs => rw [finRange_split i]
  simp [List.flatMap_append, List.flatMap_cons, List.append_assoc]

/-- The steps of the column `i` before `k`, the step `k` and the steps after it. -/
theorem chunk_split (i : Fin 17) (k : Fin 4) :
    chunk i = ((List.finRange 4).take k).map (tl i) ++
      tl i k :: ((List.finRange 4).drop (k + 1)).map (tl i) := by
  unfold chunk
  conv_lhs => rw [finRange_split k]
  simp

/-! ### Supports -/

/-- A qubit outside the image of an embedding is outside the support of a moved operation. -/
theorem notMem_support_map {A : Type} {e : A ↪ EQ} {o : Op A} {q : EQ}
    (h : ∀ c, e c ≠ q) : q ∉ (o.map e).support := by
  classical
  rw [Op.support_map, Finset.mem_map]
  rintro ⟨c, -, hc⟩
  exact h c hc

/-- A location of the preparations is a location of one of them. -/
theorem mem_prepOrder {a : ELoc} (ha : a ∈ prepOrder) :
    (∃ y, a = .inl y) ∨ ∃ y, a = .inr (.inl y) := by
  simp only [prepOrder, List.mem_append, List.mem_map, Function.comp_apply] at ha
  rcases ha with ⟨y, -, rfl⟩ | ⟨y, -, rfl⟩
  · exact .inl ⟨y, rfl⟩
  · exact .inr ⟨y, rfl⟩

/-- The columns other than `i` do not act on the qubits of the column `i`. -/
theorem notMem_chunks {i : Fin 17} {js : List (Fin 17)} (hj : ∀ j ∈ js, j ≠ i) :
    ∀ a ∈ js.flatMap chunk, ∀ b, colE i b ∉ (ecOp a).support := by
  intro a ha b
  simp only [List.mem_flatMap, chunk, List.mem_map] at ha
  obtain ⟨j, hjm, k, -, rfl⟩ := ha
  exact notMem_support_map fun c => colE_ne_colE (hj j hjm) c b

/-! ### The fragment, piece by piece -/

variable {F : ELoc → Symp EQ F2} (hF : ∀ l, Symp.support (F l) ⊆ (ecOp l).support)

/-- The faults of the preparation of `|0̄⟩` inside error correction. -/
def faultsZ (F : ELoc → Symp EQ F2) (y : zeroFrag.Loc) : Symp (Fin 1 × Fin 17 ⊕ Fin 51) F2 :=
  Symp.comap zEmb (F (.inl y))

/-- The faults of the preparation of `|+̄⟩` inside error correction. -/
def faultsP (F : ELoc → Symp EQ F2) (y : plusFrag.Loc) : Symp (Fin 1 × Fin 17 ⊕ Fin 51) F2 :=
  Symp.comap pEmb (F (.inr (.inl y)))

/-- The faults of the column `i`, on its three qubits. -/
def colF (F : ELoc → Symp EQ F2) (i : Fin 17) (k : Fin 4) : Symp (Fin 3) F2 :=
  Symp.comap (colE i) (F (tl i k))

/-- The error after the two preparations. -/
def prepFold (F : ELoc → Symp EQ F2) (v : Symp EQ F2) : Symp EQ F2 :=
  prepOrder.foldl (errStep ecOp F) v

include hF

/-- The preparations do not touch the data block. -/
theorem comap_inl_prepFold (v : Symp EQ F2) :
    Symp.comap (Sum.inl : Fin 17 → EQ) (prepFold F v) = Symp.comap Sum.inl v := by
  refine comap_foldl_errStep_of_disjoint ecOp F prepOrder (fun a ha b => ?_)
    (fun a _ => hF a) v
  rcases mem_prepOrder ha with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact notMem_support_map fun c => (inl_ne_zEmb b c).symm
  · exact notMem_support_map fun c => (inl_ne_pEmb b c).symm

/-- After the preparations the `|0̄⟩` block carries the final error of `zeroFrag`. -/
theorem comap_zEmb_prepFold (v : Symp EQ F2) :
    Symp.comap zEmb (prepFold F v) = zeroFrag.outFrame (Symp.comap zEmb v) (faultsZ F) := by
  unfold prepFold prepOrder
  rw [List.foldl_append, comap_foldl_errStep_of_disjoint ecOp F _ (fun a ha b => ?_)
    (fun a _ => hF a)]
  · exact Frag.comap_foldl_embed ecFrag zeroFrag zEmb Sum.inl (fun _ => rfl) F v
  · simp only [List.mem_map, Function.comp_apply] at ha
    obtain ⟨y, -, rfl⟩ := ha
    exact notMem_support_map fun c => (zEmb_ne_pEmb b c).symm

/-- After the preparations the `|+̄⟩` block carries the final error of `plusFrag`. -/
theorem comap_pEmb_prepFold (v : Symp EQ F2) :
    Symp.comap pEmb (prepFold F v) = plusFrag.outFrame (Symp.comap pEmb v) (faultsP F) := by
  unfold prepFold prepOrder
  rw [List.foldl_append]
  have h1 := Frag.comap_foldl_embed ecFrag plusFrag pEmb (Sum.inr ∘ Sum.inl) (fun _ => rfl) F
    ((zeroFrag.order.map Sum.inl).foldl (errStep ecOp F) v)
  refine h1.trans (congrArg (fun w => plusFrag.outFrame w (faultsP F)) ?_)
  refine comap_foldl_errStep_of_disjoint ecOp F _ (fun a ha b => ?_) (fun a _ => hF a) v
  simp only [List.mem_map] at ha
  obtain ⟨y, -, rfl⟩ := ha
  exact notMem_support_map fun c => zEmb_ne_pEmb c b

omit hF in
/-- The locations of the column `i` act on the error of the column as the column itself. -/
theorem comap_colE_foldl_chunk (i : Fin 17) (ks : List (Fin 4)) (s : Symp EQ F2) :
    Symp.comap (colE i) ((ks.map (tl i)).foldl (errStep ecOp F) s) =
      ks.foldl (errStep tOp (colF F i)) (Symp.comap (colE i) s) := by
  let op' : ELoc → Op (Fin 3) := fun a => match a with
    | .inr (.inr (_, k)) => tOp k
    | _ => tOp 0
  have h := comap_foldl_errStep_map (colE i) ecOp op' F (ks.map (tl i)) (fun a ha => by
    simp only [List.mem_map] at ha
    obtain ⟨k, -, rfl⟩ := ha
    rfl) s
  rw [h, List.foldl_map]
  rfl

/-- **The final error on the column `i`**: the propagation through its four operations of the
error on the column after the preparations. -/
theorem comap_colE_outFrame (i : Fin 17) (v : Symp EQ F2) :
    Symp.comap (colE i) (ecFrag.outFrame v F) =
      (List.finRange 4).foldl (errStep tOp (colF F i)) (Symp.comap (colE i) (prepFold F v)) := by
  rw [Frag.outFrame_eq]
  change Symp.comap (colE i) ((prepOrder ++ tailOrder).foldl (errStep ecOp F) v) = _
  rw [List.foldl_append, tailOrder_split i, List.foldl_append, List.foldl_append,
    comap_foldl_errStep_of_disjoint ecOp F _ (notMem_chunks fun j hj => ne_of_mem_drop_finRange hj)
      (fun a _ => hF a), chunk, comap_colE_foldl_chunk,
    comap_foldl_errStep_of_disjoint ecOp F _ (notMem_chunks fun j hj => ne_of_mem_take_finRange hj)
      (fun a _ => hF a)]
  rfl

/-- **The flip at the location `k` of the column `i`**: the bit of the operation on the
propagation through the earlier operations of the column, plus the fault. -/
theorem flipIn_tl (i : Fin 17) (k : Fin 4) (v : Symp EQ F2) :
    ecFrag.flipIn v F (tl i k) = (tOp k).bit
      (((List.finRange 4).take k).foldl (errStep tOp (colF F i))
        (Symp.comap (colE i) (prepFold F v)) + colF F i k) := by
  have hord : ecFrag.order = (prepOrder ++ (((List.finRange 17).take i).flatMap chunk ++
      ((List.finRange 4).take k).map (tl i))) ++
      tl i k :: (((List.finRange 4).drop (k + 1)).map (tl i) ++
        ((List.finRange 17).drop (i + 1)).flatMap chunk) := by
    change prepOrder ++ tailOrder = _
    rw [tailOrder_split i, chunk_split i k]
    simp only [List.append_assoc, List.cons_append]
  have hnd := ecFrag.nodup
  rw [hord] at hnd
  have hna := fun h => (List.nodup_append.1 hnd).2.2 _ h _ List.mem_cons_self rfl
  rw [Frag.flipIn_eq, Frag.errBefore, List.takeWhile_ne_of_eq_append hord hna,
    List.foldl_append, List.foldl_append]
  change ((tOp k).map (colE i)).bit _ = _
  rw [Op.bit_map, map_add, comap_colE_foldl_chunk,
    comap_foldl_errStep_of_disjoint ecOp F _ (notMem_chunks fun j hj => ne_of_mem_take_finRange hj)
      (fun a _ => hF a)]
  rfl

/-! ### Faults of the columns -/

omit hF in
/-- A qubit of the column `i` is in the support of a step of it exactly when it is in the
support of the step on three qubits. -/
theorem colE_mem_support_map {i : Fin 17} {k : Fin 4} {c : Fin 3} :
    colE i c ∈ ((tOp k).map (colE i)).support ↔ c ∈ (tOp k).support := by
  rw [Op.support_map, Finset.mem_map' ]

/-- A fault of a column vanishes on the qubits of the column that its operation does not
touch. -/
theorem colF_eq_zero (i : Fin 17) (k : Fin 4) {c : Fin 3} (hc : c ∉ (tOp k).support) :
    colF F i k (.inl c) = 0 ∧ colF F i k (.inr c) = 0 := by
  have h : colE i c ∉ Symp.support (F (tl i k)) := fun hm =>
    hc (colE_mem_support_map.1 (hF (tl i k) hm))
  obtain ⟨h1, h2⟩ := Symp.notMem_support.1 h
  exact ⟨h1, h2⟩

end FTQCLean.Tower.D5
