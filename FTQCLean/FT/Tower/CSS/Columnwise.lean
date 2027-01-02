/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Gadgets.Transversal
import FTQCLean.FT.Tower.Gadgets.CompileWellFormed

/-!
# Columnwise fragments

A fragment on `n` blocks of a code on the qubits `B`, with ancillas `A`, is *columnwise* when it
runs one fixed circuit `ws` on `n` qubits on every column `(0, b), …, (n - 1, b)` of the blocks,
column after column, and leaves the ancillas alone (`Frag.columnwise`). The transversal gates
and measurements of a CSS code are columnwise: `ws` is one elementary operation (`H`, `CNOT`,
the wait, a measurement), or a power of the phase gate.

Everything about such a fragment is computed from `ws` alone, for every code and every block:

* it is transversal (`Frag.isTransversal_columnwise`);
* without faults it acts on every column by the action of `ws` (`Frag.colFold`), so its action on
  the frames of the blocks is the columnwise action `Frag.colAct ws`
  (`Frag.restrictInl_columnwise_outFrame`), and it leaves the ancillas unchanged;
* if `ws` consists of measurements, the flip of the outcome at `(b, i)` is the bit read by
  `ws[i]` on the column `b` of the input (`Frag.flipIn_columnwise_of_meas`), and a single fault
  flips only outcomes of its own column (`Frag.flipIn_columnwise_single_eq_zero`);
* the ancillas are well formed, and the data qubits are well formed as soon as consecutive
  operations of `ws` may follow each other (`Frag.qubitWF_columnwise_inr`,
  `Frag.pairwise_columnwise_data`).

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 6.4
(transversal gates), Section 10.2 (Definitions 10.10, 10.11 and 10.15), Section 13.1
(transversal gates and measurements of CSS codes).

## Main definitions

* `FTQCLean.Tower.Frag.columnwise`: the columnwise fragment of a circuit on one column.
* `FTQCLean.Tower.Frag.colFold`, `FTQCLean.Tower.Frag.colAct`: the action of the column circuit
  on one column and on the frames of the blocks.

## Main statements

* `FTQCLean.Tower.Frag.comap_colQ_columnwise_outFrame`: the fault-free output, column by
  column.
* `FTQCLean.Tower.Frag.restrictInl_columnwise_outFrame`: the fault-free action on the frames of
  the blocks.
* `FTQCLean.Tower.Frag.flipIn_columnwise_of_meas`,
  `FTQCLean.Tower.Frag.flipIn_columnwise_single_eq_zero`: the flips of a columnwise measurement.
-/

open Finset

namespace FTQCLean.Tower

namespace Frag

variable {n : ℕ} {B A : Type}

/-- The qubits `(j, b)`, `j : Fin n`, of the column `b` of `n` blocks. -/
def colQ (n : ℕ) (A : Type) (b : B) : Fin n ↪ (Fin n × B ⊕ A) where
  toFun j := .inl (j, b)
  inj' i j h := by simpa using h

/-- The column `b` of a frame of `n` blocks. -/
def blockCol (e : Symp (Fin n × B) F2) (b : B) : Symp (Fin n) F2 :=
  Symp.mk (fun j => Symp.x e (j, b)) (fun j => Symp.z e (j, b))

/-- The action of a circuit `ws` on the qubits `Fin n` on a frame of these qubits. -/
def colFold (ws : List (Op (Fin n))) (u : Symp (Fin n) F2) : Symp (Fin n) F2 :=
  ws.foldl (fun u o => o.act u) u

theorem colFold_add (ws : List (Op (Fin n))) (u v : Symp (Fin n) F2) :
    colFold ws (u + v) = colFold ws u + colFold ws v := by
  induction ws generalizing u v with
  | nil => rfl
  | cons o ws ih => simp only [colFold, List.foldl_cons] at ih ⊢; rw [Op.act_add, ih]

/-- **The columnwise action of a circuit on the frames of `n` blocks**: `ws` acts on every
column. -/
def colAct (ws : List (Op (Fin n))) : Symp (Fin n × B) F2 →+ Symp (Fin n × B) F2 where
  toFun e := Symp.mk (fun p => Symp.x (colFold ws (blockCol e p.2)) p.1)
    (fun p => Symp.z (colFold ws (blockCol e p.2)) p.1)
  map_zero' := by
    have h0 : ∀ b, blockCol (0 : Symp (Fin n × B) F2) b = 0 := fun b => by
      funext s; rcases s with j | j <;> rfl
    have h1 : colFold ws 0 = 0 := by
      have h := colFold_add ws 0 0
      rw [add_zero] at h
      exact add_eq_left.mp h.symm
    funext s; rcases s with p | p <;> simp [h0, h1]
  map_add' e e' := by
    have h0 : ∀ b, blockCol (e + e') b = blockCol e b + blockCol e' b := fun b => by
      funext s; rcases s with j | j <;> rfl
    funext s; rcases s with p | p <;> simp [h0, colFold_add]

theorem blockCol_colAct (ws : List (Op (Fin n))) (e : Symp (Fin n × B) F2) (b : B) :
    blockCol (colAct ws e) b = colFold ws (blockCol e b) := by
  funext s; rcases s with j | j <;> rfl

/-- The operation at the location `(b, i)` of a columnwise fragment: `ws[i]` on the column `b`. -/
def colOp (A : Type) (ws : List (Op (Fin n))) (x : B × Fin ws.length) : Op (Fin n × B ⊕ A) :=
  (ws[x.2]).map (colQ n A x.1)

variable [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A]

/-- **The columnwise fragment** of the circuit `ws` on one column: `ws` on the column
`(0, b), …, (n - 1, b)` of the blocks, for every position `b` in the order of the list `bs`. The
location `(b, i)` carries the operation `ws[i]` on the column `b`. -/
def columnwise (A : Type) [Fintype A] [DecidableEq A] (bs : List B) (hnd : bs.Nodup)
    (hmem : ∀ b, b ∈ bs) (ws : List (Op (Fin n))) : Frag (Fin n × B ⊕ A) where
  Loc := B × Fin ws.length
  op := colOp A ws
  order := bs.flatMap fun b => (List.finRange ws.length).map (b, ·)
  nodup := by
    refine List.nodup_flatMap.2 ⟨fun b _ => (List.nodup_finRange _).map fun _ _ h => by
      simpa using h, hnd.imp fun {b c} hbc => ?_⟩
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro _ ⟨i, -, rfl⟩ ⟨i', -, h⟩
    exact hbc (congrArg Prod.fst h).symm
  mem_order x := List.mem_flatMap.2 ⟨x.1, hmem _, List.mem_map.2 ⟨x.2, List.mem_finRange _, rfl⟩⟩

omit [Fintype B] [Fintype A] in
theorem mem_support_colOp {ws : List (Op (Fin n))} {x : B × Fin ws.length}
    {q : Fin n × B ⊕ A} :
    q ∈ (colOp A ws x).support ↔ ∃ j ∈ (ws[x.2]).support, q = .inl (j, x.1) := by
  rw [colOp, Op.support_map, Finset.mem_map]
  exact ⟨fun ⟨j, hj, h⟩ => ⟨j, hj, h.symm⟩, fun ⟨j, hj, h⟩ => ⟨j, hj, h.symm⟩⟩

omit [Fintype B] [Fintype A] in
theorem inl_mem_support_colOp {ws : List (Op (Fin n))} {x : B × Fin ws.length} {j : Fin n}
    {b : B} (h : (.inl (j, b) : Fin n × B ⊕ A) ∈ (colOp A ws x).support) : b = x.1 := by
  obtain ⟨_, -, h'⟩ := mem_support_colOp.1 h
  cases h'
  rfl

omit [Fintype B] [Fintype A] in
theorem inr_notMem_support_colOp {ws : List (Op (Fin n))} (x : B × Fin ws.length) (a : A) :
    (.inr a : Fin n × B ⊕ A) ∉ (colOp A ws x).support := fun h => by
  obtain ⟨_, -, h'⟩ := mem_support_colOp.1 h
  cases h'

variable {bs : List B} {hnd : bs.Nodup} {hmem : ∀ b, b ∈ bs} {ws : List (Op (Fin n))}

/-- **A columnwise fragment is transversal.** -/
theorem isTransversal_columnwise : (columnwise A bs hnd hmem ws).IsTransversal := fun x =>
  ⟨x.1, fun q hq => by
    obtain ⟨j, -, rfl⟩ := mem_support_colOp.1 hq
    exact ⟨j, rfl⟩⟩

/-! ### The fault-free output -/

omit [Fintype B] [Fintype A] in
theorem foldl_columnwise_col (v : Symp (Fin n × B ⊕ A) F2) (b : B) :
    Symp.comap (colQ n A b) (((List.finRange ws.length).map (b, ·)).foldl
      (errStep (colOp A ws) 0) v) =
      colFold ws (Symp.comap (colQ n A b) v) := by
  rw [comap_foldl_errStep_map (colQ n A b) _ (fun x : B × Fin ws.length => ws[x.2]) 0 _
    (fun x hx => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; rfl)]
  rw [List.foldl_map, colFold]
  conv_rhs => rw [← List.map_get_finRange ws, List.foldl_map]
  congr 1
  funext u i
  simp [errStep]

omit [Fintype B] [Fintype A] in
theorem foldl_columnwise_other [Finite B] [Finite A] (v : Symp (Fin n × B ⊕ A) F2) {b c : B}
    (hbc : c ≠ b) :
    Symp.comap (colQ n A b) (((List.finRange ws.length).map (c, ·)).foldl
      (errStep (colOp A ws) 0) v) = Symp.comap (colQ n A b) v := by
  have := Fintype.ofFinite B
  have := Fintype.ofFinite A
  refine comap_foldl_errStep_of_disjoint _ _ _ (fun x hx j hj => ?_) (fun _ _ => by simp) v
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  exact hbc (inl_mem_support_colOp hj).symm

omit [Fintype B] [Fintype A] in
theorem foldl_flatMap_columnwise [Finite B] [Finite A] (v : Symp (Fin n × B ⊕ A) F2) (b : B)
    (cs : List B) (hcs : cs.Nodup) :
    Symp.comap (colQ n A b) ((cs.flatMap fun c => (List.finRange ws.length).map (c, ·)).foldl
      (errStep (colOp A ws) 0) v) =
      if b ∈ cs then colFold ws (Symp.comap (colQ n A b) v) else Symp.comap (colQ n A b) v := by
  induction cs generalizing v with
  | nil => simp
  | cons c cs ih =>
    rw [List.flatMap_cons, List.foldl_append, ih _ (List.nodup_cons.1 hcs).2]
    by_cases hcb : c = b
    · subst hcb
      have hn : c ∉ cs := (List.nodup_cons.1 hcs).1
      rw [ite_eq_right_iff.2 fun h => absurd h hn,
        ite_eq_left_of_eq_true _ _ (eq_true List.mem_cons_self), foldl_columnwise_col]
    · rw [foldl_columnwise_other _ hcb]
      simp only [List.mem_cons, Ne.symm hcb, false_or]

/-- **The fault-free output of a columnwise fragment, column by column**: the circuit `ws`
acts on every column. -/
theorem comap_colQ_columnwise_outFrame (v : Symp (Fin n × B ⊕ A) F2) (b : B) :
    Symp.comap (colQ n A b) ((columnwise A bs hnd hmem ws).outFrame v 0) =
      colFold ws (Symp.comap (colQ n A b) v) := by
  rw [outFrame_eq]
  change Symp.comap (colQ n A b) ((bs.flatMap fun c => (List.finRange ws.length).map (c, ·)).foldl
    (errStep (colOp A ws) 0) v) = _
  rw [foldl_flatMap_columnwise _ _ _ hnd, ite_eq_left_of_eq_true _ _ (eq_true (hmem b))]

/-- **A columnwise fragment leaves its ancillas unchanged** without faults. -/
theorem comap_inr_columnwise_outFrame (v : Symp (Fin n × B ⊕ A) F2) :
    Symp.comap (Sum.inr : A → Fin n × B ⊕ A) ((columnwise A bs hnd hmem ws).outFrame v 0) =
      Symp.comap Sum.inr v := by
  rw [outFrame_eq]
  exact comap_foldl_errStep_of_disjoint (colOp A ws) 0 _
    (fun x _ a h => inr_notMem_support_colOp x a h) (fun _ _ => by simp) v

/-- **The fault-free action of a columnwise fragment on the frames of the blocks** is the
columnwise action of its circuit. -/
theorem restrictInl_columnwise_outFrame (e : Symp (Fin n × B) F2) :
    restrictInl ((columnwise A bs hnd hmem ws).outFrame (extendInl e) 0) = colAct ws e := by
  have hc : ∀ b, Symp.comap (colQ n A b) (extendInl (X := A) e) = blockCol e b := fun b => by
    funext s; rcases s with i | i <;> rfl
  funext s
  rcases s with ⟨j, b⟩ | ⟨j, b⟩
  · have h := congrFun (comap_colQ_columnwise_outFrame (bs := bs) (hnd := hnd) (hmem := hmem)
      (ws := ws) (extendInl (X := A) e) b) (.inl j)
    rw [hc] at h
    exact h
  · have h := congrFun (comap_colQ_columnwise_outFrame (bs := bs) (hnd := hnd) (hmem := hmem)
      (ws := ws) (extendInl (X := A) e) b) (.inr j)
    rw [hc] at h
    exact h

/-! ### Flips of columnwise measurements -/

omit [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] in
theorem foldl_errStep_of_meas [DecidableEq B] [DecidableEq A] {α : Type}
    (op : α → Op (Fin n × B ⊕ A)) (L : List α)
    (hL : ∀ x ∈ L, (op x).kind.IsMeas) (v : Symp (Fin n × B ⊕ A) F2) :
    L.foldl (errStep op 0) v = v := by
  induction L generalizing v with
  | nil => rfl
  | cons x L ih =>
    rw [List.foldl_cons, errStep, Op.act_of_isMeas (hL x List.mem_cons_self), Pi.zero_apply,
      add_zero, ih fun y hy => hL y (List.mem_cons_of_mem _ hy)]

/-- **The flips of a columnwise measurement** without faults: the outcome at `(b, i)` flips by
the bit `ws[i]` reads on the column `b` of the input. -/
theorem flipIn_columnwise_of_meas (hws : ∀ o ∈ ws, o.kind.IsMeas) (v : Symp (Fin n × B ⊕ A) F2)
    (x : (columnwise A bs hnd hmem ws).Loc) :
    (columnwise A bs hnd hmem ws).flipIn v 0 x = (ws[x.2]).bit (Symp.comap (colQ n A x.1) v) := by
  rw [flipIn_eq, errBefore, foldl_errStep_of_meas _ _ (fun y _ => by
    change (ws[y.2].map _).kind.IsMeas
    exact hws _ (List.getElem_mem _)), Pi.zero_apply, add_zero]
  exact Op.bit_map _ _ _

/-- **A single fault of a columnwise fragment flips no outcome outside its column.** -/
theorem flipIn_columnwise_single_eq_zero (l m : (columnwise A bs hnd hmem ws).Loc) (hlm : m.1 ≠ l.1)
    (p : Symp (Fin n × B ⊕ A) F2)
    (hp : Symp.support p ⊆ ((columnwise A bs hnd hmem ws).op l).support) :
    (columnwise A bs hnd hmem ws).flipIn 0 (Pi.single l p) m = 0 := by
  have hT : ∀ x, (Pi.single l p : (columnwise A bs hnd hmem ws).Loc → _) x ∈
      Symp.supported (colSet ({l.1} : Set B)) := by
    intro x
    by_cases hx : x = l
    · subst hx
      rw [Pi.single_eq_same]
      intro q hq
      rw [← Symp.notMem_support]
      intro hs
      obtain ⟨j, -, rfl⟩ := mem_support_colOp.1 (hp hs)
      exact hq (inl_mem_colSet.2 (Set.mem_singleton _))
    · rw [Pi.single_eq_of_ne hx]
      exact zero_mem _
  have hw := add_mem (foldl_errStep_mem (columnwise A bs hnd hmem ws).op
    isTransversal_columnwise _ _ hT ((columnwise A bs hnd hmem ws).order.takeWhile (· ≠ m))
    (zero_mem _)) (hT m)
  rw [flipIn_eq, errBefore]
  change ((ws[m.2]).map (colQ n A m.1)).bit _ = 0
  rw [Op.bit_map]
  convert Op.bit_zero (ws[m.2])
  funext s
  rcases s with j | j
  · exact (hw (.inl (j, m.1)) fun h => hlm (inl_mem_colSet.1 h)).1
  · exact (hw (.inl (j, m.1)) fun h => hlm (inl_mem_colSet.1 h)).2

/-! ### Well-formedness -/

/-- **The ancillas of a columnwise fragment are well formed**: no operation touches them. -/
theorem qubitWF_columnwise_inr (a : A) : (columnwise A bs hnd hmem ws).QubitWF (.inr a) := by
  refine ⟨fun l hl => ?_, List.pairwise_of_forall fun x _ h => ?_⟩
  · exact absurd (of_decide_eq_true (List.find?_eq_some_iff_append.1 hl).1)
      (inr_notMem_support_colOp l a)
  · exact absurd h (inr_notMem_support_colOp x a)

/-- **The data qubits of a columnwise fragment**: two operations on a data qubit may follow each
other when any two operations of the column circuit, in order, may. -/
theorem pairwise_columnwise_data
    (hws : ws.Pairwise fun o o' => Kind.MayPrecede o.kind o'.kind) (x : Fin n × B) :
    (columnwise A bs hnd hmem ws).order.Pairwise fun l l' =>
      .inl x ∈ ((columnwise A bs hnd hmem ws).op l).support →
        .inl x ∈ ((columnwise A bs hnd hmem ws).op l').support →
          Kind.MayPrecede ((columnwise A bs hnd hmem ws).op l).kind
            ((columnwise A bs hnd hmem ws).op l').kind := by
  have hw' : (List.finRange ws.length).Pairwise fun i i' =>
      Kind.MayPrecede (ws[i]).kind (ws[i']).kind := by
    have h := hws
    rw [← List.map_get_finRange ws, List.pairwise_map] at h
    exact h
  have key : (bs.flatMap fun c => (List.finRange ws.length).map (c, ·)).Pairwise
      fun l l' => .inl x ∈ (colOp A ws l).support → .inl x ∈ (colOp A ws l').support →
        Kind.MayPrecede (colOp A ws l).kind (colOp A ws l').kind := by
    refine List.pairwise_flatMap.2 ⟨fun c _ => ?_, hnd.imp fun {c c'} hcc' => ?_⟩
    · rw [List.pairwise_map]
      exact hw'.imp fun h _ _ => h
    · intro y hy y' hy' h h'
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
      obtain ⟨i', -, rfl⟩ := List.mem_map.1 hy'
      exact absurd ((inl_mem_support_colOp h).symm.trans (inl_mem_support_colOp h')) hcc'
  exact key

theorem kind_columnwise (x : B × Fin ws.length) :
    ((columnwise A bs hnd hmem ws).op x).kind = (ws[x.2]).kind := rfl

end Frag

end FTQCLean.Tower
