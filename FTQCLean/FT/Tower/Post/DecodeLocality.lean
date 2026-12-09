/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Post.BlockLocality

/-!
# The decoder on a block on fresh qubits

The decoder of one level of encoding (`FTQCLean.Tower.Gadgets.decode`) runs along the locations
of a circuit in time order. At a location it reads the tracked Pauli frames of the blocks of the
qubits of the location and the record of its rectangle, outputs the decoded outcome, and updates
the frames of those blocks only (Gottesman, Section 14.3; Aliferis–Gottesman–Preskill, §3).

Let the circuit `Y` be a block of the circuit `X` on fresh qubits (`FTQCLean.Tower.Frag.Block`).
The locations of `X` outside the block that come before a location of the block act away from
the qubits of the block, so they leave the frames of these qubits untracked, and the frames of
the blocks of these qubits evolve along the locations of the block as in the decoder of `Y`. Hence
the decoded outcome of `X` at a location of the block is the decoded outcome of `Y` at that
location, for records that agree on the rectangles of the block (`Frag.Block.decode_loc`).

The records of the rectangles of a location of `X` and of the corresponding location of `Y` are
indexed by the rectangle locations of their kinds; the kinds are equal, and the agreement is
stated as an equality of functions over equal types (`HEq`). When the operations of `X` on the
block are given by relabelling (as in a compiled circuit), the kinds agree by definition and the
hypothesis is `HEq.rfl`.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 14.3
(the decoder tracks Pauli frames rectangle by rectangle); Aliferis–Gottesman–Preskill,
quant-ph/0504218, §3.

## Main definitions

* `FTQCLean.Tower.Gadgets.stepOp`: one step of the decoder at a location, as a function of its
  operation, the record of its rectangle and the tracked frames.

## Main statements

* `FTQCLean.Tower.Gadgets.stepOp_map`: the step at a relabelled operation.
* `FTQCLean.Tower.Gadgets.Block.decode_loc`: the decoded outcome at a location of a block on fresh
  qubits.
-/

open Finset

namespace FTQCLean.Tower

namespace Gadgets

variable (G : Gadgets)

/-- **One step of the decoder** at an operation `o` with record `g` of its rectangle, from the
tracked frames `fr` of the blocks: the new frames, and the decoded outcome. -/
noncomputable def stepOp {Q : Type} [DecidableEq Q] (o : Op Q) (g : G.RectLoc o.kind → F2)
    (fr : Q → Symp G.B F2) : (Q → Symp G.B F2) × F2 :=
  let fin : Symp (Fin o.kind.arity × G.B) F2 := gatherFrame fun j => fr (o.qubit j)
  let gg : (G.gate o.kind).Loc → F2 := fun x => g (.inl x)
  let mid := G.track o.kind fin gg
  let fout : Fin o.kind.arity → Symp G.B F2 := fun j =>
    if h : j.val < o.kind.outArity then
      G.ecTrack (blockFrame mid j) fun e => g (.inr (⟨j.val, h⟩, e))
    else blockFrame mid j
  (Function.extend o.qubit fout fr, if o.kind.IsMeas then G.readout o.kind fin gg else 0)

theorem decodeStep_eq {Out : Type} (C : Circ Out) (s : G.EncLoc C → F2)
    (st : (C.Q → Symp G.B F2) × (C.Loc → F2)) (L : C.Loc) :
    G.decodeStep C s st L =
      ((G.stepOp (C.frag.op L) (fun x => s ⟨L, x⟩) st.1).1,
        Function.update st.2 L (G.stepOp (C.frag.op L) (fun x => s ⟨L, x⟩) st.1).2) :=
  rfl

/-- **The step at a relabelled operation** sees the frames along the relabelling. -/
theorem stepOp_map {A Q : Type} [DecidableEq A] [DecidableEq Q] (o : Op A) (e : A ↪ Q)
    (g : G.RectLoc o.kind → F2) (fr : Q → Symp G.B F2) :
    (G.stepOp (o.map e) g fr).2 = (G.stepOp o g (fr ∘ e)).2 ∧
      (G.stepOp (o.map e) g fr).1 ∘ e = (G.stepOp o g (fr ∘ e)).1 := by
  refine ⟨rfl, funext fun a => ?_⟩
  simp only [stepOp, Function.comp_apply]
  by_cases ha : ∃ j, o.qubit j = a
  · obtain ⟨j, rfl⟩ := ha
    rw [o.qubit.injective.extend_apply]
    exact (o.qubit.trans e).injective.extend_apply _ _ j
  · rw [Function.extend_apply' _ _ _ ha]
    exact Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => ha ⟨j, e.injective hj⟩

/-- The step at an equal relabelled operation, for records agreeing over the equal kinds. -/
theorem stepOp_of_eq_map {A Q : Type} [DecidableEq A] [DecidableEq Q] {o' : Op Q} {o : Op A}
    {e : A ↪ Q} (h : o' = o.map e) {g' : G.RectLoc o'.kind → F2} {g : G.RectLoc o.kind → F2}
    (hg : HEq g' g) (fr : Q → Symp G.B F2) :
    (G.stepOp o' g' fr).2 = (G.stepOp o g (fr ∘ e)).2 ∧
      (G.stepOp o' g' fr).1 ∘ e = (G.stepOp o g (fr ∘ e)).1 := by
  subst h
  cases eq_of_heq hg
  exact G.stepOp_map o e g fr

/-- The step leaves the frames of the qubits away from the operation. -/
theorem stepOp_fst_of_notMem {Q : Type} [DecidableEq Q] (o : Op Q) (g : G.RectLoc o.kind → F2)
    (fr : Q → Symp G.B F2) {q : Q} (hq : q ∉ o.support) : (G.stepOp o g fr).1 q = fr q := by
  simp only [stepOp]
  refine Function.extend_apply' _ _ _ fun h => hq ?_
  obtain ⟨j, hj⟩ := h
  rw [← hj, Op.support]
  exact mem_map_of_mem _ (mem_univ j)

/-- The decoded outcome at a location is the outcome of its step from the frames before it. -/
theorem decode_apply {Out : Type} (C : Circ Out) (s : G.EncLoc C → F2) (L : C.Loc) :
    G.decode C s L = (G.stepOp (C.frag.op L) (fun x => s ⟨L, x⟩)
      ((C.frag.order.takeWhile fun x => decide (x ≠ L)).foldl (G.decodeStep C s)
        (fun _ => 0, fun _ => 0)).1).2 := by
  obtain ⟨R, hR⟩ := List.eq_takeWhile_append_cons (C.frag.mem_order L)
  have hnd := C.frag.nodup
  rw [hR] at hnd
  have key := List.foldl_update_apply (G.decodeStep C s) Prod.snd
    (fun st L => (G.stepOp (C.frag.op L) (fun x => s ⟨L, x⟩) st.1).2) (fun _ _ => rfl) hnd
    (fun _ => 0, fun _ => 0)
  rw [← hR] at key
  exact key

namespace Block

variable {Out Out' : Type} {X : Circ Out} {Y : Circ Out'} (H : X.frag.Block Y.frag)
  (sX : G.EncLoc X → F2) (sY : G.EncLoc Y → F2)

/-- **The tracked frames along locations interleaved with the block.** -/
theorem fst_foldl (hs : ∀ y, HEq (fun x => sX ⟨H.loc y, x⟩) (fun x => sY ⟨y, x⟩)) :
    ∀ (L : List X.Loc) (M : List Y.Loc) (stX : (X.Q → Symp G.B F2) × (X.Loc → F2))
      (stY : (Y.Q → Symp G.B F2) × (Y.Loc → F2)),
      (∀ a ∈ L, (∀ b, H.loc b ≠ a) → Disjoint (X.frag.op a).support (univ.map H.qubit)) →
      L.filter (fun l => decide (∃ b, H.loc b = l)) = M.map H.loc →
      stX.1 ∘ H.qubit = stY.1 →
      (L.foldl (G.decodeStep X sX) stX).1 ∘ H.qubit = (M.foldl (G.decodeStep Y sY) stY).1
  | [], M, stX, stY, _, hM, h => by
    have : M = [] := List.map_eq_nil_iff.1 hM.symm
    subst this
    exact h
  | a :: L, M, stX, stY, hdis, hM, h => by
    rw [List.foldl_cons]
    by_cases ha : ∃ b, H.loc b = a
    · obtain ⟨y, rfl⟩ := ha
      rw [List.filter_cons, ite_eq_left (by simp)] at hM
      obtain ⟨y', M', rfl, hy', hM'⟩ : ∃ y' M', y' :: M' = M ∧ H.loc y = H.loc y' ∧
          L.filter (fun l => decide (∃ b, H.loc b = l)) = M'.map H.loc := by
        rcases M with _ | ⟨y', M'⟩
        · simp at hM
        · simp only [List.map_cons, List.cons.injEq] at hM
          exact ⟨y', M', rfl, hM.1, hM.2⟩
      have hyy : y = y' := H.loc.injective hy'
      subst hyy
      rw [List.foldl_cons]
      refine fst_foldl hs L M' _ _ (fun a ha => hdis a (List.mem_cons_of_mem _ ha)) hM' ?_
      rw [decodeStep_eq, decodeStep_eq, ← h]
      exact (G.stepOp_of_eq_map (H.op_loc y) (hs y) stX.1).2
    · rw [List.filter_cons, ite_eq_right (by simpa using ha)] at hM
      refine fst_foldl hs L M _ _ (fun a ha => hdis a (List.mem_cons_of_mem _ ha)) hM ?_
      push Not at ha
      have hd := hdis a List.mem_cons_self ha
      rw [← h, decodeStep_eq]
      funext q
      exact G.stepOp_fst_of_notMem (X.frag.op a) (fun x => sX ⟨a, x⟩) stX.1 fun hq =>
        Finset.disjoint_left.1 hd hq (Finset.mem_map_of_mem _ (mem_univ q))

/-- **The decoder on a block on fresh qubits.** For records of the encoded circuits that agree on
the rectangles of the block, the decoded outcome of `X` at a location of the block is the decoded
outcome of `Y` at that location. -/
theorem decode_loc (hs : ∀ y, HEq (fun x => sX ⟨H.loc y, x⟩) (fun x => sY ⟨y, x⟩)) (y : Y.Loc) :
    G.decode X sX (H.loc y) = G.decode Y sY y := by
  rw [G.decode_apply, G.decode_apply]
  rw [(G.stepOp_of_eq_map (H.op_loc y) (hs y) _).1]
  congr 2
  exact Block.fst_foldl G H sX sY hs _ _ _ _ (fun a ha hab => H.disjoint_of_mem_takeWhile y ha hab)
    (H.filter_takeWhile y) rfl

end Block

end Gadgets

end FTQCLean.Tower
