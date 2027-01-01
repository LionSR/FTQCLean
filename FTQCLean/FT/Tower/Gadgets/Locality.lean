/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Gadgets.Propagation
import Mathlib.Data.List.TakeWhile

/-!
# Locality of Pauli propagation

An operation acts on Pauli errors only through the qubits it touches (Gottesman, Table 6.1).
This file records the consequences used to cut a fragment into pieces:

* the restriction (`Symp.comap`) of the error to the qubits of an embedded sub-circuit evolves
  by the operations of the sub-circuit (`comap_foldl_errStep_map`);
* the restriction to qubits that no operation touches does not change
  (`comap_foldl_errStep_of_disjoint`);
* the flip of the record at a location of an embedded sub-fragment is the flip of the
  sub-fragment, with input the restriction of the error accumulated before it
  (`Frag.flipIn_embed`).

It also collects facts on lists used to locate a location inside a list of locations, and the
value of a fold that updates a function once at every element of a list without repetition.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 6.3
(Table 6.1); Delfosse–Paetznick, arXiv:2304.05943, Proposition 1.

## Main statements

* `FTQCLean.Tower.Op.comap_act_map`, `FTQCLean.Tower.Op.bit_map`: an embedded operation acts on
  the restriction of an error as the operation itself.
* `FTQCLean.Tower.Frag.flipIn_embed`, `FTQCLean.Tower.Frag.comap_foldl_embed`: flips and errors
  of an embedded sub-fragment.
* `List.foldl_update_apply`: the value of a fold that updates a function once per element.
-/

open Finset

/-! ### Facts on lists -/

namespace List

variable {α : Type*} [DecidableEq α]

theorem takeWhile_ne_of_eq_append {l A B : List α} {a : α} (h : l = A ++ a :: B)
    (ha : a ∉ A) : l.takeWhile (fun x => decide (x ≠ a)) = A := by
  subst h
  rw [takeWhile_append_of_pos (fun x hx => by
    simp only [ne_eq, decide_eq_true_eq]; rintro rfl; exact ha hx)]
  simp

theorem eq_takeWhile_append_cons {l : List α} {a : α} (ha : a ∈ l) :
    ∃ B, l = l.takeWhile (fun x => decide (x ≠ a)) ++ a :: B := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    by_cases hb : b = a
    · subst hb
      exact ⟨l, by simp⟩
    · obtain ⟨B, hB⟩ := ih ((mem_cons.1 ha).resolve_left (Ne.symm hb))
      refine ⟨B, ?_⟩
      rw [takeWhile_cons_of_pos (by simpa using hb), cons_append, ← hB]

theorem not_mem_takeWhile_ne (l : List α) (a : α) :
    a ∉ l.takeWhile (fun x => decide (x ≠ a)) := fun h => by
  have := mem_takeWhile_imp h
  simp at this

/-- The value at `a` of a fold over a list without repetition that updates a function once at
every element: the value set at `a`, computed from the state before `a`. -/
theorem foldl_update_apply {σ β : Type*} (step : σ → α → σ) (proj : σ → α → β)
    (val : σ → α → β) (hstep : ∀ s a, proj (step s a) = Function.update (proj s) a (val s a))
    {A B : List α} {a : α} (hnd : (A ++ a :: B).Nodup) (s₀ : σ) :
    proj ((A ++ a :: B).foldl step s₀) a = val (A.foldl step s₀) a := by
  have hB : a ∉ B := (nodup_cons.1 (nodup_append.1 hnd).2.1).1
  have key : ∀ (B : List α) (s : σ), a ∉ B → proj (B.foldl step s) a = proj s a := by
    intro B
    induction B with
    | nil => intro s _; rfl
    | cons b B ih =>
      intro s h
      rw [foldl_cons, ih _ fun h' => h (mem_cons_of_mem _ h'), hstep,
        Function.update_of_ne fun e => h (by rw [e]; exact mem_cons_self)]
  rw [foldl_append, foldl_cons, key B _ hB, hstep, Function.update_self]

end List

namespace FTQCLean.Tower

/-! ### Operations on restricted errors -/

section Act

variable {A Q : Type} [DecidableEq A] [DecidableEq Q]

theorem hAct_comap (ι : A ↪ Q) (j : A) (v : Symp Q F2) :
    Symp.comap ι (hAct (ι j) v) = hAct j (Symp.comap ι v) := by
  simp only [hAct, Symp.comap_mk, Function.update_comp_eq_of_injective _ ι.injective]
  rfl

theorem sAct_comap (ι : A ↪ Q) (j : A) (v : Symp Q F2) :
    Symp.comap ι (sAct (ι j) v) = sAct j (Symp.comap ι v) := by
  simp only [sAct, Symp.comap_mk, Function.update_comp_eq_of_injective _ ι.injective]
  rfl

theorem cnotAct_comap (ι : A ↪ Q) (c t : A) (v : Symp Q F2) :
    Symp.comap ι (Symp.cnotAct (ι c) (ι t) v) = Symp.cnotAct c t (Symp.comap ι v) := by
  simp only [Symp.cnotAct, Symp.comap_mk, Function.update_comp_eq_of_injective _ ι.injective]
  rfl

namespace Op

/-- **An embedded operation acts on the restricted error as the operation itself.** -/
theorem comap_act_map (o : Op A) (ι : A ↪ Q) (v : Symp Q F2) :
    Symp.comap ι ((o.map ι).act v) = o.act (Symp.comap ι v) := by
  rcases o with ⟨k, q⟩
  cases k
  · rfl
  · exact hAct_comap ι _ v
  · rfl
  · exact hAct_comap ι _ v
  · exact sAct_comap ι _ v
  · exact cnotAct_comap ι _ _ v
  · rfl
  · rfl

omit [DecidableEq A] [DecidableEq Q] in
/-- An embedded operation records the bit of the restricted error. -/
theorem bit_map (o : Op A) (ι : A ↪ Q) (v : Symp Q F2) :
    (o.map ι).bit v = o.bit (Symp.comap ι v) := by
  rcases o with ⟨k, q⟩
  cases k <;> rfl

theorem act_apply_of_notMem (o : Op Q) {y : Q} (hy : y ∉ o.support) (v : Symp Q F2) :
    o.act v (.inl y) = v (.inl y) ∧ o.act v (.inr y) = v (.inr y) := by
  have hne : ∀ i, y ≠ o.qubit i := fun i h => hy (by
    rw [support, Finset.mem_map]; exact ⟨i, Finset.mem_univ _, h.symm⟩)
  rcases o with ⟨k, q⟩
  cases k <;> simp_all [act, hAct, sAct, Symp.cnotAct]

omit [DecidableEq A] in
/-- An operation does not change the restriction of an error to qubits it does not touch. -/
theorem comap_act_of_notMem (o : Op Q) {κ : A → Q} (h : ∀ a, κ a ∉ o.support)
    (v : Symp Q F2) : Symp.comap κ (o.act v) = Symp.comap κ v := by
  funext s
  rcases s with a | a
  · exact (o.act_apply_of_notMem (h a) v).1
  · exact (o.act_apply_of_notMem (h a) v).2

end Op

end Act

/-! ### Folds of propagation steps -/

section Fold

variable {A Q : Type} [DecidableEq A] [DecidableEq Q] {α : Type*}

theorem comap_errStep_map (ι : A ↪ Q) (op' : α → Op A) (F : α → Symp Q F2) (e : Symp Q F2)
    (a : α) : Symp.comap ι (errStep (fun a => (op' a).map ι) F e a) =
      errStep op' (fun a => Symp.comap ι (F a)) (Symp.comap ι e) a := by
  simp only [errStep, map_add, Op.comap_act_map]

/-- The restriction of the error to the qubits of an embedded sub-circuit evolves by the
operations of the sub-circuit. -/
theorem comap_foldl_errStep_map (ι : A ↪ Q) (op : α → Op Q) (op' : α → Op A)
    (F : α → Symp Q F2) (l : List α) (hop : ∀ a ∈ l, op a = (op' a).map ι) (e : Symp Q F2) :
    Symp.comap ι (l.foldl (errStep op F) e) =
      l.foldl (errStep op' fun a => Symp.comap ι (F a)) (Symp.comap ι e) := by
  induction l generalizing e with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [ih (fun b hb => hop b (List.mem_cons_of_mem _ hb))]
    congr 1
    have : errStep op F e a = errStep (fun a => (op' a).map ι) F e a := by
      simp only [errStep, hop a List.mem_cons_self]
    rw [this, comap_errStep_map]

variable [Fintype Q]

omit [DecidableEq A] [DecidableEq Q] in
theorem comap_eq_zero_of_support {F : Symp Q F2} {S : Finset Q} (hF : Symp.support F ⊆ S)
    {κ : A → Q} (h : ∀ a, κ a ∉ S) : Symp.comap κ F = 0 := by
  funext s
  have hn : ∀ a, F (.inl (κ a)) = 0 ∧ F (.inr (κ a)) = 0 := fun a =>
    Symp.notMem_support.1 fun hm => h a (hF hm)
  rcases s with a | a
  · exact (hn a).1
  · exact (hn a).2

omit [DecidableEq A] in
/-- The restriction of the error to qubits that no operation touches does not change. -/
theorem comap_foldl_errStep_of_disjoint (op : α → Op Q) (F : α → Symp Q F2) (l : List α)
    {κ : A → Q} (h : ∀ a ∈ l, ∀ b, κ b ∉ (op a).support)
    (hF : ∀ a ∈ l, Symp.support (F a) ⊆ (op a).support) (e : Symp Q F2) :
    Symp.comap κ (l.foldl (errStep op F) e) = Symp.comap κ e := by
  induction l generalizing e with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
      (fun b hb => hF b (List.mem_cons_of_mem _ hb))]
    simp only [errStep, map_add, Op.comap_act_of_notMem _ (h a List.mem_cons_self),
      comap_eq_zero_of_support (hF a List.mem_cons_self) (h a List.mem_cons_self), add_zero]

end Fold

/-! ### Embedded sub-fragments -/

namespace Frag

variable {A Q : Type} [Fintype A] [DecidableEq A] [Fintype Q] [DecidableEq Q]

/-- **The flip at a location of an embedded sub-fragment.** Let the locations of `P'` sit in
`P` through `m`, with operations embedded along `ι`, and let the locations of `P` before
`m y` be a fixed prefix `pfx` followed by the image of the locations of `P'` before `y`. Then
the flip of `P` at `m y` is the flip of `P'` at `y`, with input the restriction of the error
accumulated over `pfx` and the restricted faults. -/
theorem flipIn_embed (P : Frag Q) (P' : Frag A) (ι : A ↪ Q) (m : P'.Loc → P.Loc)
    (hop : ∀ y, P.op (m y) = (P'.op y).map ι) (pfx : List P.Loc)
    (v : Symp Q F2) (F : P.Loc → Symp Q F2) (y : P'.Loc)
    (hpfx : P.order.takeWhile (fun x => decide (x ≠ m y)) =
      pfx ++ (P'.order.takeWhile fun x => decide (x ≠ y)).map m) :
    P.flipIn v F (m y) = P'.flipIn (Symp.comap ι (pfx.foldl (errStep P.op F) v))
      (fun y => Symp.comap ι (F (m y))) y := by
  rw [flipIn_eq, flipIn_eq, errBefore, hpfx, List.foldl_append, List.foldl_map,
    show (fun x y => errStep P.op F x (m y)) =
      errStep (fun y => P.op (m y)) (fun y => F (m y)) from rfl, hop, Op.bit_map, map_add,
    comap_foldl_errStep_map ι (fun y => P.op (m y)) P'.op _ _ (fun y _ => hop y)]
  rfl

omit [Fintype Q] in
/-- The restriction of the error after the locations of an embedded sub-fragment, in time
order, is the final error of the sub-fragment. -/
theorem comap_foldl_embed (P : Frag Q) (P' : Frag A) (ι : A ↪ Q) (m : P'.Loc → P.Loc)
    (hop : ∀ y, P.op (m y) = (P'.op y).map ι) (F : P.Loc → Symp Q F2) (e : Symp Q F2) :
    Symp.comap ι ((P'.order.map m).foldl (errStep P.op F) e) =
      P'.outFrame (Symp.comap ι e) (fun y => Symp.comap ι (F (m y))) := by
  rw [outFrame_eq, List.foldl_map,
    show (fun x y => errStep P.op F x (m y)) =
      errStep (fun y => P.op (m y)) (fun y => F (m y)) from rfl,
    comap_foldl_errStep_map ι (fun y => P.op (m y)) P'.op _ _ (fun y _ => hop y)]

end Frag

end FTQCLean.Tower
