/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Gadgets.Locality
import FTQCLean.FT.Tower.Gadgets.Noiseless.LocOp

/-!
# Wait locations inserted after their owners

In Gottesman's model a wait is a location, faulty like every other one (`arXiv:1310.2984v3`,
l.95). This file inserts wait locations into a fragment: every wait `w` of a finite type `W` has
an owner `own w`, a location of the fragment, and acts on a qubit `wq w` of the owner; in the
order of the padded fragment the waits of a location come directly after it, in nondecreasing
order of a key `key : W → ℕ` (`Frag.padAfter`, `Frag.pairwise_waitsOf`). The key is the time step
of a wait when the waits fill the idle slots of a schedule
(`FTQCLean/FT/Tower/Scheduling/Sched.lean`).

A wait is the identity, so a Pauli fault at a wait on the qubit `q` is the same Pauli operator
injected on `q` right after the owner. The faults of the padded fragment are therefore absorbed
into faults of the original fragment (`Frag.absorb`: the fault of a location plus the faults of
its waits): the flip of the record, the final error and the admissibility of the faults are
those of the absorbed faults, and the record law of the padded fragment is that of the original
one, the waits recording `0`. Read through the map `Sum.elim id own`, a fault set of the padded
fragment with a local stochastic law of rate `p` gives a fault set of the original fragment with
a local stochastic law of rate `k p`, where `k` is the largest fibre of the map, one more than
the largest number of waits of one location (`SmallSetFlip.IsLocalStochasticSet.image`,
`BadFamily.pull` in `FT/Tower/Scheduling/PadWaitsNoise.lean`). So the threshold is divided by `k`.

A wait placed directly after its owner is the same as a wait at a later time step on the same
qubit only when no location acts on that qubit in between. Placing waits at time steps is a
matter of a schedule of the fragment, which this file does not consider; the padding here does
not by itself give a circuit with a wait at every idle qubit and time step.

## Main definitions

* `FTQCLean.Tower.Frag.waitsOf`: the waits of a location, in nondecreasing order of the key.
* `FTQCLean.Tower.Frag.padAfter`: the fragment with the waits inserted after their owners.
* `FTQCLean.Tower.Frag.absorb`: the faults of the padded fragment absorbed into its owners.

## Main statements

* `FTQCLean.Tower.Frag.adm_absorb`: admissible faults absorb to admissible faults on the image
  of the fault path.
* `FTQCLean.Tower.Frag.outFrame_padAfter`: the final error of the padded fragment.
* `FTQCLean.Tower.Frag.flipIn_padAfter`, `FTQCLean.Tower.Frag.flip_padAfter`: the flip of the
  padded fragment, for owners that are not measurements.
* `FTQCLean.Tower.Frag.card_fibre_absorb`: the fibre of `Sum.elim id own` over a location has one
  point more than the number of its waits.
* `FTQCLean.Tower.Frag.locOp_padAfter`, `FTQCLean.Tower.Frag.recLaw_padAfter`: the branch
  operator and the record law of the padded fragment;
  `FTQCLean.Tower.Frag.recLaw_padAfter_ne_zero`: a record of positive probability records `0` at
  every wait.
-/

open Finset

namespace FTQCLean.Tower

namespace Frag

section PadAfter

variable {Q : Type} (P : Frag Q) (W : Type) [Fintype W] [DecidableEq W] (own : W → P.Loc)
  (wq : W → Q) (key : W → ℕ)

/-- The waits of the location `l`, listed in nondecreasing order of `key` (a merge sort of the
list of the waits owned by `l`). -/
noncomputable def waitsOf (l : P.Loc) : List W :=
  (univ.filter fun w => own w = l).toList.mergeSort fun a b => decide (key a ≤ key b)

omit [DecidableEq W] in
variable {P W own key} in
/-- The waits of `l` are the waits owned by `l`. -/
@[simp] theorem mem_waitsOf {l : P.Loc} {w : W} : w ∈ P.waitsOf W own key l ↔ own w = l := by
  simp [waitsOf]

omit [DecidableEq W] in
/-- The waits of a location are listed without repetition. -/
theorem nodup_waitsOf (l : P.Loc) : (P.waitsOf W own key l).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.2 (nodup_toList _)

omit [DecidableEq W] in
/-- The waits of a location are listed in nondecreasing order of `key`. -/
theorem pairwise_waitsOf (l : P.Loc) :
    (P.waitsOf W own key l).Pairwise fun a b => key a ≤ key b :=
  (List.pairwise_mergeSort (fun _ _ _ hab hbc => by simp at hab hbc ⊢; omega)
    (fun a b => by simpa using le_total (key a) (key b)) _).imp (by simp)

omit [DecidableEq W] in
/-- The sum of a function over the waits of a location is its sum over the waits it owns. -/
theorem sum_map_waitsOf {M : Type} [AddCommMonoid M] (f : W → M) (l : P.Loc) :
    ((P.waitsOf W own key l).map f).sum = ∑ w with own w = l, f w := by
  rw [waitsOf, ((List.mergeSort_perm _ _).map f).sum_eq, sum_map_toList]

/-- **Waits inserted after their owners** (Gottesman, `arXiv:1310.2984v3`, l.95: a wait is a
location). The locations are those of `P` (`inl`) and the waits (`inr`); the wait `w` acts on the
qubit `wq w`, and the waits of a location come directly after it, in nondecreasing order of
`key` (`waitsOf`). -/
noncomputable abbrev padAfter : Frag Q where
  Loc := P.Loc ⊕ W
  op
    | .inl l => P.op l
    | .inr w => ⟨.wait, ⟨fun _ => wq w, fun a b _ => Subsingleton.elim (α := Fin 1) a b⟩⟩
  order := P.order.flatMap fun l => .inl l :: (P.waitsOf W own key l).map .inr
  nodup := by
    refine List.nodup_flatMap.2 ⟨fun l _ => ?_, P.nodup.imp fun {l l'} hne x hx hx' => ?_⟩
    · refine List.nodup_cons.2 ⟨fun h => ?_, (P.nodup_waitsOf W own key l).map Sum.inr_injective⟩
      obtain ⟨_, _, h⟩ := List.mem_map.1 h
      exact Sum.inr_ne_inl h
    · rcases List.mem_cons.1 hx with rfl | hx
      · rcases List.mem_cons.1 hx' with h | h
        · exact hne (Sum.inl_injective h)
        · obtain ⟨_, _, h⟩ := List.mem_map.1 h
          exact Sum.inr_ne_inl h
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
        rcases List.mem_cons.1 hx' with h | h
        · exact Sum.inr_ne_inl h
        · obtain ⟨w', hw', hww⟩ := List.mem_map.1 h
          rw [Sum.inr_injective hww] at hw'
          exact hne ((mem_waitsOf.1 hw).symm.trans (mem_waitsOf.1 hw'))
  mem_order
    | .inl l => List.mem_flatMap.2 ⟨l, P.mem_order l, List.mem_cons_self⟩
    | .inr w => List.mem_flatMap.2 ⟨own w, P.mem_order _, List.mem_cons_of_mem _
        (List.mem_map_of_mem (mem_waitsOf.2 rfl))⟩

/-- **Faults absorbed into their owners**: the fault of a location plus the faults of its
waits. -/
def absorb (F' : P.Loc ⊕ W → Symp Q F2) (l : P.Loc) : Symp Q F2 :=
  F' (.inl l) + ∑ w with own w = l, F' (.inr w)

omit [DecidableEq W] in
/-- Without faults there is nothing to absorb. -/
@[simp] theorem absorb_zero : P.absorb W own 0 = 0 :=
  funext fun l => by simp [absorb]

omit [DecidableEq W] in
variable {W} in
/-- **The fibres of the absorbing map**: the locations of the padded fragment absorbed into the
location `l` are `l` itself and its waits. -/
theorem card_fibre_absorb (l : P.Loc) :
    #{b | Sum.elim id own b = l} = #{w | own w = l} + 1 := by
  have e : (univ.filter fun b => Sum.elim id own b = l) =
      ({l} : Finset P.Loc).disjSum (univ.filter fun w => own w = l) := by
    ext b
    classical
    rcases b with b | b <;> simp
  rw [e, card_disjSum, card_singleton, add_comm]

variable [Fintype Q] [DecidableEq Q]

omit [Fintype Q] in
/-- Propagation through waits adds their faults. -/
theorem foldl_errStep_waits (F' : P.Loc ⊕ W → Symp Q F2) (ws : List W) (e : Symp Q F2) :
    (ws.map Sum.inr).foldl (errStep (P.padAfter W own wq key).op F') e =
      e + (ws.map fun w => F' (.inr w)).sum := by
  induction ws generalizing e with
  | nil => simp
  | cons w ws ih =>
    rw [List.map_cons, List.foldl_cons, ih, List.map_cons, List.sum_cons, ← add_assoc]
    rfl

omit [Fintype Q] in
/-- Propagation through the padded locations of a list of locations is propagation through the
locations with the absorbed faults. -/
theorem foldl_errStep_padAfter (F' : P.Loc ⊕ W → Symp Q F2) (L : List P.Loc) (e : Symp Q F2) :
    (L.flatMap fun l => .inl l :: (P.waitsOf W own key l).map .inr).foldl
        (errStep (P.padAfter W own wq key).op F') e =
      L.foldl (errStep P.op (P.absorb W own F')) e := by
  induction L generalizing e with
  | nil => rfl
  | cons l L ih =>
    rw [List.flatMap_cons, List.foldl_append, List.foldl_cons, foldl_errStep_waits, ih,
      List.foldl_cons]
    congr 1
    rw [sum_map_waitsOf, errStep, errStep, absorb, add_assoc]

/-- **The final error of the padded fragment** is the final error of the fragment with the
absorbed faults. -/
theorem outFrame_padAfter (v : Symp Q F2) (F' : P.Loc ⊕ W → Symp Q F2) :
    (P.padAfter W own wq key).outFrame v F' = P.outFrame v (P.absorb W own F') := by
  rw [outFrame_eq, outFrame_eq]
  exact P.foldl_errStep_padAfter W own wq key F' P.order v

/-- **The flip of the padded fragment**: on a location of the fragment the flip with the
absorbed faults, and `0` on a wait, provided no owner is a measurement (a fault at a measurement
is injected before it, so a later wait cannot be absorbed into it). -/
theorem flipIn_padAfter (hm : ∀ w, ¬ (P.op (own w)).kind.IsMeas) (v : Symp Q F2)
    (F' : P.Loc ⊕ W → Symp Q F2) :
    (P.padAfter W own wq key).flipIn v F' = Sum.elim (P.flipIn v (P.absorb W own F')) 0 := by
  funext x
  rcases x with l | w
  · obtain ⟨B, hB⟩ := List.eq_takeWhile_append_cons (P.mem_order l)
    set A := P.order.takeWhile fun x => decide (x ≠ l)
    have hord : (P.padAfter W own wq key).order =
        A.flatMap (fun l => .inl l :: (P.waitsOf W own key l).map .inr) ++
          Sum.inl l :: ((P.waitsOf W own key l).map Sum.inr ++
            B.flatMap fun l => .inl l :: (P.waitsOf W own key l).map .inr) := by
      change P.order.flatMap _ = _
      conv_lhs => rw [hB]
      simp
    have hnot : Sum.inl l ∉ A.flatMap fun l => .inl l :: (P.waitsOf W own key l).map .inr := by
      intro h
      obtain ⟨a, ha, h⟩ := List.mem_flatMap.1 h
      rcases List.mem_cons.1 h with h | h
      · exact List.not_mem_takeWhile_ne _ _ (Sum.inl_injective h ▸ ha)
      · obtain ⟨_, _, h⟩ := List.mem_map.1 h
        exact Sum.inr_ne_inl h
    have hbefore : (P.padAfter W own wq key).errBefore v F' (.inl l) =
        P.errBefore v (P.absorb W own F') l := by
      rw [errBefore, List.takeWhile_ne_of_eq_append hord hnot, foldl_errStep_padAfter]
      rfl
    rw [flipIn_eq, hbefore, Sum.elim_inl, flipIn_eq]
    by_cases hl : (P.op l).kind.IsMeas
    · have h0 : ∑ w with own w = l, F' (.inr w) = 0 := sum_eq_zero fun w hw => by
        refine absurd ?_ (hm w)
        rw [(mem_filter.1 hw).2]
        exact hl
      congr 2
      rw [absorb, h0, add_zero]
    · rw [Op.bit_of_not_isMeas hl]
      exact (Op.bit_of_not_isMeas hl _).symm
  · rw [flipIn_eq]
    rfl

/-- **The flip of the padded fragment** caused by faults: the flip of the absorbed faults on the
locations of the fragment and `0` on the waits, for owners that are not measurements. -/
theorem flip_padAfter (hm : ∀ w, ¬ (P.op (own w)).kind.IsMeas) (F' : P.Loc ⊕ W → Symp Q F2) :
    (P.padAfter W own wq key).flip F' = Sum.elim (P.flip (P.absorb W own F')) 0 := by
  rw [← flipIn_zero, flipIn_padAfter P W own wq key hm, flipIn_zero]

omit [DecidableEq Q] in
/-- The support of a sum of symplectic vectors lies in every set containing the support of every
summand. -/
private theorem support_sum_subset {ι : Type} (s : Finset ι) (v : ι → Symp Q F2)
    {T : Finset Q} (h : ∀ i ∈ s, Symp.support (v i) ⊆ T) :
    Symp.support (∑ i ∈ s, v i) ⊆ T := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact (Symp.support_add_subset _ _).trans (union_subset (h i (mem_insert_self i s))
      (ih fun j hj => h j (mem_insert_of_mem hj)))

variable {key} in
/-- **Absorbed faults are admissible**: faults of the padded fragment on the fault path `Φ'`
acting on the qubits of their locations absorb to faults of the fragment on the image of `Φ'`
under `Sum.elim id own`, acting on the qubits of their locations, when every wait acts on a qubit
of its owner. -/
theorem adm_absorb (hq : ∀ w, wq w ∈ (P.op (own w)).support) {Φ' : Finset (P.Loc ⊕ W)}
    {F' : P.Loc ⊕ W → Symp Q F2} (h : (P.padAfter W own wq key).Adm Φ' F') :
    P.Adm (Φ'.image (Sum.elim id own)) (P.absorb W own F') := by
  refine ⟨fun l hl => ?_, fun l => ?_⟩
  · have h0 : ∑ w with own w = l, F' (.inr w) = 0 := sum_eq_zero fun w hw =>
      h.1 (.inr w) fun h' => hl (mem_image.2 ⟨_, h', (mem_filter.1 hw).2⟩)
    rw [absorb, h.1 (.inl l) fun h' => hl (mem_image.2 ⟨_, h', rfl⟩), h0, add_zero]
  · refine (Symp.support_add_subset _ _).trans (union_subset (h.2 (.inl l))
      (support_sum_subset _ _ fun w hw x hx => ?_))
    obtain ⟨a, -, rfl⟩ := mem_map.1 (h.2 (.inr w) hx)
    rw [← (mem_filter.1 hw).2]
    exact hq w

open Noiseless in
/-- **The branch operator of a record of the padded fragment** (Gottesman, `arXiv:1310.2984v3`,
l.95: a wait is a location, the identity): `0` unless every wait records `0`, and otherwise the
branch operator of its part on the locations of the fragment. -/
theorem locOp_padAfter (s : P.Loc ⊕ W → F2) :
    (P.padAfter W own wq key).locOp s =
      if ∀ w, s (.inr w) = 0 then P.locOp fun l => s (.inl l) else 0 := by
  split_ifs with hs
  · have hL : ∀ L : List P.Loc,
        ((L.flatMap fun l => .inl l :: (P.waitsOf W own key l).map .inr).map fun x =>
          instrMat ((P.padAfter W own wq key).op x).instr (s x)).reverse.prod =
        (L.map fun l => instrMat (P.op l).instr (s (.inl l))).reverse.prod := by
      intro L
      induction L with
      | nil => rfl
      | cons l L ih =>
        have hw : (((P.waitsOf W own key l).map Sum.inr).map fun x =>
            instrMat ((P.padAfter W own wq key).op x).instr (s x)).reverse.prod = 1 := by
          refine List.prod_eq_one fun x hx => ?_
          obtain ⟨_, hy, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hx)
          obtain ⟨w, -, rfl⟩ := List.mem_map.1 hy
          simp [hs w, instrMat, Op.instr, CliffordGate.toMatrix]
        rw [List.flatMap_cons, List.map_append, List.reverse_append, List.prod_append, ih,
          List.map_cons, List.reverse_cons, List.prod_append, hw, one_mul, List.map_cons,
          List.reverse_cons, List.prod_append]
    exact hL P.order
  · push Not at hs
    obtain ⟨w, hw⟩ := hs
    refine List.prod_eq_zero (List.mem_reverse.2 (List.mem_map.2
      ⟨.inr w, (P.padAfter W own wq key).mem_order _, ?_⟩))
    simp [hw, instrMat, Op.instr]

/-- **The record law of the padded fragment**: a record has probability `0` unless every wait
records `0`, and otherwise the probability of its part on the locations of the fragment. -/
theorem recLaw_padAfter (s : P.Loc ⊕ W → F2) :
    (P.padAfter W own wq key).recLaw s =
      if ∀ w, s (.inr w) = 0 then P.recLaw fun l => s (.inl l) else 0 := by
  rw [recLaw_eq_vecNormSq, locOp_padAfter]
  split_ifs
  · exact (P.recLaw_eq_vecNormSq _).symm
  · simp

/-- **A record of the padded fragment of positive probability** (`Frag.recLaw_padAfter`): its
part on the locations of the fragment has positive probability, and every wait records `0`. -/
theorem recLaw_padAfter_ne_zero {s : P.Loc ⊕ W → F2}
    (hs : (P.padAfter W own wq key).recLaw s ≠ 0) :
    P.recLaw (s ∘ Sum.inl) ≠ 0 ∧ ∀ w, s (.inr w) = 0 := by
  rw [recLaw_padAfter] at hs
  split_ifs at hs with h
  · exact ⟨hs, h⟩
  · exact absurd rfl hs

end PadAfter

end Frag

end FTQCLean.Tower
