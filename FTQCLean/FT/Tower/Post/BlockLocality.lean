/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Gadgets.Locality
import FTQCLean.FT.Tower.Post.RecordMarginal

/-!
# The record flip of a block on fresh qubits

Let `B` be a block of the fragment `P` on fresh qubits (`FTQCLean.Tower.Frag.Block`): the
locations of `B` sit in `P` in time order, perform the operations of `B` on the image of its
qubits, and every other location of `P` before a location of the block acts away from those
qubits. Faults act on the qubits of their locations.

Then the error on the qubits of the block, just before a location of the block, is the error of
the standalone block before that location, with input the restriction of the input error and
the restricted faults of the block: the other locations before it neither touch nor deposit
errors on these qubits (Gottesman, Table 6.1). Hence the flip of the record of `P` at a location
of the block is the flip of the standalone block (`Frag.Block.flipIn_loc`, `Frag.Block.flip_loc`).
Together with `Frag.Block.recLaw_ne_zero`, the record of `P` restricted to the block, shifted by
the flip of `P`, is a fault-free record of the block shifted by the flip of the block
(`Frag.Block.restrict_add_flip`).

Unlike `Frag.flipIn_embed`, the other locations may be interleaved in time with the block.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 6.3
(Table 6.1); Delfosse–Paetznick, arXiv:2304.05943, Proposition 1; Aliferis–Gottesman–Preskill,
quant-ph/0504218, §3.

## Main statements

* `List.filter_takeWhile_ne`: filtering commutes with taking the elements before a selected one.
* `FTQCLean.Tower.Frag.Block.comap_foldl`: the restricted error along locations interleaved with
  the block.
* `FTQCLean.Tower.Frag.Block.flipIn_loc`, `FTQCLean.Tower.Frag.Block.flip_loc`: the flip at a
  location of the block.
* `FTQCLean.Tower.Frag.Block.restrict_add_flip`: fault-free records shifted by the flip restrict
  to fault-free records shifted by the flip.
-/

open Finset

/-- Taking the elements before a selected element `x` commutes with selecting. -/
theorem List.filter_takeWhile_ne {α : Type*} [DecidableEq α] (p : α → Bool) {x : α}
    (hx : p x = true) (L : List α) :
    (L.takeWhile fun a => decide (a ≠ x)).filter p =
      (L.filter p).takeWhile fun a => decide (a ≠ x) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    by_cases hax : a = x
    · subst hax
      simp [hx]
    · by_cases hpa : p a = true
      · simpa [hax, hpa] using ih
      · simpa [hax, hpa] using ih

namespace FTQCLean.Tower

namespace Frag

variable {Q QB : Type} [Fintype Q] [DecidableEq Q] [Fintype QB] [DecidableEq QB]

namespace Block

variable {P : Frag Q} {B : Frag QB} (H : P.Block B)

/-- **The restricted error along locations interleaved with the block.** Along a list of
locations of `P` whose locations outside the block act away from the qubits of the block, with
faults on the qubits of their locations, the error restricted to the qubits of the block evolves
by the locations of the block only. -/
theorem comap_foldl (F : P.Loc → Symp Q F2)
    (hF : ∀ l, Symp.support (F l) ⊆ (P.op l).support) :
    ∀ (L : List P.Loc) (M : List B.Loc) (e : Symp Q F2),
      (∀ a ∈ L, (∀ b, H.loc b ≠ a) → Disjoint (P.op a).support (univ.map H.qubit)) →
      L.filter (fun l => decide (∃ b, H.loc b = l)) = M.map H.loc →
      Symp.comap H.qubit (L.foldl (errStep P.op F) e) =
        M.foldl (errStep B.op fun y => Symp.comap H.qubit (F (H.loc y)))
          (Symp.comap H.qubit e)
  | [], M, e, _, hM => by
    have : M = [] := List.map_eq_nil_iff.1 hM.symm
    subst this
    rfl
  | a :: L, M, e, hdis, hM => by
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
      rw [comap_foldl F hF L M' _ (fun a ha => hdis a (List.mem_cons_of_mem _ ha)) hM',
        List.foldl_cons]
      congr 1
      simp only [errStep, map_add, H.op_loc, Op.comap_act_map]
    · rw [List.filter_cons, ite_eq_right (by simpa using ha)] at hM
      rw [comap_foldl F hF L M _ (fun a ha => hdis a (List.mem_cons_of_mem _ ha)) hM]
      congr 1
      push Not at ha
      have hd := hdis a List.mem_cons_self ha
      have hκ : ∀ q, H.qubit q ∉ (P.op a).support := fun q hq =>
        Finset.disjoint_left.1 hd hq (Finset.mem_map_of_mem _ (mem_univ q))
      simp only [errStep, map_add, Op.comap_act_of_notMem _ hκ,
        comap_eq_zero_of_support (hF a) hκ, add_zero]

omit [Fintype Q] [DecidableEq QB] in
/-- The locations of `P` before a location of the block, selected to the block, are the locations
of the block before it. -/
theorem filter_takeWhile (b : B.Loc) :
    (P.order.takeWhile fun x => decide (x ≠ H.loc b)).filter
        (fun l => decide (∃ b, H.loc b = l)) =
      (B.order.takeWhile fun x => decide (x ≠ b)).map H.loc := by
  rw [List.filter_takeWhile_ne _ (by simp), H.order_filter, List.takeWhile_map]
  congr 2
  funext x
  simp

omit [Fintype Q] [DecidableEq QB] in
/-- The locations of `P` outside the block that come before a location of the block act away
from the qubits of the block. -/
theorem disjoint_of_mem_takeWhile (b : B.Loc) {a : P.Loc}
    (ha : a ∈ P.order.takeWhile fun x => decide (x ≠ H.loc b)) (hab : ∀ b', H.loc b' ≠ a) :
    Disjoint (P.op a).support (univ.map H.qubit) := by
  obtain ⟨R, hR⟩ := List.eq_takeWhile_append_cons (P.mem_order (H.loc b))
  have hpw := H.fresh
  rw [hR, List.pairwise_append] at hpw
  exact hpw.2.2 a ha (H.loc b) List.mem_cons_self hab ⟨b, rfl⟩

/-- **The flip at a location of the block** is the flip of the standalone block, with input the
restriction of the input error and the restricted faults. -/
theorem flipIn_loc (v : Symp Q F2) (F : P.Loc → Symp Q F2)
    (hF : ∀ l, Symp.support (F l) ⊆ (P.op l).support) (b : B.Loc) :
    P.flipIn v F (H.loc b) =
      B.flipIn (Symp.comap H.qubit v) (fun y => Symp.comap H.qubit (F (H.loc y))) b := by
  rw [flipIn_eq, flipIn_eq, H.op_loc, Op.bit_map, map_add, errBefore, errBefore,
    H.comap_foldl F hF _ _ v (fun a ha hab => H.disjoint_of_mem_takeWhile b ha hab)
      (H.filter_takeWhile b)]

/-- **The flip of the faults at a location of the block** is the flip of the standalone block of
the restricted faults. -/
theorem flip_loc (F : P.Loc → Symp Q F2) (hF : ∀ l, Symp.support (F l) ⊆ (P.op l).support)
    (b : B.Loc) :
    P.flip F (H.loc b) = B.flip (fun y => Symp.comap H.qubit (F (H.loc y))) b := by
  rw [← flipIn_zero, ← flipIn_zero, H.flipIn_loc 0 F hF b, map_zero]

/-- **Records restrict to the block.** A fault-free record of `P` shifted by the flip of faults on
the qubits of their locations restricts to a fault-free record of the block shifted by the flip
of the restricted faults. -/
theorem restrict_add_flip (F : P.Loc → Symp Q F2)
    (hF : ∀ l, Symp.support (F l) ⊆ (P.op l).support) {s : P.Loc → F2} (hs : P.recLaw s ≠ 0) :
    ∃ s' : B.Loc → F2, B.recLaw s' ≠ 0 ∧
      (s + P.flip F) ∘ H.loc = s' + B.flip (fun y => Symp.comap H.qubit (F (H.loc y))) := by
  refine ⟨s ∘ H.loc, H.recLaw_ne_zero hs, funext fun b => ?_⟩
  simp only [Function.comp_apply, Pi.add_apply, H.flip_loc F hF b]

end Block

end Frag

end FTQCLean.Tower
