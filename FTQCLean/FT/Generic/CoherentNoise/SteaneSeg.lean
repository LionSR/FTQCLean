/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.CoherentNoise.SteaneRuns

/-!
# The segments of the compiled circuits of the qubit family

Gottesman, Definition 10.6 and Section 15.8.3. In the compilation of the circuits of the qubit
family the segment of a location consists of its gadget and of one EC gadget on every block of the
location. The seven locations of the logical `X` in the gadget of a measurement act on different
qubits, so that their order does not matter; here the gadget of the Steane kit has another order.

## Main statements

* `MemEC.runOps_perm`: locations on disjoint qubits without measurements may be reordered.
* `SteaneKit.segOp_ec`, `SteaneKit.len_eq_glen`: the EC gadgets of a segment.
* `SteaneKit.runOps_gord`, `SteaneKit.runMem_gord`: the order of the locations of a gadget.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 10.6; Section 15.8.3, Lemma 15.7.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip BlockCode SteaneCh Kit

namespace MemEC

/-! ### Reordering -/

section Perm

variable {V R : Type} [Fintype V] [DecidableEq V]

/-- The operators of a run without measurements. -/
theorem runOps_of_noMeas : ∀ {l : List (Step V R)}, (∀ s ∈ l, s.1.NoMeas) → ∀ r,
    runOps l r = ((l.map fun s => s.1.sp s.2.1 r s.2.2).reverse).prod
  | [], _, _ => rfl
  | s :: l, h, r => by
    rw [runOps_cons, QOp.next_of_noMeas (h s List.mem_cons_self),
      runOps_of_noMeas fun s' hs' => h s' (List.mem_cons_of_mem _ hs'), List.map_cons,
      List.reverse_cons, List.prod_append, List.prod_singleton]

/-- The operators of two locations on disjoint qubits commute. -/
theorem commute_sp {a b : QOp V R} (h : Disjoint a.supp b.supp) (F F' : Prop) (r : R) (x y : F2) :
    Commute (a.sp F r x) (b.sp F' r y) :=
  Submodule.mul_comm_of_commute fun _ hN _ hN' =>
    (QOp.isSupportedOn_of_mem_sp hN).commute_of_disjoint (QOp.isSupportedOn_of_mem_sp hN') h

/-- **Locations on disjoint qubits without measurements may be run in any order.** -/
theorem runOps_perm {l l' : List (Step V R)} (hp : l.Perm l') (hm : ∀ s ∈ l, s.1.NoMeas)
    (hd : l.Pairwise fun s s' => Disjoint s.1.supp s'.1.supp) (r : R) :
    runOps l r = runOps l' r := by
  rw [runOps_of_noMeas hm, runOps_of_noMeas fun s hs => hm s (hp.mem_iff.2 hs)]
  refine ((List.reverse_perm _).trans ((hp.map _).trans (List.reverse_perm _).symm)).prod_eq' ?_
  rw [List.pairwise_reverse, List.pairwise_map]
  refine hd.imp fun {s s'} h => ?_
  exact (commute_sp (a := s'.1) (b := s.1) h.symm s'.2.1 s.2.1 r s'.2.2 s.2.2)

/-- A run through locations that may act trivially contains the identity. -/
theorem one_le_runOps : ∀ {l : List (Step V R)}, (∀ s ∈ l, ∀ r, 1 ≤ s.1.sp s.2.1 r s.2.2) →
    ∀ r, 1 ≤ runOps l r
  | [], _, _ => le_rfl
  | s :: _, h, r => (mul_one (1 : Submodule ℂ (Matrix (V → F2) (V → F2) ℂ))).symm.le.trans
      (mul_le_mul' (one_le_runOps (fun s' hs' => h s' (List.mem_cons_of_mem _ hs')) _)
        (h s List.mem_cons_self r))

end Perm

end MemEC

namespace SteaneKit

open MemEC MemTower PauliFrame.TInjection

variable {u : Prop} {Q : Type} [DecidableEq Q]

/-! ### The EC gadgets of a segment -/

/-- **The number of locations of a segment.** -/
theorem len_eq_glen (a : QK Q) (h : InjOK u a.op) :
    a.len = glen a h + (shOf a.op h).ar * 226 := by
  cases a with
  | prep _ => exact (by norm_num : 318 = 90 + 2 + 1 * 226)
  | cx _ _ => exact (by norm_num : 459 = 5 + 2 + 2 * 226)
  | measZ _ | measX _ => exact (by norm_num : 332 = 104 + 2 + 1 * 226)
  | inj _ => exact (by norm_num : 247 = 19 + 2 + 1 * 226)
  | _ => exact (by norm_num : 233 = 5 + 2 + 1 * 226)

/-- **The EC gadget of the `c`-th block of a location in its segment.** -/
theorem segOp_ec (a : QK Q) (h : InjOK u a.op) (hc : CxNe a.op) (c : Fin (shOf a.op h).ar) {i : ℕ}
    (hi : i < 226) :
    segOp a (glen a h + (c.val * 226 + i)) = ecK (posOf a.op h hc c) i := by
  have h1 : ∀ {k : ℕ} (c : Fin 1), k + (c.val * 226 + i) = k + i := fun c => by omega
  cases a with
  | cx q q' =>
    obtain ⟨c, h2⟩ := c
    have h2' : c < 2 := h2
    interval_cases c
    · exact (congrArg (segOp (.cx q q')) (by omega : 7 + (0 * 226 + i) = 7 + i)).trans
        (segOp_cx_ec q q' hi)
    · exact (congrArg (segOp (.cx q q')) (by omega : 7 + (1 * 226 + i) = 233 + i)).trans
        (segOp_cx_ec' q q')
  | prep q => exact (congrArg (segOp (.prep q)) (h1 c)).trans (segOp_prep_ec q)
  | had q => exact (congrArg (segOp (.had q)) (h1 c)).trans (segOp_had_ec q)
  | measZ q => exact (congrArg (segOp (.measZ q)) (h1 c)).trans (segMeas_ec QK.measZ q)
  | measX q => exact (congrArg (segOp (.measX q)) (h1 c)).trans (segMeas_ec QK.measX q)
  | pauli q f => exact (congrArg (segOp (.pauli q f)) (h1 c)).trans (segOp_pauli_ec q f)
  | phase q f => exact (congrArg (segOp (.phase q f)) (h1 c)).trans (segOp_phase_ec q f)
  | inj q => exact (congrArg (segOp (.inj q)) (h1 c)).trans (segOp_inj_ec q)

/-! ### The order of the locations of a gadget -/

/-- **The two orders of the locations of a gadget** differ only by a permutation of locations at
the end, without measurements and on different qubits. -/
theorem exists_gord_split (a : QK Q) (h : InjOK u a.op) : ∃ l l₁ l₂ : List ℕ,
    List.range (glen a h) = l ++ l₁ ∧ (List.range (glen a h)).map (gord a) = l ++ l₂ ∧
      l₂.Perm l₁ ∧ (∀ t ∈ l₂, (segOp a t).op.NoMeas) ∧
        l₂.Pairwise fun t t' => Disjoint (segOp a t).supp (segOp a t').supp := by
  have hm : ∀ (q : Q) (mk : Q × MQ → QK (Q × MQ)) (g : ℕ → ℕ),
      (∀ i, g i = if i < 99 then i else 99 + i % 7) → ∃ l l₁ l₂ : List ℕ,
        List.range 106 = l ++ l₁ ∧ (List.range 106).map g = l ++ l₂ ∧ l₂.Perm l₁ ∧
          (∀ t ∈ l₂, (segMeas mk q t).op.NoMeas) ∧
            l₂.Pairwise fun t t' => Disjoint (segMeas mk q t).supp (segMeas mk q t').supp := by
    intro q mk g hg
    have hs : ∀ i < 7, segMeas mk q (99 + i) =
        .pauli (q, dq (fin7 i)) fun m => (memDecQ m q, 0) := fun i hi => by
      rw [segMeas, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        Nat.add_sub_cancel_left]
    have hr : List.range 106 = List.range 99 ++ (List.range 7).map (99 + ·) :=
      List.range_add (n := 99) (m := 7)
    have h1 : (List.range 99).map g = List.range 99 :=
      (List.map_congr_left fun i hi =>
        (hg i).trans (ite_eq_left (List.mem_range.1 hi))).trans (List.map_id _)
    have h2 : ((List.range 7).map (99 + ·)).map g =
        [1, 2, 3, 4, 5, 6, 0].map (99 + ·) := by
      rw [List.map_map]
      have h3 : ∀ i ∈ List.range 7, (g ∘ (99 + ·)) i = 99 + (99 + i) % 7 := fun i _ =>
        (hg (99 + i)).trans (ite_eq_right (by omega))
      rw [List.map_congr_left h3]
      rfl
    refine ⟨List.range 99, (List.range 7).map (99 + ·), [1, 2, 3, 4, 5, 6, 0].map (99 + ·), hr,
      ?_, List.Perm.map _ (by decide), fun t ht => ?_, ?_⟩
    · rw [hr, List.map_append, h1, h2]
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ht
      have hi7 : i < 7 := (by decide : ∀ i ∈ [1, 2, 3, 4, 5, 6, 0], i < 7) i hi
      rw [hs i hi7]
      trivial
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem (R := fun i i' => i ≠ i') (fun {i i'} hi hi' hne => ?_)
        (by decide)
      have h7 : ∀ i ∈ [1, 2, 3, 4, 5, 6, 0], i < 7 := by decide
      rw [hs i (h7 i hi), hs i' (h7 i' hi')]
      refine disjoint_singleton.2 fun e => hne ?_
      have e' := congrArg Fin.val (dq_injective (Prod.ext_iff.1 e).2)
      rwa [fin7_val_of_lt (h7 i hi), fin7_val_of_lt (h7 i' hi')] at e'
  have hid : (∀ i, gord a i = i) → ∃ l l₁ l₂ : List ℕ,
      List.range (glen a h) = l ++ l₁ ∧ (List.range (glen a h)).map (gord a) = l ++ l₂ ∧
        l₂.Perm l₁ ∧ (∀ t ∈ l₂, (segOp a t).op.NoMeas) ∧
          l₂.Pairwise fun t t' => Disjoint (segOp a t).supp (segOp a t').supp := fun hg =>
    ⟨List.range (glen a h), [], [], (List.append_nil _).symm, by
      rw [List.append_nil, funext hg, List.map_id'], List.Perm.nil,
      fun t ht => absurd ht List.not_mem_nil, List.Pairwise.nil⟩
  cases a with
  | measZ q => exact hm q QK.measZ _ fun i => rfl
  | measX q => exact hm q QK.measX _ fun i => rfl
  | _ => exact hid fun _ => rfl

/-- The locations of a gadget in the two orders. -/
theorem perm_gord (a : QK Q) (h : InjOK u a.op) :
    ((List.range (glen a h)).map (gord a)).Perm (List.range (glen a h)) := by
  obtain ⟨l, l₁, l₂, h1, h2, h3, -⟩ := exists_gord_split a h
  rw [h2, h1]
  exact h3.append_left l

section Order

variable (a : QK Q) (h : InjOK u a.op) (F : ℕ → Prop) (b : ℕ → F2)

/-- **The memory after a gadget does not depend on the order.** -/
theorem runMem_gord (m : Q × MQ → F2) :
    runMem ((List.range (glen a h)).map fun i => ((segOp a (gord a i)).op, F (gord a i),
        b (gord a i))) m =
      runMem ((List.range (glen a h)).map fun t => ((segOp a t).op, F t, b t)) m := by
  obtain ⟨l, l₁, l₂, h1, h2, h3, h4, -⟩ := exists_gord_split a h
  have e : (List.range (glen a h)).map (fun i => ((segOp a (gord a i)).op, F (gord a i),
      b (gord a i))) = ((List.range (glen a h)).map (gord a)).map
        fun t => ((segOp a t).op, F t, b t) := by
    rw [List.map_map]
    rfl
  rw [e, h2, h1, List.map_append, List.map_append, runMem_append, runMem_append]
  refine (runMem_of_noMeas (fun s hs => ?_) _).trans (runMem_of_noMeas (fun s hs => ?_) _).symm
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
    exact h4 t ht
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
    exact h4 t (h3.mem_iff.2 ht)

/-- **The operators of the runs through a gadget do not depend on the order.** -/
theorem runOps_gord [Fintype Q] (m : Q × MQ → F2) :
    runOps ((List.range (glen a h)).map fun i => ((segOp a (gord a i)).op, F (gord a i),
        b (gord a i))) m =
      runOps ((List.range (glen a h)).map fun t => ((segOp a t).op, F t, b t)) m := by
  obtain ⟨l, l₁, l₂, h1, h2, h3, h4, h5⟩ := exists_gord_split a h
  have e : (List.range (glen a h)).map (fun i => ((segOp a (gord a i)).op, F (gord a i),
      b (gord a i))) = ((List.range (glen a h)).map (gord a)).map
        fun t => ((segOp a t).op, F t, b t) := by
    rw [List.map_map]
    rfl
  rw [e, h2, h1, List.map_append, List.map_append, runOps_append, runOps_append]
  refine congrArg (· * _) (runOps_perm (h3.map _) (fun s hs => ?_) ?_ _)
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
    exact h4 t ht
  · rw [List.pairwise_map]
    exact h5

end Order

end SteaneKit

end HilbertMB
