/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.CoherentNoise.SteaneGadget
import FTQCLean.FT.Generic.Kit.DistSpec

/-!
# The runs through the gadgets of the Steane kit are runs of the locations of the qubit family

Gottesman, Definitions 10.5, 10.6 and Section 15.8.3. In the circuit compiled with the Steane kit
the memory is the memory of the circuit together with one slot for every qubit; in the compilation
of the circuits of the qubit family only the slots are kept, and the memory of the circuit is
decoded from the slots of the data qubits. The runs through a gadget of the kit, and through an
error-correction gadget, are the runs through the locations of the qubit family that make up the
gadget: the operators agree, and the two memories stay related in this way.

## Main definitions

* `SteaneKit.piM`: the memory of the circuit compiled with the kit, read off the slots.
* `SteaneKit.gst`, `SteaneKit.est`: the runs through the locations of a gadget and of an EC gadget.

## Main statements

* `SteaneKit.ops_gadL_eq`, `SteaneKit.memL_gadL_eq`: the gadgets of the locations.
* `SteaneKit.ops_ecL_eq`, `SteaneKit.memL_ecL_eq`: the EC gadgets.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definitions 10.5, 10.6; Section 15.8.3, Lemma 15.7.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip BlockCode SteaneCh Kit

/-! ### The scratch after a gadget -/

namespace Kit

section Scratch

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {W Sc Rb : Type}
  [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb] (K : Kit A A W Sc Rb)
  {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B] (C : ACircuit A n B M Out)
  (v : ∀ x, A.Ov ((K.cdata C).sh x))

/-- The scratch of the blocks of a location after its gadget. -/
theorem memL_gadL_snd (j : Fin (n + 2)) (m : M × (B → Sc)) :
    (fun c => ((K.cdata C).memL v (K.gadL C j) m).2 (C.prog.pos j c)) =
      (K.gadAt (C.prog.sh j) (C.prog.sel j m.1)).data.memL (fun i => v (.inl ⟨j, i⟩))
        (List.finRange _) fun c => m.2 (C.prog.pos j c) := by
  have h := (K.foldl_take_gad C j (fun i => v (.inl ⟨j, i⟩)) m _ le_rfl).2
  unfold Prog.runTo at h
  rw [List.take_of_length_le List.length_finRange.le] at h
  unfold LocData.memL gadL
  rw [List.foldl_map]
  exact h

/-- A gadget keeps the scratch of the other blocks. -/
theorem memL_gadL_snd_of_notMem {j : Fin (n + 2)} {b : B} (hb : b ∉ C.blk j) (m : M × (B → Sc)) :
    ((K.cdata C).memL v (K.gadL C j) m).2 b = m.2 b := by
  unfold gadL
  generalize List.finRange (K.ng (C.prog.sh j) + 2) = l
  induction l generalizing m with
  | nil => rfl
  | cons i l ih =>
    refine (ih _).trans (Function.extend_apply' _ _ _ ?_)
    rintro ⟨c, rfl⟩
    exact hb (mem_map_of_mem _ (mem_univ c))

/-- An EC gadget updates the scratch of its block. -/
theorem memL_ecL_snd (k : Layout.ULink C.blk) (m : M × (B → Sc)) :
    ((K.cdata C).memL v (K.ecL C k) m).2 = Function.update m.2 k.val.2
      (K.ec.data.memL (fun i => v (.inr (k, i))) (List.finRange _) (m.2 k.val.2)) := by
  unfold ecL
  generalize List.finRange (K.ne + 2) = l
  induction l generalizing m with
  | nil => exact (Function.update_eq_self _ _).symm
  | cons i l ih =>
    refine (ih _).trans ?_
    change Function.update (Function.update m.2 k.val.2 _) k.val.2
      (K.ec.data.memL _ l (Function.update m.2 k.val.2 _ k.val.2)) = _
    rw [Function.update_idem, Function.update_self]
    rfl

end Scratch

end Kit

namespace SteaneKit

open MemEC MemTower PauliFrame.TInjection

variable {u : Prop} {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **The memory of the circuit compiled with the Steane kit, read off the slots of the qubits**:
the memory of the circuit is decoded from the slots of the data qubits. -/
def piM (m : Q × MQ → F2) : (Q → F2) × (Q → MQ → F2) := (memDecQ m, fun q w => m (q, w))

/-! ### One gadget -/

section Gadget

variable (a : QK Q) (h : InjOK u a.op) (hc : CxNe a.op) (F : Fin (glen a h) → Prop)
  (v : ∀ i : Fin (glen a h), (gshS (shOf a.op h) i.val).Ov)

/-- **The run through the gadget of a location**, as a run of locations of the qubit family. -/
noncomputable def gst : List (Step (Q × MQ) (Q × MQ → F2)) :=
  (List.finRange (glen a h)).map fun i => ((segOp a (gord a i.val)).op, F i, ovb _ (v i))

/-- The locations of a gadget keep the parameter beside the slots. -/
theorem next_gq_fst (σ : SSh u) (i : ℕ) (r : GM σ) (x : F2) : ((gq σ i).next r x).1 = r.1 := by
  have hw : ∀ (P V : Type) (a : QOp V (V → F2)) (r : P × (V → F2)),
      ((wrap a).next r x).1 = r.1 := fun P V a r => by cases a <;> rfl
  have hm : ∀ (P : Type) (b : Bool) (r : P × (Fin 1 × MQ → F2)),
      ((measG b i).next r x).1 = r.1 := fun P b r => by
    unfold measG
    split_ifs
    · exact hw _ _ _ r
    · exact hw _ _ _ r
    · rfl
  cases σ with
  | prep => exact hw _ _ _ r
  | measZ => exact hm _ _ r
  | measX => exact hm _ _ r
  | inj _ => exact hw _ _ _ r
  | _ => rfl

variable (hu : ¬ u)

omit [Fintype Q] in
include hu in
/-- The steps of the gadget of the kit are placed on the blocks of the location. -/
theorem forall₂_gst : List.Forall₂
    (fun s s' => s.1.IsPlaced (gemb a h hc) (grd a h hc) s'.1 ∧ s'.2 = s.2)
    ((List.finRange (glen a h)).map fun i => (gq (shOf a.op h) i.val, F i, ovb _ (v i)))
    (gst a h F v) := by
  unfold gst
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  exact fun i _ => ⟨isPlaced_gq hu h hc i.isLt, rfl⟩

/-- The scratch of the blocks of a location. -/
def gsc (m : Q × MQ → F2) : Fin (shOf a.op h).ar → MQ → F2 := fun c w => m (posOf a.op h hc c, w)

/-- The update of the scratch by a location of a gadget. -/
theorem unc_gupdS (σ : SSh u) (i : ℕ) (p : σ.P) (s : Fin σ.ar → MQ → F2) (v : (gshS σ i).Ov) :
    (p, unc (gupdS σ i p s v)) = (gq σ i).next (p, unc s) (ovb _ v) := by
  have e := updOf_eq_next (gq σ i) (injOK_gq σ i) (p, unc s) v
  have h1 : (p, unc (gupdS σ i p s v)) = updOf (gq σ i) (injOK_gq σ i) (p, unc s) v :=
    Prod.ext ((congrArg Prod.fst e).trans (next_gq_fst σ i _ _)).symm rfl
  exact h1.trans e

omit [Fintype Q] in
include hu in
/-- **The scratch after a gadget of the kit.** -/
theorem memL_gadProg (m : Q × MQ → F2) :
    (gadProg (shOf a.op h) (selOf a.op h (memDecQ m))).data.memL v (List.finRange _)
      (gsc a h hc m) = gsc a h hc (runMem (gst a h F v) m) := by
  have h1 := memL_eq_runMem (D := (gadProg (shOf a.op h) (selOf a.op h (memDecQ m))).data)
    (q := fun i => gq (shOf a.op h) i.val)
    (fun s => (selOf a.op h (memDecQ m), unc s))
    (fun i s v => unc_gupdS _ _ _ s v) F v (List.finRange _) (gsc a h hc m)
  have h2 := runMem_placed (forall₂_gst a h hc F v hu) m
  have h3 := congrArg Prod.snd (h1.trans h2.symm)
  exact funext fun c => funext fun w => congrFun h3 (c, w)

include hu in
/-- **The operators of the runs through a gadget of the kit**, placed on the blocks of the
location. -/
theorem ops_gadProg (m : Q × MQ → F2) :
    ((gadProg (shOf a.op h) (selOf a.op h (memDecQ m))).data.ops F v (List.finRange _)
      (gsc a h hc m)).map (liftA (gemb a h hc)).toLinearMap = runOps (gst a h F v) m := by
  have h1 := ops_eq_runOps (D := (gadProg (shOf a.op h) (selOf a.op h (memDecQ m))).data)
    (q := fun i => gq (shOf a.op h) i.val)
    (fun s => (selOf a.op h (memDecQ m), unc s))
    (fun i s F v => locSp_shOf (gq (shOf a.op h) i.val) (injOK_gq _ _) (cxNe_gq _ _) F _ v)
    (fun i s v => unc_gupdS _ _ _ s v) F v (List.finRange _) (gsc a h hc m)
  exact (congrArg _ h1).trans (runOps_placed (forall₂_gst a h hc F v hu) m).1.symm

omit [Fintype Q] in
include hu hc in
/-- A gadget keeps the slots of the other blocks. -/
theorem runMem_gst_of_notMem {x : Q × MQ} (hx : x.1 ∉ a.supp) (m : Q × MQ → F2) :
    runMem (gst a h F v) m x = m x := by
  refine runMem_apply_of_notMem (fun i : Fin (glen a h) => segOp a (gord a i.val)) F _
    (fun i _ hi => hx ?_) m
  have h1 := QK.wr_subset_supp _ hi
  rw [QK.supp, (isPlaced_gq hu h hc i.isLt).supp] at h1
  obtain ⟨y, -, rfl⟩ := mem_map.1 h1
  have h2 : posOf a.op h hc y.1 ∈ univ.map (posOf a.op h hc) := mem_map_of_mem _ (mem_univ _)
  rwa [map_posOf] at h2

omit [Fintype Q] in
include hu in
/-- **The decoded memory after a gadget**: the location updates the decoded memory with the outcome
read off the scratch after its gadget. -/
theorem memDecQ_runMem_gst (m : Q × MQ → F2) :
    memDecQ (runMem (gst a h F v) m) =
      a.op.next (memDecQ m) (ovb _ (finS _ (gsc a h hc (runMem (gst a h F v) m)))) := by
  have key : (∀ i < glen a h, ∀ x ∈ (segOp a (gord a i)).wr, ∀ j, x.2 ≠ dq j) →
      memDecQ (runMem (gst a h F v) m) = memDecQ m := fun hw =>
    funext fun q => congrArg decodeBit (funext fun j =>
      runMem_apply_of_notMem (x := (q, dq j)) (fun i : Fin (glen a h) => segOp a (gord a i.val)) F _
        (fun i _ hi => hw i.val i.isLt _ hi j rfl) m)
  have hmeas : ∀ q, (∀ q' ≠ q, q' ∉ a.supp) → memDecQ (runMem (gst a h F v) m) =
      Function.update (memDecQ m) q (memDecQ (runMem (gst a h F v) m) q) := fun q hq =>
    funext fun q' => by
      by_cases he : q' = q
      · subst he
        exact (Function.update_self (β := fun _ => F2) _ _ _).symm
      · refine Eq.trans (b := memDecQ m q') ?_
          (Function.update_of_ne (β := fun _ => F2) he _ (memDecQ m)).symm
        exact congrArg decodeBit (funext fun j =>
          runMem_gst_of_notMem a h hc F v hu (x := (q', dq j)) (hq q' he) m)
  cases a with
  | prep q =>
    refine key fun i hi x hx => ?_
    have h1 : segOp (QK.prep q) i = vK q i := ite_eq_left hi
    exact (vK_wr q i x (h1 ▸ hx)).2
  | had q =>
    refine key fun i hi x hx => ?_
    have h1 : segOp (QK.had q) i = .had (q, dq (fin7 i)) := ite_eq_left hi
    have h2 := congrArg QK.wr h1
    exact absurd (h2.subset hx) (notMem_empty x)
  | cx q q' =>
    refine key fun i hi x hx => ?_
    have h1 : segOp (QK.cx q q') i = .cx (q, dq (fin7 i)) (q', dq (fin7 i)) := ite_eq_left hi
    have h2 := congrArg QK.wr h1
    exact absurd (h2.subset hx) (notMem_empty x)
  | measZ q => exact hmeas q fun q' he hq' => he (mem_singleton.1 hq')
  | measX q => exact hmeas q fun q' he hq' => he (mem_singleton.1 hq')
  | pauli q f =>
    refine key fun i hi x hx => ?_
    have h1 : segOp (QK.pauli q f) i = .pauli (q, dq (fin7 i)) (f ∘ memDecQ) := ite_eq_left hi
    have h2 := congrArg QK.wr h1
    exact absurd (h2.subset hx) (notMem_empty x)
  | phase q f =>
    refine key fun i hi x hx => ?_
    have h1 : segOp (QK.phase q f) i = .phase (q, dq (fin7 i)) (fun m => -f (memDecQ m)) :=
      ite_eq_left hi
    have h2 := congrArg QK.wr h1
    exact absurd (h2.subset hx) (notMem_empty x)
  | inj q => exact absurd h hu

end Gadget

/-! ### One EC gadget -/

section EC

variable (q : Q) (F : Fin (224 + 2) → Prop)
  (v : ∀ i : Fin (224 + 2), (alphabet u).Ov ((ecProg u).sh i)) (l : List (Fin (224 + 2)))

/-- **The run through the EC gadget of a block**, as a run of locations of the qubit family. -/
noncomputable def est : List (Step (Q × MQ) (Q × MQ → F2)) :=
  l.map fun i => ((ecK q i.val).op, F i, ovb _ (v i))

omit [Fintype Q] in
theorem forall₂_est : List.Forall₂
    (fun s s' => s.1.IsPlaced (blkEmb MQ q) (fun m => m ∘ blkEmb MQ q) s'.1 ∧ s'.2 = s.2)
    (l.map fun i => (ecQ i.val, F i, ovb _ (v i))) (est q F v l) := by
  unfold est
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  exact fun i _ => ⟨isPlaced_ecQ q i.val, rfl⟩

omit [Fintype Q] in
/-- **The scratch after an EC gadget of the kit.** -/
theorem memL_ecProg (m : Q × MQ → F2) :
    (ecProg u).data.memL v l (fun w => m (q, w)) =
      fun w => runMem (est q F v l) m (q, w) :=
  (memL_eq_runMem (D := (ecProg u).data) (q := fun i => ecQ i.val) id
    (fun i s v => updOf_eq_next (ecQ i.val) (injOK_ecQ _) s v) F v l _).trans
    (runMem_placed (forall₂_est q F v l) m).symm

/-- **The operators of the runs through an EC gadget of the kit**, placed on the block. -/
theorem ops_ecProg (m : Q × MQ → F2) :
    ((ecProg u).data.ops F v l fun w => m (q, w)).map
      (liftA (blkEmb MQ q)).toLinearMap = runOps (est q F v l) m :=
  (congrArg _ (ops_eq_runOps (D := (ecProg u).data) (q := fun i => ecQ i.val) id
    (fun i s F v => locSp_shOf (ecQ i.val) (injOK_ecQ _) (cxNe_ecQ _) F s v)
    (fun i s v => updOf_eq_next (ecQ i.val) (injOK_ecQ _) s v) F v l _)).trans
    (runOps_placed (forall₂_est q F v l) m).1.symm

omit [Fintype Q] in
/-- An EC gadget keeps the slots of the other blocks. -/
theorem runMem_est_of_ne {x : Q × MQ} (hx : x.1 ≠ q) (m : Q × MQ → F2) :
    runMem (est q F v l) m x = m x :=
  runMem_apply_of_notMem (fun i : Fin (224 + 2) => ecK q i.val) F _
    (fun i _ hi => hx (ecK_wr q i.val x hi).1) m

omit [Fintype Q] in
/-- An EC gadget keeps the decoded memory. -/
theorem memDecQ_runMem_est (m : Q × MQ → F2) : memDecQ (runMem (est q F v l) m) = memDecQ m :=
  funext fun q' => congrArg decodeBit (funext fun j =>
    runMem_apply_of_notMem (x := (q', dq j)) (fun i : Fin (224 + 2) => ecK q i.val) F _
      (fun i _ hi => (ecK_wr q i.val _ hi).2 j rfl) m)

end EC

/-! ### The compiled circuit -/

section Compiled

variable {n : ℕ} {Out : Type} (T : QSpec Q n Out) (hT : ∀ j, InjOK u (T.kind j).op)
  (F : (steaneKit u).CLoc (circOf T hT) → Prop)
  (v : ∀ x, (alphabet u).Ov (((steaneKit u).cdata (circOf T hT)).sh x))

/-- **The operators of the runs through the gadget of a location of the compiled circuit.** -/
theorem ops_gadL_eq (hu : ¬ u) (y : Fin (n + 2)) (m : Q × MQ → F2) :
    ((steaneKit u).cdata (circOf T hT)).ops F v ((steaneKit u).gadL (circOf T hT) y) (piM m) =
      runOps (gst (T.kind y) (hT y) (fun i => F (.inl ⟨y, i⟩)) fun i => v (.inl ⟨y, i⟩)) m :=
  ((steaneKit u).ops_gadL (circOf T hT) v F y (piM m)).trans
    (ops_gadProg (T.kind y) (hT y) (cxNe_op (T.valid y)) _ _ hu m)

/-- **The memory after the gadget of a location of the compiled circuit.** -/
theorem memL_gadL_eq (hu : ¬ u) (y : Fin (n + 2)) (m : Q × MQ → F2) :
    ((steaneKit u).cdata (circOf T hT)).memL v ((steaneKit u).gadL (circOf T hT) y) (piM m) =
      piM (runMem (gst (T.kind y) (hT y) (fun i => F (.inl ⟨y, i⟩)) fun i => v (.inl ⟨y, i⟩))
        m) := by
  set l := gst (T.kind y) (hT y) (fun i => F (.inl ⟨y, i⟩)) fun i => v (.inl ⟨y, i⟩) with hl
  have h1 := memL_gadProg (T.kind y) (hT y) (cxNe_op (T.valid y)) (fun i => F (.inl ⟨y, i⟩))
    (fun i => v (.inl ⟨y, i⟩)) hu m
  refine Prod.ext ?_ (funext fun q => ?_)
  · refine ((steaneKit u).memL_gadL_fst (circOf T hT) v y (piM m)).trans ?_
    refine (updOf_eq_next (T.kind y).op (hT y) (memDecQ m) _).trans ?_
    refine Eq.trans ?_ (memDecQ_runMem_gst (T.kind y) (hT y) (cxNe_op (T.valid y)) _ _ hu m).symm
    refine congrArg (fun x => (T.kind y).op.next (memDecQ m) (ovb _ x)) ?_
    refine ((steaneKit u).fin_memL_eq_dvis (circOf T hT) v y
      (selOf (T.kind y).op (hT y) (memDecQ m))
      (gsc (T.kind y) (hT y) (cxNe_op (T.valid y)) m)).symm.trans ?_
    exact congrArg (finS _) h1
  · by_cases hq : q ∈ (T.kind y).supp
    · rw [QK.supp, ← map_posOf _ (hT y) (cxNe_op (T.valid y))] at hq
      obtain ⟨c, -, rfl⟩ := mem_map.1 hq
      exact congrFun (((steaneKit u).memL_gadL_snd (circOf T hT) v y (piM m)).trans h1) c
    · refine ((steaneKit u).memL_gadL_snd_of_notMem (circOf T hT) v (fun hq' => hq ?_)
        (piM m)).trans (funext fun w => ?_)
      · rwa [QK.supp, ← map_posOf _ (hT y) (cxNe_op (T.valid y))]
      · exact (runMem_gst_of_notMem (T.kind y) (hT y) (cxNe_op (T.valid y)) _ _ hu
          (x := (q, w)) hq m).symm

/-- **The run through the EC gadget of a link of the compiled circuit**, as a run of locations of
the qubit family. -/
noncomputable def lst (k : Layout.ULink (circOf T hT).blk) : List (Step (Q × MQ) (Q × MQ → F2)) :=
  est k.val.2 (fun i => F (.inr (k, i))) (fun i => v (.inr (k, i)))
    (List.finRange ((steaneKit u).ne + 2))

/-- **The operators of the runs through the EC gadget of a link of the compiled circuit.** -/
theorem ops_ecL_eq (k : Layout.ULink (circOf T hT).blk) (m : Q × MQ → F2) :
    ((steaneKit u).cdata (circOf T hT)).ops F v ((steaneKit u).ecL (circOf T hT) k) (piM m) =
      runOps (lst T hT F v k) m :=
  ((steaneKit u).ops_ecL (circOf T hT) v F k (piM m)).trans (ops_ecProg k.val.2 _ _ _ m)

/-- **The memory after the EC gadget of a link of the compiled circuit.** -/
theorem memL_ecL_eq (k : Layout.ULink (circOf T hT).blk) (m : Q × MQ → F2) :
    ((steaneKit u).cdata (circOf T hT)).memL v ((steaneKit u).ecL (circOf T hT) k) (piM m) =
      piM (runMem (lst T hT F v k) m) := by
  have h1 : (ecProg u).data.memL (fun i => v (.inr (k, i)))
      (List.finRange ((steaneKit u).ne + 2)) (fun w => m (k.val.2, w)) =
        fun w => runMem (lst T hT F v k) m (k.val.2, w) := memL_ecProg k.val.2 _ _ _ m
  have h2 : ∀ x : Q × MQ, x.1 ≠ k.val.2 → runMem (lst T hT F v k) m x = m x :=
    fun x hx => runMem_est_of_ne k.val.2 _ _ _ hx m
  have h3 : memDecQ (runMem (lst T hT F v k) m) = memDecQ m := memDecQ_runMem_est k.val.2 _ _ _ m
  generalize runMem (lst T hT F v k) m = X at h1 h2 h3
  refine Prod.ext ?_ (funext fun q => ?_)
  · exact ((steaneKit u).memL_ecL_fst (circOf T hT) v k (piM m)).trans h3.symm
  · refine (congrFun ((steaneKit u).memL_ecL_snd (circOf T hT) v k (piM m)) q).trans ?_
    by_cases hq : q = k.val.2
    · subst hq
      exact (Function.update_self (β := fun _ => MQ → F2) _ _ _).trans h1
    · exact (Function.update_of_ne (β := fun _ => MQ → F2) hq _ _).trans
        (funext fun w => (h2 (q, w) hq).symm)

end Compiled

end SteaneKit

end HilbertMB
