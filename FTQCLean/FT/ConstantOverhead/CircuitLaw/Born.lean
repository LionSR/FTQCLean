/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.CircuitLaw.Delivery
import FTQCLean.FT.ConstantOverhead.Protocol.Joint
import FTQCLean.FT.Tower.Magic.FactoryState
import FTQCLean.FT.Tower.Scheduling.TimeOrder

/-!
# The factories and the main computation in one circuit

`ConstantOverheadProtocol.JointRun.law` is the product of the probabilities of the factories and of
the main computation. Here the probability of a record is defined by the Born rule in one circuit on
all qubits of the factories. The code blocks are outputs of factories, so they are qubits of the
same register.

## Main definitions

* `ConstantOverheadProtocol.circuitProb`: the Born probability of a record and a value.
* `ConstantOverheadProtocol.IsOrder`: an order of all events that follows a common clock.

## Main statements

* `ConstantOverheadProtocol.exists_isOrder`: such an order exists.
* `ConstantOverheadProtocol.circuitProb_nonneg`: the probabilities are not negative.

## Conventions

* The known corrections of the factory outputs are Pauli operators without faults and without a time
  step (a Pauli frame).
* The check qubits are fresh in every round and are measured in it. They never meet a factory. So
  they are not in the register: a round is one operator, `extractionRound`, on the blocks.
* A teleportation is one operator. The faults of its gates and measurements are errors at the two
  halves of its ancilla, as in `RegLoc`.

`circuitProb_eq_mul` (`FT/ConstantOverhead/CircuitLaw/BornLaw.lean`) proves that these probabilities
are those of `JointRun.law`, if no factory fails. `sum_circuitProb_eq_one`
(`FT/ConstantOverhead/CircuitLaw/Total.lean`) proves that they always sum to one.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Sections 2–7. The source describes the protocol in words. The register, the
operators and the order of the events are the formulation of this library.
-/


open Finset Matrix PauliFrame PauliFrame.ECCircuit ConstantOverhead ConstantOverheadCircuit
  ConstantOverheadCSS ConstantOverheadTeleport ConstantOverheadMemory ExtractionSchedule CSSTower
  STower MTower MagicRealize CDist DistillTower QCoh
open scoped ComplexOrder

namespace ConstantOverheadProtocol

section Circuit

variable {β Q Cp Cb Op Ob : Type} [Fintype β] [DecidableEq β] [Fintype Q] [DecidableEq Q]
  [Fintype Cp] [DecidableEq Cp] [Fintype Cb] [DecidableEq Cb] [Fintype Op] [Fintype Ob]
  {S D a : ℕ} {act : ℕ → β → Prop} [∀ t, DecidablePred (act t)]
  (G : ∀ x, List (RGate (FacReg act Q D a x))) (k : ℕ)

/-- The circuit of the factory `x`. -/
noncomputable abbrev facC (x : (Fin D × Fin a) ⊕ β) := (wordTower (G x).get k k).X

/-- **The qubits**: those of all factories. The code blocks are outputs of factories. The check
qubits are fresh in every round and are part of the operator `extractionRound`. -/
abbrev Phy : Type := Σ x, (facC G k x).C.Q

/-- The operator `K` between states of `n` qubits, as a matrix. -/
noncomputable def matOf {I J : Type} [Fintype I] [DecidableEq I]
    (K : ((I → F2) → ℂ) → (J → F2) → ℂ) :
    Matrix (J → F2) (I → F2) ℂ := fun u v => K (fun w => if w = v then 1 else 0) u

/-- **The place of the qubit `q` of the block `b`** before the step `n`: an output of the factory
of `b`, or of the factory of the last teleportation, whose gate `ctrl t` the controller has
chosen. -/
noncomputable def home (ctrl : ℕ → Fin a) : ℕ → β × Q → Phy G k
  | 0, (b, q) => ⟨.inr b, (facC G k (.inr b)).o q⟩
  | n + 1, (b, q) => if h : n < D ∧ act n b
      then ⟨.inl (⟨n, h.1⟩, ctrl n), (facC G k (.inl (⟨n, h.1⟩, ctrl n))).o ((1, ⟨b, h.2⟩, q) :
        Fin 2 × ActReg act Q n)⟩
      else home ctrl n (b, q)

/-- The qubits of the teleportation of the step `t`: the active blocks, and the two halves of the
ancilla of the chosen gate. -/
noncomputable def telePlace (ctrl : ℕ → Fin a) (t : Fin D) (w : Fin 3 × ActReg act Q t) : Phy G k :=
  match w.1 with
  | 0 => home G k ctrl t (w.2.1, w.2.2)
  | 1 => ⟨.inl (t, ctrl t), (facC G k (.inl (t, ctrl t))).o ((0, w.2) : Fin 2 × ActReg act Q t)⟩
  | 2 => ⟨.inl (t, ctrl t), (facC G k (.inl (t, ctrl t))).o ((1, w.2) : Fin 2 × ActReg act Q t)⟩

/-- The known correction of the outputs of the factory `x` on its record `s`: a Pauli operator
without faults. -/
noncomputable def facCor (s : FacRecord G k) (x : (Fin D × Fin a) ⊕ β) :
    (FacReg act Q D a x → Bool) × (FacReg act Q D a x → Bool) :=
  (facC G k x).cor ((facC G k x).dec (s x)) (s x)

/-- **The events**: a location of a factory, the round `t`, or the teleportation of the step
`t`. -/
abbrev Event : Type := (Σ x, FacLoc G k x) ⊕ (Fin D ⊕ Fin D)

variable (Pp : DistProblem Cp Op Q) (τp : Cp → Q → Fin S) (Pb : DistProblem Cb Ob Q)
  (τb : Cb → Q → Fin S)

/-- **The operator of the round `t`** on the blocks that exist: the corrections of the blocks that
are delivered now, then a noisy extraction round with the outcomes of the record. The record has
cells also for the other blocks. They are `0` by convention. -/
noncomputable def roundOp (pt : β → Fin D) (ctrl : ℕ → Fin a) (e : RegLoc β Q Cp Cb S D → Pauli2)
    (y : JointRecord G k Cp Cb) (t : Fin D) : Matrix (Phy G k → F2) (Phy G k → F2) ℂ :=
  open Classical in
  if ∀ b, t < pt b → (∀ i, (y.2 t).1.1 (b, i) = 0) ∧ ∀ j, (y.2 t).1.2 (b, j) = 0 then
    liftM (fun x : Born (fun b => (pt b).val) (t + 1) × Q => home G k ctrl t (x.1, x.2))
      (matOf (extractionRound (blockMat _ Pp.H) (blockSched _ τp) (blockMat _ Pb.H)
          (blockSched _ τb)
          (fun n => blkPauli Subtype.val 0 ((noisyFaults Pp τp Pb τb (roundOnly e t)).val.1 t n))
          (fun n => blkPauli Subtype.val 0 ((noisyFaults Pp τp Pb τb (roundOnly e t)).val.2 t n))
          (onBlk Subtype.val (y.2 t).1.1) (onBlk Subtype.val (y.2 t).1.2)) *
        pmat (fun x => if pt x.1 = t then F2.ofBool ((facCor G k y.1 (.inr x.1)).1 x.2) else 0)
          fun x => if pt x.1 = t then F2.ofBool ((facCor G k y.1 (.inr x.1)).2 x.2) else 0)
  else 0

/-- **The operator of the teleportation of the step `t`** on the active blocks (`0`) and the two
halves (`1`, `2`) of the chosen ancilla: the known correction of the ancilla, the error at the half
`1`, transversal `CNOT` gates, the measurement of the blocks `0` and `1` with the outcomes of the
record, and the error at the output, which may depend on these outcomes. The measured qubits are
left in the basis state of their outcomes.

The error at the output may also depend on outcomes of factories after the Bell record and before
the next round (`JointClock.sees`). It commutes with everything that acts in between. So it can act
just before the next round, when these outcomes are known (`foldl_ext`,
`FT/ConstantOverhead/CircuitLaw/Total.lean`). -/
noncomputable def teleOp (ctrl : ℕ → Fin a) (e : RegLoc β Q Cp Cb S D → Pauli2)
    (y : JointRecord G k Cp Cb) (t : Fin D) : Matrix (Phy G k → F2) (Phy G k → F2) ℂ :=
  let x : (Fin D × Fin a) ⊕ β := .inl (t, ctrl t)
  let c : (Fin 2 × ActReg act Q t → Bool) × (Fin 2 × ActReg act Q t → Bool) := facCor G k y.1 x
  let e₁ : ActReg act Q t → F2 × F2 := fun q => (e (.inr (.inr (q.1, t, q.2)))).1
  let e₂ : ActReg act Q t → F2 × F2 := fun q => (e (.inr (.inl (q.1, t, q.2)))).1
  let P : Fin 3 × ActReg act Q t → F2 × F2 := fun w => match w.1 with
    | 0 => 0
    | 1 => (F2.ofBool (c.1 (0, w.2)), F2.ofBool (c.2 (0, w.2))) + e₁ w.2
    | 2 => (F2.ofBool (c.1 (1, w.2)), F2.ofBool (c.2 (1, w.2)))
  let K : Matrix (ActReg act Q t → F2) (Fin 3 × ActReg act Q t → F2) ℂ :=
    pmat (fun q => (e₂ q).1) (fun q => (e₂ q).2) *
      (contract (knillEquiv _) (y.2 t).2.2 (y.2 t).2.1 *
        (cnotMat 0 1 * pmat (fun w => (P w).1) fun w => (P w).2))
  liftM (telePlace G k ctrl t)
    fun u v => if (fun q => u (0, q)) = (y.2 t).2.2 ∧ (fun q => u (1, q)) = (y.2 t).2.1
      then K (fun q => u (2, q)) v else 0

/-- **The operator of the location `l` of the factory `x`** on the branch `m`, with its fault and
the gate that the record of the factory chooses. -/
noncomputable def facOp (s : FacRecord G k) (F : ∀ x, FacLoc G k x → Fault)
    (m : FacRecord G k) (l : Σ x, FacLoc G k x) : Matrix (Phy G k → F2) (Phy G k → F2) ℂ :=
  let C := (facC G k l.1).slice ((facC G k l.1).dec (s l.1))
  liftM (Sigma.mk l.1) (skraus (C.basis l.2) (C.had l.2) (C.ph l.2) (C.dg l.2)
    ((facC G k l.1).C.opAt l.2) (F l.1 l.2) (m l.1 l.2))

/-- **The first state**: in every factory the raw magic states, and all other qubits in `|0⟩`. -/
noncomputable def firstState : Matrix (Phy G k → F2) (Phy G k → F2) ℂ :=
  fun u v => ∏ x, MInj.embed (facC G k x).ι sigmaT (fun q => u ⟨x, q⟩) fun q => v ⟨x, q⟩

variable {G k} {pt : β → Fin D} (clk : JointClock G k pt)

/-- The time of an event. -/
def Event.time : Event G k → ℕ
  | .inl l => clk.fac l.1 l.2
  | .inr (.inl t) => clk.check t
  | .inr (.inr t) => clk.bell t

/-- **An order of all events** that follows the clock. Two locations of a factory that share a qubit
act in the order of its program. The order of the others in the program need not follow the time. -/
structure IsOrder (w : List (Event G k)) : Prop where
  nodup : w.Nodup
  complete : ∀ v, v ∈ w
  sorted : w.Pairwise fun v v' => Event.time clk v ≤ Event.time clk v'
  prog : ∀ x, (facC G k x).C.prog.Pairwise fun p p' => Disjoint (opSupp p.2) (opSupp p'.2) ∨
    List.Sublist [.inl ⟨x, p.1⟩, .inl ⟨x, p'.1⟩] w

variable {clk} {Z : Type} [Fintype Z] [DecidableEq Z] {d : Z → RegLoc β Q Cp Cb S D}
  {Φ : Finset (Z ⊕ Σ x, FacLoc G k x)} {V : Type} [DecidableEq V]

/-- The errors of the own locations of the main computation. Those of the factories are not here:
they are in the state of the factories. -/
def ownErr (E : JointStrategy clk d Φ) (y : JointRecord G k Cp Cb) (l : RegLoc β Q Cp Cb S D) :
    Pauli2 := ∑ z with d z = l, E.main y z

/-- The operator of an event on the record `y` and the branch `m` of the measurements in the
factories. -/
noncomputable def eventOp (ctrl : Record β Q Cp Cb act D → ℕ → Fin a) (E : JointStrategy clk d Φ)
    (y : JointRecord G k Cp Cb) (m : FacRecord G k) :
    Event G k → Matrix (Phy G k → F2) (Phy G k → F2) ℂ
  | .inl l => facOp G k y.1 (E.fac y) m l
  | .inr (.inl t) => roundOp G k Pp τp Pb τb pt (ctrl y.2) (ownErr E y) y t
  | .inr (.inr t) => teleOp G k (ctrl y.2) (ownErr E y) y t

/-- **The state of all qubits at the end**: the operators of all events act in the order `w`. -/
noncomputable def endState (ctrl : Record β Q Cp Cb act D → ℕ → Fin a) (E : JointStrategy clk d Φ)
    (w : List (Event G k)) (y : JointRecord G k Cp Cb) (m : FacRecord G k) :
    Matrix (Phy G k → F2) (Phy G k → F2) ℂ :=
  w.foldl (fun ρ v => eventOp Pp τp Pb τb ctrl E y m v * ρ *
    (eventOp Pp τp Pb τb ctrl E y m v)ᴴ) (firstState G k)

open Classical in
/-- **The Born probability of the record `y` and the value `v`** in one circuit on all qubits. The
first state is a product. All operators act in the order `w`. At the end the blocks are measured in
the `Z` basis, and the controller computes the value from the outcomes and the record. The record of
a measurement in a factory is its outcome with the flip of its fault, so there is a sum over the
branches `m` with the record `y.1`. -/
noncomputable def circuitProb (decB : ∀ T, Decoder (spacetime Pb T))
    (ctrl : Record β Q Cp Cb act D → ℕ → Fin a)
    (read : Record β Q Cp Cb act D → (β × Q → F2) → V) (E : JointStrategy clk d Φ)
    (w : List (Event G k)) (y : JointRecord G k Cp Cb) (v : V) : ℂ :=
  ∑ m : FacRecord G k,
    if ∀ x, ((facC G k x).slice ((facC G k x).dec (y.1 x))).qrecord (E.fac y x) (m x) = y.1 x then
      ∑ u : Phy G k → F2 with read y.2 (recDecode Pb decB act y.2 fun x =>
          u (home G k (ctrl y.2) D x) + outErr Pp τp Pb τb (ownErr E y) x.1 x.2) = v,
        endState Pp τp Pb τb ctrl E w y m u u
    else 0

/-! ### An order of the events exists -/

omit [DecidableEq Z] [Fintype Z] [DecidableEq V] [Fintype Cp] [Fintype Cb] in
/-- **There is an order of the events that follows the clock.** -/
theorem exists_isOrder (clk : JointClock G k pt) : ∃ w, IsOrder clk w := by
  classical
  let l₁ : List (Event G k) := (univ : Finset ((Fin D × Fin a) ⊕ β)).toList.flatMap fun x =>
    (facC G k x).C.prog.map fun p => .inl ⟨x, p.1⟩
  let l₂ : List (Event G k) := (univ : Finset (Fin D ⊕ Fin D)).toList.map .inr
  let le : Event G k → Event G k → Bool := fun v v' =>
    decide (Event.time clk v ≤ Event.time clk v')
  have htr : ∀ u v w, le u v → le v w → le u w := fun u v w h h' => by
    simp only [le, decide_eq_true_eq] at *
    exact h.trans h'
  have hto : ∀ u v, le u v || le v u := fun u v => by
    simpa [le] using le_total (Event.time clk u) (Event.time clk v)
  have hp := List.mergeSort_perm (l₁ ++ l₂) le
  have hnd : ∀ x, ((facC G k x).C.prog.map fun p => (.inl ⟨x, p.1⟩ : Event G k)).Nodup := by
    intro x
    have h := (facC G k x).C.nodup.map (f := fun l => (.inl ⟨x, l⟩ : Event G k)) fun l l' h => by
      simpa using h
    rwa [List.map_map] at h
  refine ⟨(l₁ ++ l₂).mergeSort le, hp.nodup_iff.2 ?_, fun v => hp.mem_iff.2 ?_, ?_, fun x => ?_⟩
  · refine List.nodup_append.2 ⟨List.nodup_flatMap.2 ⟨fun x _ => hnd x, ?_⟩,
      (nodup_toList _).map Sum.inr_injective, ?_⟩
    · refine (nodup_toList _).imp fun hxy v hv hv' => ?_
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hv
      obtain ⟨p', -, h⟩ := List.mem_map.1 hv'
      exact hxy (congrArg Sigma.fst (Sum.inl_injective h)).symm
    · rintro v hv v' hv' rfl
      obtain ⟨x, -, hv⟩ := List.mem_flatMap.1 hv
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hv
      obtain ⟨p', -, h⟩ := List.mem_map.1 hv'
      cases h
  · rcases v with ⟨x, l⟩ | v
    · refine List.mem_append_left _ (List.mem_flatMap.2 ⟨x, mem_toList.2 (mem_univ _), ?_⟩)
      exact List.mem_map.2 ⟨_, (facC G k x).C.opAt_mem l, rfl⟩
    · exact List.mem_append_right _ (List.mem_map.2 ⟨v, mem_toList.2 (mem_univ _), rfl⟩)
  · exact (List.pairwise_mergeSort htr hto _).imp fun h => by simpa [le] using h
  · have h1 := (tight_wordTower (G x).get k k).gaps.timeSorted
    refine List.pairwise_iff_forall_sublist.2 fun {p p'} hpp => ?_
    refine (List.pairwise_iff_forall_sublist.1 h1 hpp).symm.imp_right fun h => ?_
    refine List.pair_sublist_mergeSort htr hto (decide_eq_true (clk.mono x _ _ h)) ?_
    refine List.Sublist.trans ?_ (List.sublist_append_left _ _)
    have h2 := List.mem_map_of_mem (f := fun x =>
      (facC G k x).C.prog.map fun p => (.inl ⟨x, p.1⟩ : Event G k)) (mem_toList.2 (mem_univ x))
    exact (hpp.map fun p => (.inl ⟨x, p.1⟩ : Event G k)).trans (List.sublist_flatten_of_mem h2)

/-! ### The probabilities are not negative -/

omit [DecidableEq Z] in
theorem firstState_posSemidef : (firstState G k).PosSemidef := by
  have h : firstState G k = vecMulVec
      (fun u => ∏ x, (MInj.isoM (facC G k x).ι *ᵥ tT) fun q => u ⟨x, q⟩)
      (star fun u => ∏ x, (MInj.isoM (facC G k x).ι *ᵥ tT) fun q => u ⟨x, q⟩) := by
    funext u v
    rw [firstState, vecMulVec_apply, Pi.star_apply, star_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun x _ => ?_
    rw [MInj.embed, sigmaT, mul_vecMulVec, vecMulVec_mul, vecMulVec_apply, ← star_mulVec]
    rfl
  rw [h]
  exact posSemidef_vecMulVec_self_star _

omit [DecidableEq Z] in
theorem endState_posSemidef (ctrl : Record β Q Cp Cb act D → ℕ → Fin a)
    (E : JointStrategy clk d Φ) (w : List (Event G k)) (y : JointRecord G k Cp Cb)
    (m : FacRecord G k) : (endState Pp τp Pb τb ctrl E w y m).PosSemidef := by
  unfold endState
  generalize hρ : firstState G k = ρ
  have h : ρ.PosSemidef := hρ ▸ firstState_posSemidef
  clear hρ
  induction w generalizing ρ with
  | nil => exact h
  | cons v w ih => exact ih _ (h.mul_mul_conjTranspose_same _)

omit [DecidableEq Z] in
/-- **The probabilities are not negative.** -/
theorem circuitProb_nonneg (decB : ∀ T, Decoder (spacetime Pb T))
    (ctrl : Record β Q Cp Cb act D → ℕ → Fin a)
    (read : Record β Q Cp Cb act D → (β × Q → F2) → V) (E : JointStrategy clk d Φ)
    (w : List (Event G k)) (y : JointRecord G k Cp Cb) (v : V) :
    0 ≤ circuitProb Pp τp Pb τb decB ctrl read E w y v := by
  refine sum_nonneg fun m _ => ?_
  split_ifs
  · exact sum_nonneg fun u _ => (endState_posSemidef Pp τp Pb τb ctrl E w y m).diag_nonneg
  · exact le_rfl

end Circuit

end ConstantOverheadProtocol
