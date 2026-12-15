/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotCliffordTJointBorn
import FTQCLean.FT.Tower.BranchOpLayers
import FTQCLean.FT.Tower.PhysClockKrausLayers

/-!
# The joint branch operators of the end theorem and the time steps of the clock

The law of the end theorem is the Born rule, from `|0…0⟩` on the qubits of the clock, of the
joint branch operators `Spec.jointOp`: the Kraus operator of a branch of the engine folded onto
the clock, after the tensor product of one branch operator per tower
(`SingleShotBlocks.Phys.Spec.towerLawM_eq_jointBorn`,
`SingleShotCSS.CSSProtocol.towerLawM_menuOuts_eq_jointBorn`). In Gottesman's basic model a
circuit proceeds in time steps, the gates of one time step acting in parallel on disjoint qubits
(`arXiv:1310.2984v3`, `References/arXiv/1310.2984/src/main.tex`, l.95 and l.111). This file
writes the two factors of the joint operator as products over time steps.

* **The engine factor**, for the program of the engine used by the law (`Spec.circProgJ`), is the
  product, in time order, of the Kraus operators `Spec.engineLayer` of the time steps of the clock
  `Spec.clockTime P₀` (`Spec.jointOp_eq_prod_engineLayer`), each a product over a finite set of
  the Kraus operators of the operations at that time step, in no order.
* **The tower factor**, when every tower contributes the branches of its noisy circuit
  (`FTQCLean.Tower.OutCirc.Branches.ofCirc`, the Steane towers), is the placed tensor product of
  the final Pauli errors of the towers times the product, in time order, of the placed tensor
  products of the ideal operators of the time steps of the schedules of the towers
  (`FTQCLean.Tower.Frag.Sched.layerOp`), started at the time steps `k t` of the clock, at the
  records of the branches corrected by the flips of the faults
  (`Spec.jointOp_ofCirc_eq_prod`). For a slot tower, the branch operator is that of its Steane
  head followed by one operator at the end, the projector of the slot outcomes and the Pauli
  operator of the faults at the slot measurements
  (`FTQCLean.Tower.op_slotBranches_ofCirc_eq_prod_layerOp`); padding with waits only moves the
  faults of the waits to their owners (`FTQCLean.Tower.OutCirc.Branches.pad`).

## Not covered

* The two factors are two products over time steps, the engine to the left of the towers; they
  are not interleaved into one product `∏_u (engine step u) (tower step u)`. The interleaving
  needs every Kraus operator of an engine step `u'` to commute with every tower step `u > u'`,
  that is, that the engine acts on the output qubits of a tower only after the last time step
  of that tower. On a branch of the menu of the protocol this holds on the clock of the menu
  (`SingleShotCSS.CSSProtocol.menuLayout_inPlace`, clauses (a) and (b)), but the joint operator
  is stated for any choice `π` of towers, without that layout, and the final Pauli errors of the
  towers sit between the two products, not at the end time steps of their towers.
* The faults of a tower enter through the flip of its record and its final error, not as
  operators of its time steps; the slot measurement enters as one operator at the end of the
  slot tower.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, l.95 (every location takes one
time step), l.111 (gates in parallel, no qubit in more than one gate at a time), Section 2,
lines 95–125 (one circuit on one register) and Sections 6–7.

## Main statements

* `SingleShotBlocks.Phys.Spec.jointOp_eq_prod_engineLayer`
* `SingleShotBlocks.Phys.Spec.jointOp_ofCirc_eq_prod`
* `FTQCLean.Tower.op_slotBranches_ofCirc_eq_prod_layerOp`
-/

open Finset Matrix CSSTower CSSInput ConstantOverheadJointNoise SingleShotCirc FTQCLean.Tower

namespace FTQCLean.Tower

variable {Out O S : Type} [Fintype O] [DecidableEq O] [Fintype S] [DecidableEq S]
  (X' : OutCirc Out (O ⊕ S)) (fr : (X'.circ.Loc → F2) → Symp (O ⊕ S) F2) (A : SlotCode S)

omit [Fintype O] [DecidableEq O] in
/-- **The branch operator of a slot construction on a Steane tower** (Gottesman
`arXiv:1310.2984v3`, l.95, l.111, l.573): for a schedule `σ` of the head `X'` started at the time
step `k` with `k + σ.depth ≤ n`, the operator of the branch `(p, τ)` of `slotBranches` on the
branches of the noisy head (`OutCirc.Branches.ofCirc`) is the product of the ideal operators of
the time steps of the head at the record of `p` corrected by the flip of the head faults, then the
Pauli operator of the final error of the head, then one operator at the end: the projector of the
slot outcomes `τ` and the Pauli operator of the faults at the slot measurements (`slotOp`). -/
theorem op_slotBranches_ofCirc_eq_prod_layerOp
    (F : (slotTail X').circ.Loc → Symp (slotTail X').circ.Q F2)
    (p : Fin X'.circ.frag.flat.numMeas → F2) (τ : S → F2) (σ : X'.circ.frag.Sched) (k : ℕ)
    {n : ℕ} (hn : k + σ.depth ≤ n) :
    (slotBranches X' fr A (OutCirc.Branches.ofCirc X')).op F (p, τ) =
      ManyBody.placeAlong (X := fun _ => F2) Function.Embedding.inl
        (slotOp X' fr A F (X'.circ.frag.locRecord p) τ *
          (Pauli.toMatrix (X'.circ.frag.flat.cumErr (X'.circ.frag.stepFault (headFaults X' F))
              (Fin.last _)) *
            ((List.range n).map (σ.layerOp k (X'.circ.frag.locRecord p +
              X'.circ.frag.flip (headFaults X' F)))).reverse.prod)) := by
  simp only [slotBranches]
  rw [OutCirc.Branches.op_ofCirc_eq_prod_layerOp X' _ p σ k hn]
  rfl

end FTQCLean.Tower

namespace SingleShotBlocks.Phys.Spec

open SingleShotCSS HGPSSF

variable {B T Nt Ni : ℕ} {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {Ot : Type} {N : ℕ}
  (E : Spec B T Nt Ni (Qb κ ι) (κ × ι) (ι × κ)) (Z : Fin N → PairTower Ot (Qb κ ι))

omit [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] in
/-- The output qubits of the towers of a branch are distinct. -/
theorem towerOutQ_injective (π : Fin (Nt + Ni) ↪ Fin N) :
    Function.Injective fun p : Σ _ : Fin (Nt + Ni), Qb κ ι ⊕ Qb κ ι =>
      towerOutQ Z π ⟨p.1, p.2⟩ :=
  fun _ _ h => (towerOutQ Z π).injective h

-- The location spaces and the qubits of the clock are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The engine factor of the joint branch operator is the product of its time steps**
(Gottesman `arXiv:1310.2984v3`, l.95 and l.111; Section 2, lines 95–125): for the program
`Spec.circProgJ` of the engine (the one of `Spec.towerLawM_eq_jointBorn`) and `0 < P₀`, the joint
branch operator `Spec.jointOp` is the product of the Kraus operators `Spec.engineLayer` of the
time steps `0, 1, …, engineDepth - 1` of the clock `Spec.clockTime P₀`, the first rightmost, of
the engine folded onto the clock with the pair names on the output qubits of the towers `π c`,
times the placed tensor product of the branch operators of all the towers. -/
theorem jointOp_eq_prod_engineLayer (R : ∀ t, (Z t).out.Branches) {Out : Type}
    (rdo : (E.Lab → Bool) → Out) {P₀ : ℕ} (hP₀ : 0 < P₀) (bas : E.labsJ → Bool)
    (π : Fin (Nt + Ni) ↪ Fin N) (Ψ : Finset (JointLoc (towerCircs Z) E.Cells))
    (tc : TowerChoice (towerCircs Z)) (F : E.labsJ → Fault) (j : ∀ t, (R t).J)
    (m : E.labsJ → Bool) :
    E.jointOp Z R rdo E.circProgJ (List.Perm.refl _) bas π Ψ tc F j m =
      ((List.range (E.engineDepth P₀)).map
          (E.engineLayer (X := towerCircs Z) (fun c o => towerOutQ Z π ⟨c, o⟩) hP₀
            (towerOutQ_injective Z π) bas F m)).reverse.prod *
        ManyBody.placeAlong (X := fun _ => F2)
          (Function.Embedding.inr.trans Function.Embedding.inr)
          (sigmaTensor fun t => (R t).op (towerFault Ψ tc t) (j t)) :=
  congrArg (· * _) (E.krausOf_fold_eq_prod_engineLayer (X := towerCircs Z) _ rdo hP₀
    (towerOutQ_injective Z π) bas F m)

-- The location spaces and the qubits of the clock are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The joint branch operator of Steane towers as two products over time steps** (Gottesman
`arXiv:1310.2984v3`, l.95 and l.111; Section 2, lines 95–125; Sections 6–7): when every tower
contributes the branches of its noisy circuit (`OutCirc.Branches.ofCirc`), with the schedule
`(Z t).sched` of tower `t` started at the time step `k t` of the clock and every tower ending by
the time step `n`, the joint branch operator `Spec.jointOp` on the qubits of the clock is
* the product of the Kraus operators of the time steps `0, …, engineDepth - 1` of the engine
  (`Spec.engineLayer`), the first rightmost,
* times the placed tensor product of the Pauli operators of the final errors of the towers,
* times the product over the time steps `u = 0, …, n - 1`, the first rightmost, of the placed
  tensor products of the ideal operators of the time steps `u` of the towers
  (`Frag.Sched.layerOp`) at the records of their branches plus the flips of their faults.

The two products are not interleaved (see the module docstring). -/
theorem jointOp_ofCirc_eq_prod {Out : Type} (rdo : (E.Lab → Bool) → Out) {P₀ : ℕ}
    (hP₀ : 0 < P₀) (bas : E.labsJ → Bool) (π : Fin (Nt + Ni) ↪ Fin N)
    (Ψ : Finset (JointLoc (towerCircs Z) E.Cells)) (tc : TowerChoice (towerCircs Z))
    (F : E.labsJ → Fault) (j : ∀ t, (OutCirc.Branches.ofCirc (Z t).out).J) (m : E.labsJ → Bool)
    (k : Fin N → ℕ) {n : ℕ} (hn : ∀ t, k t + (Z t).sched.depth ≤ n) :
    E.jointOp Z (fun t => OutCirc.Branches.ofCirc (Z t).out) rdo E.circProgJ (List.Perm.refl _)
        bas π Ψ tc F j m =
      ((List.range (E.engineDepth P₀)).map
          (E.engineLayer (X := towerCircs Z) (fun c o => towerOutQ Z π ⟨c, o⟩) hP₀
            (towerOutQ_injective Z π) bas F m)).reverse.prod *
        ManyBody.placeAlong (X := fun _ => F2)
          (Function.Embedding.inr.trans Function.Embedding.inr)
          (sigmaTensor fun t => Pauli.toMatrix ((Z t).out.circ.frag.flat.cumErr
            ((Z t).out.circ.frag.stepFault (towerFault Ψ tc t)) (Fin.last _))) *
        ((List.range n).map fun u => ManyBody.placeAlong (X := fun _ => F2)
          (Function.Embedding.inr.trans Function.Embedding.inr)
          (sigmaTensor fun t => (Z t).sched.layerOp (k t)
            ((OutCirc.Branches.ofCirc (Z t).out).record (towerFault Ψ tc t) (j t) +
              (Z t).out.circ.frag.flip (towerFault Ψ tc t)) u)).reverse.prod := by
  rw [E.jointOp_eq_prod_engineLayer Z _ rdo hP₀, mul_assoc]
  congr 1
  rw [← placeAlong_sigmaTensor_mul_prod]
  congr 2
  funext t
  exact OutCirc.Branches.op_ofCirc_eq_prod_layerOp _ _ (j t) _ (k t) (hn t)

end SingleShotBlocks.Phys.Spec
