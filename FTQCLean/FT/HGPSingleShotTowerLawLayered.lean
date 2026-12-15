/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotTowerLawOrder
import FTQCLean.FT.Tower.PhysClockLayeredBases

/-!
# The law of the composite with the layered engine

Gottesman (`arXiv:1310.2984v3`, l.95) lets a circuit proceed in time steps, every qubit in at most
one location per step. The law of the engine fed by a menu of towers, `Spec.towerLawM`, reads the
engine through the sequential circuit `Spec.circJ`, twice: through the Born probabilities of its
records with the final bases of a branch, and through the record shift of the frames of the
towers (`Spec.frameRecM`). This file defines the same law with the engine sorted by the clock
`Spec.clockTime P₀`, `Spec.layeredJ P₀`, in both places (`Spec.frameRecML`, `Spec.towerLawML`),
and shows that it is the law `Spec.towerLawM`, for every `P₀` (`Spec.towerLawML_eq_towerLawM`):
under any bases the layered engine has the records and the Born probabilities of `Spec.circJ`
(`Spec.grecord_rebase_layeredJ`, `Spec.recDistI_rebase_layeredJ`). Combined with the transfers
of the towers (`Spec.towerLawM_withOrder`, `Spec.towerLawM_layered_towerOut`), the law of the
menu is the law with the towers read in nondecreasing time step of their schedules and the
engine read in nondecreasing time step of the clock (`Spec.towerLawML_withOrder`,
`Spec.towerLawML_layered_towerOut`).

The definition `Spec.towerLawML` repeats the formula of `Spec.towerLawM` with the layered engine
in place of `Spec.circJ`; the formula is not abstracted over the engine circuit.

What is not covered: there is no single circuit of the whole protocol, towers and engine
together; the composite is a formula, and time does not enter it (the clock orders the engine
program, the schedules order the towers). A time step is not one simultaneous operation: a
layered circuit is still read one location at a time, its locations of one time step acting on
disjoint qubits (for the engine when `0 < P₀`, `Spec.disjoint_of_mem_layeredJ`).

## Main definitions

* `SingleShotBlocks.Phys.Spec.frameRecML`: the record shift of the frames, with the layered
  engine.
* `SingleShotBlocks.Phys.Spec.towerLawML`: the law of the composite with the layered engine.

## Main statements

* `SingleShotBlocks.Phys.Spec.frameRecML_eq`: the record shift is that of `Spec.frameRecM`.
* `SingleShotBlocks.Phys.Spec.towerLawML_eq_towerLawM`: the law with the layered engine is the
  law of the composite.
* `SingleShotBlocks.Phys.Spec.towerLawML_withOrder`,
  `SingleShotBlocks.Phys.Spec.towerLawML_layered_towerOut`: the law with the layered engine and
  the towers read in another order on disjoint qubits, or layered.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, l.95, Theorem 1 and §§6–7.
-/

open Finset Matrix CSSTower SingleShotBlocks.Phys CSSInput ConstantOverheadJointNoise
  SingleShotCirc FTQCLean.Tower

namespace SingleShotBlocks.Phys.Spec

open HGPSSF

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {B T Nt Ni : ℕ} (E : Spec B T Nt Ni (Qb κ ι) (κ × ι) (ι × κ))
  {Ot : Type} {N : ℕ} (Z : Fin N → PairTower Ot (Qb κ ι))
  (outs : ∀ t, ((Z t).out.circ.Loc → Symp (Z t).out.circ.Q F2) → ((Z t).out.circ.Loc → F2) →
    Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ)

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The record shift of the Pauli frames of the towers of a branch, with the layered engine**:
`Spec.frameRecM` with the engine `Spec.layeredJ P₀` sorted by the clock in place of
`Spec.circJ`. -/
noncomputable def frameRecML (P₀ : ℕ) (bas : Fin B → Bool) (π : Fin (Nt + Ni) ↪ Fin N)
    (s' : TowerRec (towerCircs Z)) : E.Lab → Bool :=
  CSSLine.ext (grecord (rebase (E.layeredJ P₀ fun _ => ()) fun l => (E.withFinal bas).basis l.val)
    (Function.extend E.pairIn (fun p => ofF (Symp.x ((Z (π p.1)).fr (s' (π p.1)))) p.2) 0)
    (Function.extend E.pairIn (fun p => ofF (Symp.z ((Z (π p.1)).fr (s' (π p.1)))) p.2) 0)
    0 0)

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The record shift with the layered engine is the record shift of the composite**: the
layered engine has the record of `Spec.circJ` under any bases. -/
theorem frameRecML_eq (P₀ : ℕ) (bas : Fin B → Bool) (π : Fin (Nt + Ni) ↪ Fin N)
    (s' : TowerRec (towerCircs Z)) : E.frameRecML Z P₀ bas π s' = E.frameRecM Z bas π s' :=
  congrArg CSSLine.ext (E.grecord_rebase_layeredJ P₀ _ _ _ _ _ _)

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The law of the composite with the layered engine** (Gottesman `arXiv:1310.2984v3`,
Theorem 1 and §§6–7; l.95): the formula of `Spec.towerLawM`, in which the engine with the pairs
as inputs is the engine `Spec.layeredJ P₀` sorted by the clock `Spec.clockTime P₀`, both in the
Born probabilities of its records and in the record shift of the frames of the towers
(`Spec.frameRecML`). -/
noncomputable def towerLawML (P₀ : ℕ) {β Out : Type} [Fintype β] [DecidableEq β]
    [DecidableEq Out] (ctl : β → (E.Lab → Bool) → Out) (basb : β → Fin B → Bool)
    (sel : (E.Lab → Bool) → β) (pick : β → Fin (Nt + Ni) ↪ Fin N)
    (w : Finset (JointLoc (towerCircs Z) E.Cells) → ℝ)
    (κN : Finset (JointLoc (towerCircs Z) E.Cells) → TowerRec (towerCircs Z) →
      E.Strategy × TowerChoice (towerCircs Z) → ℝ) (o : Out) : ℝ :=
  ∑ ω : JointSampleOf (towerCircs Z) E.Cells E.Strategy,
    w ω.1.1 * κN ω.1.1 ω.2 ω.1.2 * ∑ b : β,
      (∏ t ∈ (univ.map (pick b))ᶜ, (outs t (towerFault ω.1.1 ω.1.2.2 t) (ω.2 t)).trace).re *
        ∑ r : E.labsJ → Bool,
          if sel (CSSLine.ext r + E.frameRecML Z P₀ (basb b) (pick b) ω.2) = b ∧
              ctl b (CSSLine.ext r + E.frameRecML Z P₀ (basb b) (pick b) ω.2) = o then
            recDistI (rebase (E.layeredJ P₀ (ctl b)) fun l => (E.withFinal (basb b)).basis l.val)
              (E.towerInM Z outs (pick b) ω.1.1 ω.1.2.2 ω.2)
              (fun l => E.faultOf (E.cellFault ω.1.1
                (ω.1.2.1.val (CSSLine.ext r + E.frameRecML Z P₀ (basb b) (pick b) ω.2))) 0
                  l.val) r
          else 0

variable {β Out : Type} [Fintype β] [DecidableEq β] [DecidableEq Out]
  (ctl : β → (E.Lab → Bool) → Out) (basb : β → Fin B → Bool) (sel : (E.Lab → Bool) → β)
  (pick : β → Fin (Nt + Ni) ↪ Fin N)

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The law with the layered engine is the law of the composite** (Gottesman
`arXiv:1310.2984v3`, l.95, Theorem 1 and §§6–7): for every start `P₀` of the clock, the law of
the engine sorted by the clock fed by the menu is `Spec.towerLawM`. Under the final bases of every
branch the layered engine has the Born probabilities of the records of `Spec.circJ`
(`Spec.recDistI_rebase_layeredJ`) and the record shift of the frames (`Spec.frameRecML_eq`). -/
theorem towerLawML_eq_towerLawM (P₀ : ℕ) (w : Finset (JointLoc (towerCircs Z) E.Cells) → ℝ)
    (κN : Finset (JointLoc (towerCircs Z) E.Cells) → TowerRec (towerCircs Z) →
      E.Strategy × TowerChoice (towerCircs Z) → ℝ) :
    E.towerLawML Z outs P₀ ctl basb sel pick w κN = E.towerLawM Z outs ctl basb sel pick w κN := by
  funext o
  unfold towerLawML towerLawM
  simp only [frameRecML_eq]
  refine Finset.sum_congr rfl fun ω _ => congrArg _ (Finset.sum_congr rfl fun b _ =>
    congrArg _ (Finset.sum_congr rfl fun r _ => ?_))
  split_ifs
  · exact E.recDistI_rebase_layeredJ P₀ _ _ _ _ r
  · rfl

variable {Z} in
-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The law with the layered engine does not depend on the order in which the towers read
their locations on disjoint qubits** (Gottesman `arXiv:1310.2984v3`, l.95): for every tower `t`
an order `o t` of all its locations without repetition, exchanging only locations on disjoint
qubits, the law with the layered engine and the towers read in these orders is the law of the
composite. -/
theorem towerLawML_withOrder (P₀ : ℕ)
    (outs : ∀ t, ((Z t).out.circ.Loc → Symp (Z t).out.circ.Q F2) →
      ((Z t).out.circ.Loc → F2) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ)
    (o : ∀ t, List (Z t).out.circ.Loc) (hn : ∀ t, (o t).Nodup) (hm : ∀ t l, l ∈ o t)
    (h : ∀ t, (Z t).out.circ.frag.Reorders (o t))
    (w : Finset (JointLoc (towerCircs Z) E.Cells) → ℝ)
    (κN : Finset (JointLoc (towerCircs Z) E.Cells) → TowerRec (towerCircs Z) →
      E.Strategy × TowerChoice (towerCircs Z) → ℝ) :
    E.towerLawML (fun t => (Z t).withOrder (o t) (hn t) (hm t) (h t)) outs P₀ ctl basb sel pick
        w κN =
      E.towerLawM Z outs ctl basb sel pick w κN :=
  (E.towerLawML_eq_towerLawM _ outs ctl basb sel pick P₀ w κN).trans
    (E.towerLawM_withOrder Z ctl basb sel pick outs o hn hm h w κN)

variable {Z} in
-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The law of the layered protocol** (Gottesman `arXiv:1310.2984v3`, l.95): when every tower
outputs the faulted output state of its circuit, the law of the menu is the law with the layered
towers, each read in nondecreasing time step of its schedule with the faulted output states of
the layered circuits, and the layered engine, read in nondecreasing time step of the clock. -/
theorem towerLawML_layered_towerOut (P₀ : ℕ) (w : Finset (JointLoc (towerCircs Z) E.Cells) → ℝ)
    (κN : Finset (JointLoc (towerCircs Z) E.Cells) → TowerRec (towerCircs Z) →
      E.Strategy × TowerChoice (towerCircs Z) → ℝ) :
    E.towerLawML (fun t => (Z t).layered) (fun t => (Z t).layered.out.towerOut) P₀ ctl basb sel
        pick w κN =
      E.towerLawM Z (fun t => (Z t).out.towerOut) ctl basb sel pick w κN :=
  (E.towerLawML_eq_towerLawM _ _ ctl basb sel pick P₀ w κN).trans
    (E.towerLawM_layered_towerOut Z ctl basb sel pick w κN)

end SingleShotBlocks.Phys.Spec
