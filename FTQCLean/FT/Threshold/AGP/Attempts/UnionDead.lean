/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Attempts.SwitchFirst
import FTQCLean.FT.Threshold.CSSCircuit.SelectRoutedDead

/-!
# Faults on the unused attempts in the tower of simulations

At every level of the tower of simulations of a CSS circuit (`AGP.Compile.towerSel`), the
circuit with selected attempts is switched and its choices have disjoint qubits until they are
used (`AGP.Compile.isShaped_towerSel`). So the qubits of the attempts at a switch are dead after
it, and Kraus-form correctness of the circuit with classical control against the class of the
constant blocks `unionBlk` follows from that of its Pauli branches with the faults on the qubits
its locations act on, up to a Pauli operator on the qubits of the attempts
(`AGP.Compile.exists_kron_of_unionBlk_towerSel`).

This is the step, in the proof of the threshold of the tower under Definition 14.1, from the
class of `unionBlk` back to the faults of Definition 14.1: the class of `unionBlk` is used only
inside the proof, and the statements quantify over the realizations of Definition 14.1 on the
circuit with classical control (`CSSTower.SelectCircuit.noisySharedM_realizedIn_union`).

## Main statements

* `AGP.Compile.deadAfter_towerSel`: the attempts that a switch does not use are dead after it.
* `AGP.Compile.exists_kron_of_unionBlk_towerSel`,
  `AGP.Compile.map_pOp_eq_zero_of_unionBlk_towerSel`: **Kraus-form correctness against the
  class of `unionBlk` at every level of the tower, from that of the Pauli branches on the qubits
  of the locations**, up to a Pauli operator on the qubits of the attempts.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 14.1, Section 14.3.3; P. Aliferis, D. Gottesman and J. Preskill,
arXiv:quant-ph/0504218, §8.3.
-/

open Finset
open scoped Kronecker

namespace AGP

namespace Compile

open CSSTower (SelectCircuit)
open HilbertStrip HilbertStrip.CMCircuit PauliLift

variable {Out : Type} (C : CSSTower.Circuit Out) (hPI : C.IsPrepInit) (hMF : C.IsMeasFinal)
  (hMD : C.IsMeasDestructive)

include hPI hMF hMD in
/-- **The attempts that a switch does not use are dead after it**, at every level of the tower
(AGP, arXiv:quant-ph/0504218, §8.3). -/
theorem deadAfter_towerSel (k : ℕ) (h2 : 2 ≤ (towerSel C k).prog.length)
    {l : List (Fin ((towerSel C k).prog.length - 2 + 2))} (hl : l.Pairwise (· < ·)) :
    ((towerSel C k).routedCM h2).DeadAfter
      (fun x m => ↑((towerSel C k).unionBlk h2 x \ (towerSel C k).routedBlk h2 x m)) l :=
  SelectCircuit.deadAfter_routedCM h2 (isShaped_towerSel C hPI hMF hMD k).1
    (isShaped_towerSel C hPI hMF hMD k).2.2.1 hl

variable {R : Type} [Fintype R] [DecidableEq R]

include hPI hMF hMD in
/-- **Kraus-form correctness against the class of `unionBlk` in the tower** (Gottesman,
Definition 14.1, Section 14.3.3; AGP, arXiv:quant-ph/0504218, §8.3): at every level of the
tower, for a realization of Definition 14.1 on the circuit with classical control with the
constant blocks `unionBlk`, confined to `F`, along a list of locations in increasing order, a
linear map `f` that sends `(P t) ⊗ E` to `g o ⊗ Z` for every Pauli branch `t` with the faults on
the qubits of the locations reporting `o` and every Pauli operator `P` on the qubits of the
attempts sends the operator of every path to `g` of its outcomes times some `Z`. -/
theorem exists_kron_of_unionBlk_towerSel (k : ℕ) (h2 : 2 ≤ (towerSel C k).prog.length)
    {F : Finset (Fin ((towerSel C k).prog.length - 2 + 2))}
    (r : ((towerSel C k).routedCM h2).ViewRealization R univ)
    (hr : r.Meets F (((towerSel C k).routedCM h2).idealCond R)
      (((towerSel C k).routedCM h2).regCond ((towerSel C k).unionBlk h2) R))
    {l : List (Fin ((towerSel C k).prog.length - 2 + 2))} (hl : l.Pairwise (· < ·))
    {m : (towerSel C k).L → Bool} {A S : Type}
    (f : Matrix (((towerSel C k).Q → F2) × R) (((towerSel C k).Q → F2) × R) ℂ →ₗ[ℂ]
      Matrix (A × S) (A × S) ℂ)
    (g : ((towerSel C k).routedCM h2).OPath l → Matrix A A ℂ)
    (h : ∀ o, ∀ t ∈ ((towerSel C k).routedCM h2).branchSet F
        (fun x m => pauliMats ((towerSel C k).routedBlk h2 x m)) l m o,
      ∀ P ∈ (GenPauli.supportedOn (towerSel C k).attemptQubits :
        Subgroup (Pauli (towerSel C k).Q)),
        ∀ E : Matrix R R ℂ, ∃ Z, f ((Pauli.toMatrix P * t) ⊗ₖ E) = g o ⊗ₖ Z)
    (p : r.PIdx l) : ∃ Z, f (r.pOp l m p) = g (r.pOut l m p) ⊗ₖ Z :=
  SelectCircuit.exists_kron_of_unionBlk h2 (isShaped_towerSel C hPI hMF hMD k).1
    (isShaped_towerSel C hPI hMF hMD k).2.2.1 r hr hl f g h p

include hPI hMF hMD in
/-- **A linear identity against the class of `unionBlk` in the tower** (Gottesman, Section
14.3.3; AGP, arXiv:quant-ph/0504218, §8.3): a linear map vanishing on `(P t) ⊗ E` for every
Pauli branch `t` with the faults on the qubits of the locations and every Pauli operator `P` on
the qubits of the attempts vanishes on the operator of every path of every realization with the
constant blocks `unionBlk`, confined to `F`, along a list of locations in increasing order. -/
theorem map_pOp_eq_zero_of_unionBlk_towerSel (k : ℕ) (h2 : 2 ≤ (towerSel C k).prog.length)
    {F : Finset (Fin ((towerSel C k).prog.length - 2 + 2))}
    (r : ((towerSel C k).routedCM h2).ViewRealization R univ)
    (hr : r.Meets F (((towerSel C k).routedCM h2).idealCond R)
      (((towerSel C k).routedCM h2).regCond ((towerSel C k).unionBlk h2) R))
    {l : List (Fin ((towerSel C k).prog.length - 2 + 2))} (hl : l.Pairwise (· < ·))
    {m : (towerSel C k).L → Bool} {V : Type} [AddCommGroup V] [Module ℂ V]
    (f : Matrix (((towerSel C k).Q → F2) × R) (((towerSel C k).Q → F2) × R) ℂ →ₗ[ℂ] V)
    (h : ∀ o, ∀ t ∈ ((towerSel C k).routedCM h2).branchSet F
        (fun x m => pauliMats ((towerSel C k).routedBlk h2 x m)) l m o,
      ∀ P ∈ (GenPauli.supportedOn (towerSel C k).attemptQubits :
        Subgroup (Pauli (towerSel C k).Q)),
        ∀ E : Matrix R R ℂ, f ((Pauli.toMatrix P * t) ⊗ₖ E) = 0)
    (p : r.PIdx l) : f (r.pOp l m p) = 0 :=
  SelectCircuit.map_pOp_eq_zero_of_unionBlk h2 (isShaped_towerSel C hPI hMF hMD k).1
    (isShaped_towerSel C hPI hMF hMD k).2.2.1 r hr hl f h p

end Compile

end AGP
