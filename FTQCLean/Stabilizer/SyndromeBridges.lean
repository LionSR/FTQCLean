/-
Copyright (c) 2027 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Symplectic.Pairs
import FTQCLean.Stabilizer.Syndrome
import FTQCLean.FT.Gadget.FrameGadgets
import FTQCLean.FT.Gadget.Teleportation.HierarchyTeleportation
import FTQCLean.FT.Counting.FaultClusters.ClusterChannels
import FTQCLean.FT.Counting.Percolation.StabKovalevPryadko
import FTQCLean.Quantum.Code.Enumerators.WeightEnumerator
import FTQCLean.Stabilizer.Bounds.HashingBound

/-!
# Local syndromes and site words are the canonical ones

The syndrome of a Pauli operator with respect to a family of checks is `Pauli.syndrome`
(Gottesman, Definition 3.10), and the identification of a binary symplectic vector with a word of
single-site pairs is `Symp.equivPi`. Several files define their own copies. This file states that
each copy is the canonical definition, so that lemmas proved for one apply to the others.

## Main statements

* `HierarchyTeleportation.pauliSyn_eq`: `pauliSyn = Pauli.syndrome`.
* `ClusterChannels.syn_toSymp`: `ClusterChannels.syn M P.toSymp = Pauli.syndrome M P`.
* `PauliFrame.syn_eq_stabSyn`, `PauliFrame.syn_toSymp`: the frame syndrome of `FrameGadgets` is
  the symplectic syndrome `StabCode.stabSyn` and, on the symplectic vectors of Pauli operators,
  `Pauli.syndrome`.
* `Pauli.sympWord_eq`, `StabCode.sympEquivPi_eq`: the two local identifications of `Symp ι F2`
  with `ι → F2 × F2` are `Symp.equivPi`.
-/

variable {ι κ : Type*} [Fintype ι]

/-- The syndrome of `HierarchyTeleportation` is `Pauli.syndrome`. -/
theorem HierarchyTeleportation.pauliSyn_eq (M : κ → Pauli ι) (Q : Pauli ι) :
    HierarchyTeleportation.pauliSyn M Q = Pauli.syndrome M Q :=
  rfl

/-- The syndrome of `ClusterChannels`, read on the symplectic vector of a Pauli operator, is
`Pauli.syndrome`. -/
theorem ClusterChannels.syn_toSymp {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (M : κ → Pauli ι) (P : Pauli ι) :
    ClusterChannels.syn M P.toSymp = Pauli.syndrome M P :=
  rfl

/-- The frame syndrome of `FrameGadgets` is `StabCode.stabSyn` (the symplectic form is symmetric
over `F2`). -/
theorem PauliFrame.syn_eq_stabSyn (M : κ → Symp ι F2) (e : Symp ι F2) :
    PauliFrame.syn M e = StabCode.stabSyn M e := by
  funext j
  exact Symp.form_comm _ _

/-- The frame syndrome of `FrameGadgets`, on the symplectic vector of a Pauli operator, is
`Pauli.syndrome` of the checks. -/
theorem PauliFrame.syn_toSymp (M : κ → Pauli ι) (P : Pauli ι) :
    PauliFrame.syn (fun j => (M j).toSymp) P.toSymp = Pauli.syndrome M P := by
  funext j
  exact Symp.form_comm _ _

omit [Fintype ι] in
/-- The identification of `WeightEnumerator` is `Symp.equivPi`. -/
theorem Pauli.sympWord_eq : (Pauli.sympWord ι : Symp ι F2 ≃ (ι → F2 × F2)) =
    (Symp.equivPi ι F2).toEquiv :=
  rfl

omit [Fintype ι] in
/-- The identification of `HashingBound` is `Symp.equivPi`. -/
theorem StabCode.sympEquivPi_eq : (StabCode.sympEquivPi : Symp ι F2 ≃ (ι → F2 × F2)) =
    (Symp.equivPi ι F2).toEquiv :=
  rfl
