/-
Copyright (c) 2027 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Symplectic.Pairs
import FTQCLean.Stabilizer.Syndrome
import FTQCLean.FT.Gadget.FrameGadgets
import FTQCLean.FT.Counting.FaultClusters.ClusterChannels
import FTQCLean.FT.Counting.Percolation.StabKovalevPryadko
import FTQCLean.Quantum.Code.Enumerators.WeightEnumerator
import FTQCLean.Stabilizer.Bounds.HashingBound
import FTQCLean.Stabilizer.LDPC.LocalSyndrome
import FTQCLean.Codes.Zoo.PackedStabilizer
import FTQCLean.Codes.Quantum.Surface.Seam.Schedule

/-!
# Local syndromes and site words are the canonical ones

The syndrome of a Pauli operator with respect to a family of checks is `Pauli.syndrome`
(Gottesman, Definition 3.10), and the identification of a binary symplectic vector with a word of
single-site pairs is `Symp.equivPi`. Several files define their own copies. This file states that
each copy is the canonical definition, so that lemmas proved for one apply to the others.

## Main statements

* `ClusterChannels.syn_toSymp`: `ClusterChannels.syn M P.toSymp = Pauli.syndrome M P`.
* `PauliFrame.syn_eq_stabSyn`, `PauliFrame.syn_toSymp`: the frame syndrome of `FrameGadgets` is
  the symplectic syndrome `StabCode.stabSyn` and, on the symplectic vectors of Pauli operators,
  `Pauli.syndrome`.
* `CheckWeight.syndrome_toSymp`, `PackedStab.syndrome_eq`: the linear-map syndrome of the LDPC
  bounds and the packed syndrome of the zoo are `Pauli.syndrome` on the Pauli operators of the
  symplectic vectors.
* `LatticeSurgery.Seam.syndrome_eq_mulVec`: the seam syndrome is an entry of `HZ *ᵥ x`.
* `Pauli.sympWord_eq`, `StabCode.sympEquivPi_eq`: the two local identifications of `Symp ι F2`
  with `ι → F2 × F2` are `Symp.equivPi`.
-/

variable {ι κ : Type*} [Fintype ι]

/-- The syndrome of `ClusterChannels`, read on the symplectic vector of a Pauli operator, is
`Pauli.syndrome`. -/
theorem ClusterChannels.syn_toSymp {ι κ : Type} [Fintype ι] (M : κ → Pauli ι) (P : Pauli ι) :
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

/-- The linear-map syndrome of `CheckWeight` is `Pauli.syndrome`. -/
theorem CheckWeight.syndrome_toSymp (M : κ → Pauli ι) (P : Pauli ι) :
    CheckWeight.syndrome (fun j => (M j).toSymp) P.toSymp = Pauli.syndrome M P :=
  rfl

/-- The packed syndrome of the zoo is `Pauli.syndrome` of the Pauli operators of the packed
rows. -/
theorem PackedStab.syndrome_eq (n : ℕ) (U : List PackedStab.Row) (v : Symp (Fin n) F2) :
    PackedStab.syndrome n U v =
      Pauli.syndrome (fun k => (GenPauli.ofSymp (PackedStab.fam n U k) : Pauli (Fin n)))
        (GenPauli.ofSymp v) := by
  funext k
  simp [PackedStab.syndrome, Pauli.syndrome_apply]

/-- The seam syndrome of row `r` is the entry `r` of the `Z` checks applied to the word. -/
theorem LatticeSurgery.Seam.syndrome_eq_mulVec {m : ℕ} (x : LatticeSurgery.Seam.Data m → F2)
    (r : LatticeSurgery.Seam.Row m) :
    LatticeSurgery.Seam.syndrome x r = Matrix.mulVec (LatticeSurgery.surfaceMergeHZ m) x (.inr r) :=
  rfl
