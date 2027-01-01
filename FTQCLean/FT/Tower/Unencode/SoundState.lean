/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Unencode.ZInput

/-!
# The final error of a `Z`-type input error on the prepared state

Every qubit of a fragment starts in `|0⟩`, which a Pauli error of `Z` type fixes. Such an input
error `v` is therefore physically trivial, but the frame semantics carries it to the end of the
fragment as the final error `Frag.outFrame v 0`. This file shows what that final error does to the
prepared state: a Pauli operator with symplectic vector `outFrame v 0` maps the (unnormalized)
state left by the record `r` shifted by the flip of `v` to the state left by `r`
(`Frag.toMatrix_cliffordAut_conj_branch`); when `v` flips no measurement, it stabilizes the state
left by every record (`Frag.toMatrix_cliffordAut_conj_branch_of_flip`).

This is the logical half of the soundness of unencoding (Gottesman, `arXiv:1310.2984v3`,
Section 6, lines 449–502; Aliferis–Gottesman–Preskill, `quant-ph/0504218`, §5): a good encoded
preparation may leave a logical error of `Z` type, such as `Z̄` on `|0̄⟩` (Gottesman,
Definition 10.14), which reaches the unencoded output as the final error of the logical circuit
from a `Z`-type input error (`Gadgets.Unenc.logOut`); on the prepared state it acts as a
stabilizer, or as the change of branch caused by the flipped record.

## Main statements

* `FTQCLean.Tower.Frag.toSymp_cliffordAut_ofSymp`: the Clifford part of the flat circuit of a
  fragment carries an input error to its final error.
* `FTQCLean.Tower.Frag.toMatrix_cliffordAut_conj_branch`: the final error of a `Z`-type input
  error maps the state of the shifted record to the state of the record.
* `FTQCLean.Tower.Frag.toMatrix_cliffordAut_conj_branch_of_flip`: it stabilizes every branch
  state when the input error flips no measurement.
-/

open Matrix FTQCLean.Semantics

namespace FTQCLean.Tower

namespace Frag

variable {Q : Type} [Fintype Q] [DecidableEq Q] (P : Frag Q)

theorem toSymp_cliffordAut_map_instr {α : Type*} (op : α → Op Q) (l : List α) (E : Pauli Q) :
    ((_root_.FlatCircuit.cliffordAut (l.map fun a => (op a).instr)) E).toSymp =
      l.foldl (errStep op 0) E.toSymp := by
  induction l generalizing E with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, _root_.FlatCircuit.cliffordAut_cons, PauliAut.mul_apply, ih,
      Op.toSymp_instr_apply, List.foldl_cons]
    simp [errStep]

/-- **The Clifford part of a fragment carries an input error to its final error**: the
symplectic vector of the input error `v` conjugated by the Clifford gates of the flat circuit is
the final error `outFrame v 0`. -/
theorem toSymp_cliffordAut_ofSymp (v : Symp Q F2) :
    (P.flat.cliffordAut (GenPauli.ofSymp v : Pauli Q)).toSymp = P.outFrame v 0 := by
  rw [outFrame_eq, flat, toSymp_cliffordAut_map_instr, GenPauli.toSymp_ofSymp]

/-- **The final error of a `Z`-type input error on the branch states** (Gottesman,
`1310.2984v3`, Section 6, lines 449–502; Delfosse–Paetznick, `2304.05943`, Proposition 1). Let
`v` be an input error of `Z` type, `E` its Pauli operator and `sh` the flip of the measurement
record it causes. The Pauli operator `cliffordAut E`, whose symplectic vector is the final error
`outFrame v 0` (`toSymp_cliffordAut_ofSymp`), maps the unnormalized state left by the record
`r + sh` to the state left by `r`. -/
theorem toMatrix_cliffordAut_conj_branch {v : Symp Q F2} (hv : Symp.x v = 0)
    (r : Fin P.flat.numMeas → F2) :
    Pauli.toMatrix (P.flat.cliffordAut (GenPauli.ofSymp v : Pauli Q)) *
        (FlatCircuit.branchOp P.flat (r + P.flat.pauliFlipVec 0 (GenPauli.ofSymp v))
          * (Matrix.pureProj (Pi.single 0 1)) *
          (FlatCircuit.branchOp P.flat (r + P.flat.pauliFlipVec 0 (GenPauli.ofSymp v)))ᴴ) *
        (Pauli.toMatrix (P.flat.cliffordAut (GenPauli.ofSymp v : Pauli Q)))ᴴ =
      FlatCircuit.branchOp P.flat r * (Matrix.pureProj (Pi.single 0 1))
        * (FlatCircuit.branchOp P.flat r)ᴴ := by
  have h := FlatCircuit.branchOp_mul_toMatrix P.flat r (GenPauli.ofSymp v : Pauli Q)
  set B := FlatCircuit.branchOp P.flat r
  set B' := FlatCircuit.branchOp P.flat (r + P.flat.pauliFlipVec 0 (GenPauli.ofSymp v))
  set M := Pauli.toMatrix (GenPauli.ofSymp v : Pauli Q)
  set W := Pauli.toMatrix (P.flat.cliffordAut (GenPauli.ofSymp v : Pauli Q))
  calc W * (B' * (Matrix.pureProj (Pi.single 0 1)) * B'ᴴ) * Wᴴ
    = (W * B') * (Matrix.pureProj (Pi.single 0 1)) * (W * B')ᴴ := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = B * (M * (Matrix.pureProj (Pi.single 0 1)) * Mᴴ) * Bᴴ := by
        rw [← h, Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = B * (Matrix.pureProj (Pi.single 0 1)) * Bᴴ := by rw [toMatrix_mul_ρ₀ hv]

/-- **The final error of a `Z`-type input error stabilizes the prepared state** when the input
error flips no measurement (for instance when the fragment has none): it fixes the unnormalized
state left by every record. -/
theorem toMatrix_cliffordAut_conj_branch_of_flip {v : Symp Q F2} (hv : Symp.x v = 0)
    (hsh : P.flat.pauliFlipVec 0 (GenPauli.ofSymp v : Pauli Q) = 0)
    (r : Fin P.flat.numMeas → F2) :
    Pauli.toMatrix (P.flat.cliffordAut (GenPauli.ofSymp v : Pauli Q)) *
        (FlatCircuit.branchOp P.flat r * (Matrix.pureProj (Pi.single 0 1))
          * (FlatCircuit.branchOp P.flat r)ᴴ) *
        (Pauli.toMatrix (P.flat.cliffordAut (GenPauli.ofSymp v : Pauli Q)))ᴴ =
      FlatCircuit.branchOp P.flat r * (Matrix.pureProj (Pi.single 0 1))
        * (FlatCircuit.branchOp P.flat r)ᴴ := by
  have h := P.toMatrix_cliffordAut_conj_branch hv r
  rwa [hsh, add_zero] at h

end Frag

end FTQCLean.Tower
