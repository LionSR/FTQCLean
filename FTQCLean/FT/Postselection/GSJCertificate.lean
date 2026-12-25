/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Gate
import FTQCLean.Stabilizer.ColorCode

/-!
# The single-fault certificate of the GSJ `d = 3` check circuit

The Clifford part of the double-cat check `make_chunk_d3_double_cat_check` of Gidney, Shutty and
Jones (arXiv:2409.17595), on 13 qubits:
* data qubits `dq = ![5, 10, 8, 11, 3, 7, 0]`, labelled so that the faces of `ColorCode2D.tri7`
  are the plaquettes of the circuit;
* partners `1, 2, 4, 6, 9, 12`;
* nine layers: four CNOT layers, the root measurement `MX 5` with reset (`meas`), and the four
  CNOT layers in reverse.

A single Pauli fault after a layer is propagated through the remaining layers by the action of
the CNOT on Pauli operators (`Pauli.cnotFun`, the conjugation of `Clifford.cnot`). At `meas` a `Z`
on the root rejects it, and an `X` on the root is absorbed. At the end a `Z` on a partner
rejects it, since the partners are measured in `X`.

The certificate `cert`: every fault is rejected, or the data part `F` of its frame, or
`F X^{⊗ 7}`, has a support that carries no nonzero codeword of the Hamming kernel of `tri7`.
It is checked by kernel `decide` (`cert_eq_true`).
-/

open Pauli ColorCode2D Matrix

namespace GSJCertificate

/-- The data qubits, in the labels of `tri7`. -/
def dq : Fin 7 → Fin 13 := ![5, 10, 8, 11, 3, 7, 0]

/-- The partners. -/
def partners : List (Fin 13) := [1, 2, 4, 6, 9, 12]

/-- A layer of the Clifford part. -/
inductive Layer
  | cx (l : List (Fin 13 × Fin 13))
  | meas

open Layer

/-- The layers. -/
def layers : List Layer :=
  [cx [(1, 0), (9, 8), (6, 7), (4, 5), (2, 3), (12, 11)], cx [(3, 1), (5, 6), (9, 12)],
   cx [(5, 3), (9, 10)], cx [(5, 9)], meas, cx [(5, 9)], cx [(5, 3), (9, 10)],
   cx [(3, 1), (5, 6), (9, 12)], cx [(1, 0), (9, 8), (6, 7), (12, 11), (4, 5), (2, 3)]]

/-- A frame through a layer, `none` if rejected. -/
def step : Option (Pauli (Fin 13)) → Layer → Option (Pauli (Fin 13))
  | none, _ => none
  | some P, cx l => some (l.foldl (fun P g => cnotFun g.1 g.2 P) P)
  | some P, meas => if P.z 5 = 1 then none else some ⟨Function.update P.x 5 0, P.z, P.phase⟩

/-- A frame after layer `k`, propagated to the end. -/
def prop (k : ℕ) (E : Pauli (Fin 13)) : Option (Pauli (Fin 13)) :=
  (layers.drop k).foldl step (some E)

/-- The data part of a frame. -/
def restr (P : Pauli (Fin 13)) : Pauli (Fin 7) := ⟨P.x ∘ dq, P.z ∘ dq, P.phase⟩

/-- `X` on every data qubit. -/
def xAll : Pauli (Fin 7) := ⟨1, 0, 0⟩

/-- No nonzero Hamming codeword is supported on the support of `F`. -/
def NoKernel (F : Pauli (Fin 7)) : Prop :=
  ∀ x : Fin 7 → F2, (∀ i, F.x i = 0 → F.z i = 0 → x i = 0) → tri7.checkMatrix *ᵥ x = 0 → x = 0

instance (F : Pauli (Fin 7)) : Decidable (NoKernel F) := by unfold NoKernel; infer_instance

/-- A frame passes: rejected at the end, or its data part is harmless. -/
def Passes (P : Pauli (Fin 13)) : Prop :=
  (∃ p ∈ partners, P.z p = 1) ∨ NoKernel (restr P) ∨ NoKernel (restr P * xAll)

instance (P : Pauli (Fin 13)) : Decidable (Passes P) := by unfold Passes; infer_instance

/-- The single Pauli on the qubit `q`. -/
def single (q : Fin 13) (a b : F2) : Pauli (Fin 13) := ⟨Pi.single q a, Pi.single q b, 0⟩

/-- The single faults: `X`, `Y`, `Z` on every qubit after every layer (`k = 0` is after the
first `T†` layer), and the nine two-qubit Paulis on the qubits of every CNOT after its layer. -/
def faults : List (ℕ × Pauli (Fin 13)) :=
  let P : List (F2 × F2) := [(1, 0), (1, 1), (0, 1)]
  (List.range 10).flatMap fun k =>
    (List.finRange 13).flatMap (fun q => P.map fun ab => (k, single q ab.1 ab.2)) ++
    match layers[k - 1]? with
    | some (cx l) => if k = 0 then [] else l.flatMap fun g => P.flatMap fun a => P.map fun b =>
        (k, single g.1 a.1 a.2 * single g.2 b.1 b.2)
    | _ => []

/-- **The certificate.** -/
def cert : Bool := faults.all fun f => match prop f.1 f.2 with
  | none => true
  | some P => decide (Passes P)

theorem cert_eq_true : cert = true := by decide +kernel

end GSJCertificate
