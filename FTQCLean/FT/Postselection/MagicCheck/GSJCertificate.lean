/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Cert.Chunks
import FTQCLean.Clifford.Circuit
import FTQCLean.Stabilizer.TopologicalCodes.ColorCode
import FTQCLean.FT.Postselection.MagicCheck.Circuit

/-!
# The single-fault certificate of the GSJ `d = 3` check circuit

The Clifford part of the double-cat check `make_chunk_d3_double_cat_check` of Gidney, Shutty and
Jones (arXiv:2409.17595), on 13 qubits:
* data qubits `dq = ![5, 10, 8, 11, 3, 7, 0]`, labelled so that the faces of `ColorCode2D.tri7`
  are the plaquettes of the circuit;
* partners `1, 2, 4, 6, 9, 12`;
* the forward half `gA` (four CNOT layers), the root measurement `MX 5` with reset, and the
  backward half `gB = gA.reverse`. In the circuit of GSJ the last layer lists its six disjoint
  CNOTs in another order, which is the same operator.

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

/-- The forward half: the four CNOT layers, gate by gate. -/
def gA : CliffordCircuit (Fin 13) :=
  [(1, 0), (9, 8), (6, 7), (4, 5), (2, 3), (12, 11), (3, 1), (5, 6), (9, 12), (5, 3), (9, 10),
   (5, 9)].map fun g => if h : g.1 ≠ g.2 then .CNOT g.1 g.2 h else .pauli 1

/-- The backward half: the forward half reversed. -/
def gB : CliffordCircuit (Fin 13) := gA.reverse

/-- `X` on the root. -/
def x5 : Pauli (Fin 13) := ⟨Pi.single 5 1, 0, 0⟩

/-- The root measurement on frames: a `Z` rejects, an `X` is absorbed. -/
def meas (P : Pauli (Fin 13)) : Option (Pauli (Fin 13)) :=
  if P.z 5 = 1 then none else some ⟨Function.update P.x 5 0, P.z, P.phase⟩

/-- A frame from a position of the forward half (`true`) or of the backward half (`false`). -/
def prop : Bool × ℕ → Pauli (Fin 13) → Option (Pauli (Fin 13))
  | (true, i), E => (meas (CliffordCircuit.apply (gA.drop i) E)).map (CliffordCircuit.apply gB)
  | (false, j), E => some (CliffordCircuit.apply (gB.drop j) E)

/-- The data part of a frame. -/
def restr (P : Pauli (Fin 13)) : Pauli (Fin 7) := ⟨P.x ∘ dq, P.z ∘ dq, P.phase⟩

/-- No nonzero Hamming codeword is supported on the support of `F`. -/
def NoKernel (F : Pauli (Fin 7)) : Prop :=
  ∀ x : Fin 7 → F2, (∀ i, F.x i = 0 → F.z i = 0 → x i = 0) → tri7.checkMatrix *ᵥ x = 0 → x = 0

instance (F : Pauli (Fin 7)) : Decidable (NoKernel F) := by unfold NoKernel; infer_instance

/-- A frame passes: rejected at the end, or its data part is harmless. -/
def Passes (P : Pauli (Fin 13)) : Prop :=
  (∃ p ∈ partners, P.z p = 1) ∨ NoKernel (restr P) ∨ NoKernel (restr P * CheckCircuit.xAll)

instance (P : Pauli (Fin 13)) : Decidable (Passes P) := by unfold Passes; infer_instance

/-- The single Pauli on the qubit `q`. -/
def single (q : Fin 13) (a b : F2) : Pauli (Fin 13) := ⟨Pi.single q a, Pi.single q b, 0⟩

/-- The single faults: `X`, `Y`, `Z` on every qubit after every layer, and the nine
two-qubit Paulis on the qubits of every CNOT after its layer. The positions are the layer
boundaries: after `0, 6, 9, 11, 12` gates of the forward half, and after `0, 1, 3, 6, 12` gates
of the backward half (`(false, 0)` is just after the root measurement and reset). -/
def faults : List ((Bool × ℕ) × Pauli (Fin 13)) :=
  let P : List (F2 × F2) := [(1, 0), (1, 1), (0, 1)]
  let pos : List ((Bool × ℕ) × List (Fin 13 × Fin 13)) :=
    [((true, 0), []), ((true, 6), [(1, 0), (9, 8), (6, 7), (4, 5), (2, 3), (12, 11)]),
     ((true, 9), [(3, 1), (5, 6), (9, 12)]), ((true, 11), [(5, 3), (9, 10)]),
     ((true, 12), [(5, 9)]), ((false, 0), []), ((false, 1), [(5, 9)]),
     ((false, 3), [(9, 10), (5, 3)]), ((false, 6), [(9, 12), (5, 6), (3, 1)]),
     ((false, 12), [(12, 11), (2, 3), (4, 5), (6, 7), (9, 8), (1, 0)])]
  pos.flatMap fun (k, l) =>
    (List.finRange 13).flatMap (fun q => P.map fun ab => (k, single q ab.1 ab.2)) ++
    l.flatMap fun g => P.flatMap fun a => P.map fun b =>
      (k, single g.1 a.1 a.2 * single g.2 b.1 b.2)

/-- **The certificate.** -/
def cert : Bool := faults.all fun f => match prop f.1 f.2 with
  | none => true
  | some P => decide (Passes P)

/-- The test of one fault. -/
def faultOK (f : (Bool × ℕ) × Pauli (Fin 13)) : Bool := match prop f.1 f.2 with
  | none => true
  | some P => decide (Passes P)

/- The certificate in ten chunks of 61 of the 606 faults, each its own kernel decision. -/

theorem faultOK_0 : ((faults.drop (61 * 0)).take 61).all faultOK = true := by decide +kernel

theorem faultOK_1 : ((faults.drop (61 * 1)).take 61).all faultOK = true := by decide +kernel

theorem faultOK_2 : ((faults.drop (61 * 2)).take 61).all faultOK = true := by decide +kernel

theorem faultOK_3 : ((faults.drop (61 * 3)).take 61).all faultOK = true := by decide +kernel

theorem faultOK_4 : ((faults.drop (61 * 4)).take 61).all faultOK = true := by decide +kernel

theorem faultOK_5 : ((faults.drop (61 * 5)).take 61).all faultOK = true := by decide +kernel

theorem faultOK_6 : ((faults.drop (61 * 6)).take 61).all faultOK = true := by decide +kernel

theorem faultOK_7 : ((faults.drop (61 * 7)).take 61).all faultOK = true := by decide +kernel

theorem faultOK_8 : ((faults.drop (61 * 8)).take 61).all faultOK = true := by decide +kernel

theorem faultOK_9 : ((faults.drop (61 * 9)).take 61).all faultOK = true := by decide +kernel

theorem cert_eq_true : cert = true :=
  Chunks.all_of_chunks faultOK 61 10 faults (by decide +kernel) fun k hk => by
    interval_cases k
    exacts [faultOK_0, faultOK_1, faultOK_2, faultOK_3, faultOK_4, faultOK_5, faultOK_6,
      faultOK_7, faultOK_8, faultOK_9]

end GSJCertificate
