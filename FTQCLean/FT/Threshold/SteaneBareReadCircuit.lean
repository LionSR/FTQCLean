/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneExtractionRows
import FTQCLean.FT.Threshold.SteaneBarePauli

/-! # Destructive Pauli-labelled QICLean readout of a Steane block

A single parallel layer destructively reads the seven wires in Z or X. Its
native Kraus indices are exactly the seven-bit records. Each local Pauli
fault occurs immediately before its measurement in the chosen basis. -/

open Matrix Finset QuantumCircuit Steane713.Ancilla
open Steane713.Syndrome.PauliHistory Steane713.Syndrome.Extraction

namespace Steane713.Syndrome.BareRead

abbrev Bank := Wire → Bare.Label

def exponents (v : Bank) : Label := (fun j => (v j).x (), fun j => (v j).z ())

def whole (v : Bank) : Pauli Wire := signed (exponents v) (fun j => (v j).phase)

theorem signed_matrix (v : Bank) : piKronecker (fun j => Bare.matrix (v j)) =
    Pauli.toMatrix (whole v) := by
  rw [whole, ← signed_columns]
  congr 1
  funext j
  ext t s
  have cond : (fun _ : Unit => t) = (fun i => s + (v j).x i) ↔ t = s + (v j).x () :=
    ⟨fun h => congrFun h (), fun h => funext fun | () => h⟩
  simp [Bare.matrix, localPauli, localMatrix, exponents, Pauli.toMatrix_apply, dotProduct,
    Pi.add_def, Pauli.phaseChar_toPhase, mul_ite, cond]
  rfl

noncomputable def basis : Axis → Matrix F2 F2 ℂ
  | .bit => 1
  | .phase => Qubit.hadamard

noncomputable def detector (a : Axis) (P : Bare.Label) : KrausFamily F2 Unit :=
  ⟨F2, fun m => Matrix.of fun _ b => (basis a * Bare.matrix P) m b⟩

noncomputable def layer (a : Axis) (v : Bank) :
    Layer (Geometry.sites Wire) KrausGate (fun _ => F2) (fun _ => Unit) :=
  Layer.ofOnsite fun i => detector a (v i)

noncomputable def circuit (a : Axis) (v : Bank) := Circuit.ofLayer (layer a v)

noncomputable def records (a : Axis) (v : Bank) : (circuit a v).Index ≃ Word where
  toFun p j := p.1.2 ⟨j, by simp [layer, Layer.ofOnsite]⟩
  invFun m := ⟨⟨fun b => (notMem_empty _ b.property).elim, fun j => m j.val⟩, ()⟩
  right_inv _ := rfl
  left_inv p := by
    obtain ⟨r,t⟩ := p
    have eq : (⟨fun b => (notMem_empty _ b.property).elim, fun j => r.2 j⟩ :
        (layer a v).Index) = r :=
      Prod.ext (funext fun b => (notMem_empty _ b.property).elim) rfl
    exact Sigma.ext eq (by cases t; rfl)

/-- A native destructive row with an independently specified incoming data Pauli.
The coefficient includes both the phase of the incoming operator and the product
phase from the seven measurement insertions. -/
theorem kraus_row (a : Axis) (v : Bank) (p : (circuit a v).Index) (E : Pauli Wire) (d : Ket) :
    (((circuit a v).kraus KrausGate.ev p) *ᵥ act E d) (fun _ => ()) =
      let m := records a v p
      let P := inBasis a (whole v * E)
      coefficient P m * basisMap a d (m - P.x) := by
  let m := records a v p
  have row : ((circuit a v).kraus KrausGate.ev p).row (fun _ => ()) =
      (piKronecker fun i : Wire => basis a * Bare.matrix (v i)).row m := by
    unfold circuit at p ⊢
    rw [Circuit.kraus_ofLayer]
    unfold layer
    rw [Layer.kraus_ofOnsite]
    rfl
  change ((_) ⬝ᵥ act E d) = _
  rw [show (fun j => (circuit a v).kraus KrausGate.ev p (fun _ => ()) j) = _ from row]
  change ((piKronecker fun i : Wire => basis a * Bare.matrix (v i)) *ᵥ act E d) m = _
  rw [← piKronecker_mul (fun _ : Wire => basis a) (fun i => Bare.matrix (v i)),
    signed_matrix, ← mulVec_mulVec]
  have combine : Pauli.toMatrix (whole v) *ᵥ act E d = act (whole v * E) d := by
    simp only [act, mulVec_mulVec, map_mul]
  rw [combine]
  have changeBasis (k : Ket) : (piKronecker fun _ : Wire => basis a) *ᵥ k = basisMap a k := by
    cases a
    · simp [basis, basisMap, piKronecker_one]
    · rfl
  rw [changeBasis]
  exact measured_pauli a _ _ _

end Steane713.Syndrome.BareRead
