/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.Factory.CheckHistory

/-! # Every raw verifier record of a multi-location factory fault history -/

open Matrix Finset QuantumCircuit Steane713.Ancilla.QIC Steane713.Syndrome
open Steane713.Syndrome.CNOT Steane713.Syndrome.PauliHistory Steane713.Syndrome.Extraction
open GateTeleportation (tensorBlock)

namespace Steane713.Ancilla.FactoryHistory

/-- Assign the unique joint central phase to the candidate so that the tensor
product reproduces the entire signed operator. -/
def part (P : JointPauli) (b : Bool) : Pauli Wire :=
  ⟨fun j => P.x (b,j), fun j => P.z (b,j), if b then 0 else P.phase⟩

theorem rejoin (P : JointPauli) : Gadget.twoBlockPauli (part P false,part P true) = P := by
  ext ⟨b,j⟩
  · cases b <;> simp [part]
  · cases b <;> simp [part]
  · simp [part]

def candidate (h : History) := part (finalFrame h) false
def verifierFrame (h : History) := part (finalFrame h) true

noncomputable def circuit (h : History) := factoryWith (body h)

noncomputable def output (h : History) (m : Word) : Ket :=
  ((circuit h).kraus KrausGate.ev (pathWith (body h) m)).col (fun _ => ())

noncomputable def weight (h : History) (m : Word) : ℂ :=
  coefficient (verifierFrame h) m * zeroKet (m - (verifierFrame h).x)

/-- Exact native Kraus semantics, without an acceptance or fault-count premise. -/
theorem kraus (h : History) (p : (circuit h).Index) :
    ((circuit h).kraus KrausGate.ev p).col (fun _ => ()) =
      weight h (rawWith (body h) p) • act (candidate h) zeroKet := by
  trans read (rawWith (body h) p) (cells (acted (finalFrame h) (tensorBlock zeroKet zeroKet)))
  · exact factoryWith_kraus _ _ (body_run h) p
  have eq := rejoin (finalFrame h)
  change read _ (cells (acted (finalFrame h) (tensorBlock _ _))) = _
  conv_lhs => rw [← eq]
  change read _ (cells ((errorOp (candidate h) (verifierFrame h)) (tensorBlock _ _))) = _
  rw [error_product, cells_product]
  funext x
  change act (candidate h) zeroKet x * act (verifierFrame h) zeroKet (rawWith (body h) p) = _
  have row := measured_pauli .bit (verifierFrame h) zeroKet (rawWith (body h) p)
  change act (verifierFrame h) zeroKet _ = weight h _ at row
  rw [row]
  exact mul_comm ..

theorem output_eq (h : History) (m : Word) :
    output h m = weight h m • act (candidate h) zeroKet := by
  exact (kraus h (pathWith (body h) m)).trans (by rw [rawWith_pathWith])

theorem weight_eq (h : History) (m : Word) : weight h m = act (verifierFrame h) zeroKet m :=
  (measured_pauli .bit (verifierFrame h) zeroKet m).symm

theorem weight_mass (h : History) : ∑ m, Complex.normSq (weight h m) = 1 := by
  simp only [weight_eq]
  exact (vecNormSq_mulVec_of_mem_unitaryGroup (Pauli.toMatrix_mem_unitaryGroup _) _).trans
      zeroKet_mass

theorem weight_ne_zero (h : History) (m : Word) :
    weight h m ≠ 0 ↔ m - (verifierFrame h).x ∈ S := by
  have unit : coefficient (verifierFrame h) m ≠ 0 := fun z => by
    simpa only [z, Complex.normSq_zero, zero_ne_one] using coefficient_mass (verifierFrame h) m
  by_cases mem : m - (verifierFrame h).x ∈ S <;>
    simp [weight, zeroKet_apply, mem, unit, scale_ne_zero]

/-- Nonzero records lie in one verifier coset. Hence their actual acceptance
bit is deterministic within this classical history, even for many faults. -/
theorem actual_accept {h : History} {m : Word} (nz : weight h m ≠ 0) :
    accepts m = accepts (verifierFrame h).x := by
  have inS := (weight_ne_zero h m).mp nz
  apply Bool.eq_iff_iff.mpr
  simp only [accepts_iff]
  exact ⟨fun hm => by simpa using S.sub_mem hm inS,
    fun hx => by simpa using S.add_mem inS hx⟩

/-- The normalization predicts exactly the physical first-success result,
including `none` when both actual verifier records reject. -/
theorem first_success {h₀ h₁ : History} {m₀ m₁ : Word}
    (nz₀ : weight h₀ m₀ ≠ 0) (nz₁ : weight h₁ m₁ ≠ 0) :
    firstAccepted m₀ m₁ = firstAccepted (verifierFrame h₀).x (verifierFrame h₁).x := by
  simp only [firstAccepted, actual_accept nz₀, actual_accept nz₁]

end Steane713.Ancilla.FactoryHistory
