/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceSyndromeConsistency

/-!
# One false terminal ancilla bit defeats exact code-space preservation

Take a clean run on any normalized codeword, at any distance at least
two. An X at the final Z-scan readout of the corner check forces the
decoder to apply a correction with nonzero syndrome. The displayed
tape has unit weight, and its output is outside the code. This rules
out keeping the present exact good-step law unchanged at that boundary.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (bitSign sign_add)

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction

open LatticeSurgery.Seam.Time

namespace MemoryDraw

variable {m : ℕ} (T : ℕ)

def checkCorner (a : ℕ) : OldZ (a + 1) := .inl (0, 0)

def wrong (a : ℕ) : Early.OldWord (a + 1) := Pi.single (checkCorner a) 1

theorem single_report (a : ℕ) (w : OldZ (a + 1) ⊕ Patches (a + 1)) (t : Pulse) :
    readFault (wrong a) w t ≠ 0 ↔ w = .inl (checkCorner a) ∧ t = last := by
  rcases w with c|q <;> rcases t with _|b|_ <;>
    simp [last, readFault, wrong, Pi.single_apply]

theorem column (a : ℕ) :
    capH (a + 1) *ᵥ Pi.single (corner (a + 1)) 1 = wrong a := by
  funext u
  rw [Matrix.mulVec, dotProduct_single, mul_one]
  rcases u with ⟨i, j⟩|u
  · have h : (0 : ℕ) = j.val ↔ j = 0 :=
      ⟨fun h => Fin.ext h.symm, fun h => by rw [h]; rfl⟩
    simp [corner, capH, openRepCheck, wrong, checkCorner, Pi.single_apply, h]
    split_ifs <;> simp_all
  · simp [corner, capH, wrong, checkCorner]

theorem slip (s : Early.OldWord m) {ψ : Early.Word m → ℂ} (enc : ψ ∈ (incoming m).codeSpace) :
    expanded 0 (readFault s) 0 (terminalTape T s) *ᵥ ψ =
      shift (correctX (terminalTape T s)) *ᵥ ψ := by
  rw [expanded, no_phase, zph_zero, Matrix.one_mul, Scan.cleanX, Scan.read_record, project_eq]
  change (xSynProj 0 * (shift _ * (synProj (s + s) *
    beforeTerminal (0 : MemoryDraw m T) 0))) *ᵥ ψ = _
  rw [F2.vec_add_self, ← Matrix.mul_assoc (xSynProj _) (shift _), xSynProj,
    ZFrame.xMeas_mul_shift]
  simp only [← Matrix.mulVec_mulVec, clean_before enc, zero_syndrome enc]
  rw [show xMeas (mergePatchHX m) 0 *ᵥ ψ = ψ from x_zero enc]

theorem read_obstruction (a : ℕ) {ψ : Early.Word (a + 1) → ℂ}
    (enc : ψ ∈ (incoming (a + 1)).codeSpace) (unit : mass ψ = 1) :
    let s := wrong a
    let out := expanded 0 (readFault s) 0 (terminalTape T s) *ᵥ ψ
    mass out = 1 ∧ out ∉ (incoming (a + 1)).codeSpace := by
  intro s out
  dsimp only [out, s]
  rw [slip T _ enc]
  constructor
  · rw [shift, Register.mass_isometry ((Matrix.conjTranspose_mul_of_mem_unitaryGroup
      (Pauli.toMatrix_mem_unitaryGroup _))), unit]
  · apply shift_outside _ enc
    · intro h
      rw [h, mass_zero] at unit
      exact zero_ne_one unit
    · rw [← capH_mulVec, ← column, forced, capH_mulVec]
      exact corner_detected a

end MemoryDraw

end LatticeSurgery.Seam.Parallel.Memory.Extraction
