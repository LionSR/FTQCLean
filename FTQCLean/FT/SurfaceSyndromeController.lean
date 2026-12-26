/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceSyndromeDevice

/-!
# An adaptive controller evaluated with the physical memory matrices

Each gate, including each sweep idle, uses the actual repeated circuit.
The continuation sees only its public output. Homogeneity of the full
remaining controller eliminates the circuit sign on each private branch.
This argument also covers failed draws without postselection.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (bitSign sign_add)

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction

open LatticeSurgery.Seam.Parallel.Register
open LatticeSurgery.Seam.Parallel.Register.Factory
open PatchRegister

variable {n m s k : ℕ} {Y : Type} [DecidableEq Y]

namespace DeviceDraw

noncomputable def actual (d : DeviceDraw m) (p : Patch m) : Act n → Register.Instrument n m
  | .gate g i j h => ⟨Tape m m, MemoryDraw.gate (memory d) g i j, fun _ => 0,
      MemoryDraw.gate_complete _ _ h⟩
  | a => a.actual ((device d).site p)

private theorem unit_sign (a : F2) : Complex.normSq (bitSign a) = 1 := by
  simp [bitSign]

theorem eval_eq (d : DeviceDraw m) (p : Patch m) (a : Act n)
    (C : F2 → (SurfReg n m → ℂ) → ℝ)
    (hs : ∀ b e ψ, C b (bitSign e • ψ) = C b ψ) (ψ : SurfReg n m → ℂ) :
    (actual d p a).eval C ψ = (a.actual ((device d).site p)).eval C ψ := by
  cases a with
  | read | merge => rfl
  | gate g i j h =>
    obtain ⟨e, k⟩ := gate d g i j
    change ∑ r, C 0 (MemoryDraw.gate (memory d) g i j r *ᵥ ψ) =
      ∑ r, C 0 ((device d).memory.applyGate g i j r *ᵥ ψ)
    exact sum_congr rfl fun r _ => by rw [k, Matrix.smul_mulVec, hs]

theorem controller (P : Controller n s Y k) (D : Fin k → Fin s → DeviceDraw m)
    (v : Fin k → Fin s → Patch m) (ψ : SurfReg n m → ℂ) (y : Y) :
    P.eval (fun i c => actual (D i c) (v i c)) ψ y =
      P.eval (fun i c a => a.actual ((device (D i c)).site (v i c))) ψ y := by
  induction P generalizing ψ with
  | output => rfl
  | step c a next ih =>
    rw [Controller.eval, Controller.eval, eval_eq]
    · apply congrArg (fun F => (a.actual ((device (D 0 c)).site (v 0 c))).eval F ψ)
      funext b φ
      exact ih b _ _ φ
    · intro b e φ
      rw [Controller.eval_smul, unit_sign, one_mul]

end DeviceDraw

end LatticeSurgery.Seam.Parallel.Memory.Extraction
