/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Syndrome.Factory.Process

/-!
# The physical private-tape law includes rejection

Use the squared norm of the actual unnormalized matrix product, including
the code-space test. The final vector is represented with the same global
phase convention as the downstream patch type. This convention affects
neither probabilities nor decisions.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Physical

open LatticeSurgery.Seam.Parallel.Memory.Extraction
open SurfaceUniversal PatchRegister


namespace Realization

variable {m : ℕ} {X : Type} [Fintype X] [DecidableEq X]
  {P : Batch X m} (F : Realization P) (ψ : X → ℂ)

abbrev Tested (P : Batch X m) := (P.bind (fun _ => test m)).Tape

noncomputable def prob (r : Tested P) := mass (testOp m r.2 *ᵥ F.run ψ r.1)

noncomputable def result (r : Tested P) :=
  if P.value r.1 && r.2 then some (passed (F2.sign ℂ (F.phase r.1) • F.run ψ r.1))
  else none

theorem prob_eq (r : Tested P) :
    F.prob ψ r = mass ((P.bind (fun _ => test m)).run ψ r) := by
  rw [prob, run_eq, Matrix.mulVec_smul, mass_smul, Process.run_bind]
  rw [show Complex.normSq (F2.sign ℂ (F.phase r.1)) = 1 by simp [F2.sign], one_mul]
  rfl

theorem total (unit : mass ψ = 1) : ∑ r, F.prob ψ r = 1 := by
  simp only [prob_eq]
  exact ((P.bind (fun _ => test m)).total ψ).trans unit

noncomputable def draw (unit : mass ψ = 1) : Register.Factory.Draw (Option (Patch m)) :=
  ⟨Tested P, F.prob ψ, F.result ψ, fun _ => mass_nonneg _, F.total ψ unit⟩

theorem draw_eq (unit : mass ψ = 1) : F.draw ψ unit = terminal P ψ unit := by
  have w : F.prob ψ = fun r => mass ((P.bind (fun _ => test m)).run ψ r) :=
    funext (F.prob_eq ψ)
  have v : F.result ψ = fun r : Tested P =>
      if P.value r.1 && (test m).value r.2 then some (passed (P.run ψ r.1)) else none := by
    funext r
    rw [result, representative]
    rfl
  unfold draw terminal Process.draw
  simp only [w, v]

theorem live (r : Tested P) (h : 0 < F.prob ψ r) : testOp m r.2 *ᵥ F.run ψ r.1 ≠ 0 :=
  mt (mass_eq_zero_iff _).mpr h.ne'

theorem reject (r : Tested P) (h : P.value r.1 = false ∨ r.2 = false) : F.result ψ r = none := by
  rcases h with h|h
  · rw [result, h]
    rfl
  · simp [result, h]

end Realization

end LatticeSurgery.Seam.Parallel.Register.Factory.Physical
