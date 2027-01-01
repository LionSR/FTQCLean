/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Syndrome.Reports

/-!
# Physical matrices along dependent private tapes

A replacement preserves the private tape and every controller value.
Its operator is computed before comparing with the existing process.
The phase may depend on the tape, including earlier observations used
for control. It is never passed to a controller.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Physical

open LatticeSurgery.Seam.Parallel.Memory.Extraction
open SurfaceUniversal PatchRegister


variable {X Y Z A B : Type} [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq X] [DecidableEq Y]

structure Realization (P : Process X Y A) where
  op : P.Tape → Matrix Y X ℂ
  phase : P.Tape → F2
  eqn : ∀ r, op r = F2.sign ℂ (phase r) • P.op r

namespace Realization

variable {P : Process X Y A}

noncomputable def same (P : Process X Y A) : Realization P where
  op := P.op
  phase _ := 0
  eqn _ := by simp [F2.sign]

noncomputable def replace (M : P.Tape → Matrix Y X ℂ) (h : Represents M P.op) :
    Realization P := ⟨M, fun _ => h.choose, h.choose_spec⟩

noncomputable def bind {L : A → Process Y Z B} (F : Realization P)
    (G : ∀ a, Realization (L a)) : Realization (P.bind L) where
  op r := (G (P.value r.1)).op r.2 * F.op r.1
  phase r := (G (P.value r.1)).phase r.2 + F.phase r.1
  eqn r := by
    rw [eqn, eqn, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sign_add]
    rfl

noncomputable def seq {L : Process Y Z B} (F : Realization P) (G : Realization L) :
    Realization (P.thenDo L) := F.bind (L := fun _ => L) (fun _ => G)

variable (F : Realization P)

omit [DecidableEq Y] in
theorem complete : Kraus.IsTP F.op := by
  have h := P.tp
  unfold Kraus.IsTP at *
  refine Eq.trans (sum_congr rfl fun r _ => ?_) h
  have b : star (F2.sign ℂ (F.phase r)) = F2.sign ℂ (F.phase r) := by simp [F2.sign]
  rw [eqn, Matrix.conjTranspose_smul, b, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    F2.sign_mul_self, one_smul]

noncomputable def run (ψ : X → ℂ) (r : P.Tape) := F.op r *ᵥ ψ

omit [DecidableEq Y] in
theorem run_eq (ψ : X → ℂ) (r : P.Tape) :
    F.run ψ r = F2.sign ℂ (F.phase r) • P.run ψ r := by
  rw [run, eqn, Matrix.smul_mulVec]
  rfl

omit [DecidableEq Y] in
theorem weight (ψ : X → ℂ) (r : P.Tape) : mass (F.run ψ r) = mass (P.run ψ r) := by
  rw [run_eq, mass_smul]
  simp [F2.sign]

omit [DecidableEq Y] in
theorem representative (ψ : X → ℂ) (r : P.Tape) :
    F2.sign ℂ (F.phase r) • F.run ψ r = P.run ψ r := by
  rw [run_eq, smul_smul, F2.sign_mul_self, one_smul]

open scoped Kronecker in
omit [DecidableEq Y] in
theorem reference {J : Type} [Fintype J] [DecidableEq J]
    (ρ : Matrix (X × J) (X × J) ℂ) (r : P.Tape) :
    (F.op r ⊗ₖ (1 : Matrix J J ℂ)) * ρ * (F.op r ⊗ₖ (1 : Matrix J J ℂ))ᴴ =
      (P.op r ⊗ₖ (1 : Matrix J J ℂ)) * ρ * (P.op r ⊗ₖ (1 : Matrix J J ℂ))ᴴ := by
  have h : Represents (fun _ : Unit => F.op r) (fun _ => P.op r) :=
    ⟨F.phase r, fun _ => F.eqn r⟩
  exact h.reference () ρ

end Realization

end LatticeSurgery.Seam.Parallel.Register.Factory.Physical
