/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Pairs.Detector

/-!
# Single-qubit pulses with arbitrary wire names

Each matrix has a product over output wires. Its only dependence
on the corresponding input bit is through a one-qubit Clifford.
A permutation of names can accompany the pulse.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

open Bell (Single Sheet MemTape MergeTape)
open Bell.Native (atom)
open SurfaceDual
open Toric.Extraction (prod_character)
open ManyBody QuantumCircuit

namespace PulseGate

variable {I : Type} [Fintype I] [DecidableEq I]
variable {m : ℕ} {σ : I → I} {U : QubitOp I}

inductive One : Matrix F2 F2 ℂ → Prop
  | mark (e : F2 × F2) : One (atom e)
  | had : One Qubit.hadamard
  | before {A : Matrix F2 F2 ℂ} (h : One A) (e : F2 × F2) : One (A * atom e)

structure Onsite (σ : I → I) (U : QubitOp I) : Prop where
  relabel : Function.Involutive σ
  product : ∃ F : I → Matrix F2 F2 ℂ, (∀ i, One (F i)) ∧
    ∀ y x, U y x = ∏ i, F i (y i) (x (σ i))

theorem atomic (A : Matrix F2 F2 ℂ) (e : F2 × F2) (y x : F2) :
    (A * atom e) y x = A y (x + e.1) * (-1 : ℂ) ^ (e.2.val * x.val) := by
  simp [Matrix.mul_apply, atom, mul_ite]

theorem pauli (e : Bell.Mask I) : Onsite id (pa e) :=
  ⟨fun _ => rfl, fun i => atom (e.1 i, e.2 i), fun _ => .mark _, Bell.Native.pauli e⟩

omit [DecidableEq I] in
theorem idle : Onsite id (1 : QubitOp I) := by
  classical
  simpa only [Bell.pa_zero] using pauli (0 : Bell.Mask I)

theorem spin (h : Function.Involutive σ) : Onsite σ (hperm σ) := by
  refine ⟨h, fun _ => Qubit.hadamard, fun _ => .had, ?_⟩
  intro y x
  have eq (u : I → F2) : x = u ∘ σ ↔ u = x ∘ σ := by
    constructor <;> rintro rfl <;> rw [Function.comp_assoc, h.comp_self, Function.comp_id]
  simp [hperm, wordPerm, Memory.Extraction.onsite_h, Matrix.mul_apply, eq, mul_ite]

theorem Onsite.before (h : Onsite σ U) (a : Bell.Mask I) : Onsite σ (U * pa a) := by
  obtain ⟨hs, F, hF, hu⟩ := h
  let b := fun i => (a.1 (σ i), a.2 (σ i))
  refine ⟨hs, fun i => F i * atom (b i), fun i => (hF i).before _, ?_⟩
  intro y x
  have hp : (∏ i, (-1 : ℂ) ^ ((a.2 (σ i)).val * (x (σ i)).val)) = F2.sign ℂ (a.2 ⬝ᵥ x) := by
    let e : Equiv.Perm I := ⟨σ, σ, hs, hs⟩
    exact (Equiv.prod_comp e fun i => (-1 : ℂ) ^ ((a.2 i).val * (x i).val)).trans
      (prod_character _ _)
  simp only [b, atomic, prod_mul_distrib, hp]
  simp [Matrix.mul_apply, Bell.pa_apply, mul_ite, hu]

end PulseGate

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
