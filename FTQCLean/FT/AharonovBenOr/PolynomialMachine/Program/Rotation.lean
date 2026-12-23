/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Interaction

/-!
# Precomposition and paid Fourier layers

The perturbation statement is stable under arbitrary coherent
precomposition. Both weighted transforms use the actual one-cell
Fourier symbol at every position.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialMachine

open LevelReduction ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y Z : Type}

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p
local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wₚ" => registers p

variable [Fintype I] [DecidableEq I] {k : ℕ}

theorem Moves.pre [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype J]
    {L : Layout Σp X} {M : Layout Σp Y} {P : Program G₁ (L.many I) (M.many I)}
    {U : Matrix (I → X) J ℂ} {V : Matrix (I → Y) J ℂ} (hp : Moves P k U V)
    (B : Matrix J Z ℂ) : Moves P k (U * B) (V * B) := by
  intro n A hn ha
  obtain ⟨s, hs, h⟩ := hp hn ha
  refine ⟨s, hs, ?_⟩
  intro t T ht hm
  let W := Window (s ∪ t) (V * B)
  refine Submodule.span_induction (p := fun M _ => A * M ∈ W) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨E, he, rfl⟩
    rw [← Matrix.mul_assoc (Matrix.piKron E), ← Matrix.mul_assoc]
    exact window_after (h _ ht (Submodule.subset_span ⟨_, he, rfl⟩)) _
  · simp
  · intro C D _ _ hc hd
    rw [Matrix.mul_add]
    exact W.add_mem hc hd
  · intro c M _ hm
    rw [Matrix.mul_smul]
    exact W.smul_mem _ hm

variable [Nonempty I]

def spin (w : I → κˣ) : Program G₁ ((cell p).many I) ((cell p).many I) :=
  (Program.Batch.assemble (t := 1) (fun i => fourier (w i)) (fun _ => rfl)).program

theorem spin_time (w : I → κˣ) : (spin w).time = 1 :=
  (Program.Batch.assemble (t := 1) (fun i => fourier (w i)) (fun _ => rfl)).time

omit [Nonempty I] in
theorem fourier_tensor (w : I → κˣ) :
    Matrix.piKron (fun i => weightedFourier p (w i)) = (weightedFourierCircuit p w).op := by
  ext x y
  rw [Matrix.piKron_apply, weightedFourierCircuit_op]
  exact prod_congr rfl fun i _ => weightedFourier_apply _ _ _ _

theorem spin_moves (w : I → κˣ) (U : Matrix (I → κ) J ℂ) :
    Moves (spin w) k U ((weightedFourierCircuit p w).op * U) := by
  rw [← fourier_tensor]
  exact batch_moves (Program.Batch.assemble (t := 1) (fun i => fourier (w i)) (fun _ => rfl))
    (fun i => Matrix.mem_unitaryGroup_iff'.mp (weightedFourier_unitary p (w i)))
    (fun i => (fourier_matrix (w i)).line) _

omit [Nonempty I] in
theorem negative_weight (w : I → κˣ) :
    (weightedFourierCircuit p (fun i => -w i)).op =
      (weightedFourierCircuit p w).opᴴ := by
  ext x y
  rw [weightedFourierCircuit_op, ← QuantumCircuit.UnitaryCircuit.op_adjoint,
    weightedFourierCircuit_adjoint_op]
  simp only [Units.val_neg, neg_mul, mul_neg]

theorem unspin_moves (w : I → κˣ) (U : Matrix (I → κ) J ℂ) :
    Moves (spin fun i => -w i) k U ((weightedFourierCircuit p w).opᴴ * U) := by
  rw [← negative_weight]
  exact spin_moves _ _

end

end FTQCLean.AharonovBenOr.PolynomialMachine
