/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic

/-!
# Operations on separate parts of a register

A register has the parts `i : I`, with the basis states `H i`. Every operation acts on one part. For
a fixed record of all outcomes the operations are Kraus operators, also if their choice depends on
earlier outcomes of other parts. So a product state stays a product, and the probability of the
record is the product of the probabilities of the parts.

## Main statements

* `CausalProduct.onPart`: an operator on one part.
* `CausalProduct.run_prodState`: the state after a sequence of operations on parts is the product of
  the states of the parts, each after its own operations.
* `CausalProduct.trace_run_prodState`: the probability is the product of those of the parts.

The product form of `ConstantOverheadProtocol.JointRun.law` does not follow from this file alone:
there a factory gives its outputs to the main computation, so its qubits belong to two parts.
-/

open Finset Matrix

namespace CausalProduct

variable {I : Type*} [Fintype I] [DecidableEq I] {H : I → Type*} [∀ i, Fintype (H i)]
  [∀ i, DecidableEq (H i)]

/-- **The product state** of the states `ρ i` of the parts. -/
def prodState (ρ : ∀ i, Matrix (H i) (H i) ℂ) : Matrix (∀ i, H i) (∀ i, H i) ℂ :=
  fun x y => ∏ i, ρ i (x i) (y i)

/-- **The operator `K` on the part `i`**, with the identity on the other parts. -/
def onPart (i : I) (K : Matrix (H i) (H i) ℂ) : Matrix (∀ i, H i) (∀ i, H i) ℂ :=
  prodState (Function.update (fun _ => 1) i K)

omit [∀ i, DecidableEq (H i)] in
theorem trace_prodState (ρ : ∀ i, Matrix (H i) (H i) ℂ) :
    trace (prodState ρ) = ∏ i, trace (ρ i) := by
  simp only [trace, diag_apply, prodState, prod_univ_sum, Fintype.piFinset_univ]

omit [∀ i, DecidableEq (H i)] in
theorem prodState_mul (ρ σ : ∀ i, Matrix (H i) (H i) ℂ) :
    prodState ρ * prodState σ = prodState fun i => ρ i * σ i := by
  ext x y
  simp only [prodState, Matrix.mul_apply, ← prod_mul_distrib, prod_univ_sum, Fintype.piFinset_univ]

omit [DecidableEq I] [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)] in
theorem prodState_conjTranspose (ρ : ∀ i, Matrix (H i) (H i) ℂ) :
    (prodState ρ)ᴴ = prodState fun i => (ρ i)ᴴ := by
  ext x y
  simp [prodState]

/-- **An operation on one part** of a product state changes only this part. -/
theorem onPart_mul_prodState (i : I) (K : Matrix (H i) (H i) ℂ) (ρ : ∀ i, Matrix (H i) (H i) ℂ) :
    onPart i K * prodState ρ * (onPart i K)ᴴ =
      prodState (Function.update ρ i (K * ρ i * Kᴴ)) := by
  rw [onPart, prodState_conjTranspose, prodState_mul, prodState_mul]
  refine congrArg _ (funext fun j => ?_)
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

/-- The state after the Kraus operators `l`, each on one part, in the order of the list. -/
def run (l : List (Σ i, Matrix (H i) (H i) ℂ)) (ρ : Matrix (∀ i, H i) (∀ i, H i) ℂ) :
    Matrix (∀ i, H i) (∀ i, H i) ℂ :=
  l.foldl (fun ρ K => onPart K.1 K.2 * ρ * (onPart K.1 K.2)ᴴ) ρ

omit [Fintype I] [∀ i, DecidableEq (H i)] in
/-- The state of the part `i` after those of the operators `l` that act on it. -/
def runPart (i : I) (l : List (Σ i, Matrix (H i) (H i) ℂ)) (ρ : Matrix (H i) (H i) ℂ) :
    Matrix (H i) (H i) ℂ :=
  l.foldl (fun ρ K => if h : K.1 = i then (h ▸ K.2) * ρ * (h ▸ K.2)ᴴ else ρ) ρ

/-- **A product state stays a product** under operations that act on one part each. -/
theorem run_prodState (l : List (Σ i, Matrix (H i) (H i) ℂ)) (ρ : ∀ i, Matrix (H i) (H i) ℂ) :
    run l (prodState ρ) = prodState fun i => runPart i l (ρ i) := by
  induction l generalizing ρ with
  | nil => rfl
  | cons K l ih =>
    obtain ⟨i, K⟩ := K
    refine (congrArg (run l) (onPart_mul_prodState i K ρ)).trans ((ih _).trans ?_)
    refine congrArg _ (funext fun j => congrArg (runPart j l) ?_)
    by_cases h : i = j
    · subst h
      simp
    · simp [h, Ne.symm h]

/-- **The probability of a record is the product of the probabilities of the parts.** -/
theorem trace_run_prodState (l : List (Σ i, Matrix (H i) (H i) ℂ))
    (ρ : ∀ i, Matrix (H i) (H i) ℂ) :
    trace (run l (prodState ρ)) = ∏ i, trace (runPart i l (ρ i)) := by
  rw [run_prodState, trace_prodState]

end CausalProduct
