/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import QICLean.Algebra.Kronecker.PiKronecker

/-!
# Operations on separate parts of a register

A register has the parts `i : I`, with the basis states `H i`. Every operation acts on one part. For
a fixed record of all outcomes the operations are Kraus operators, also if their choice depends on
earlier outcomes of other parts. So a product state `Matrix.piKronecker ρ` stays a product, and the
probability of the record is the product of the probabilities of the parts.

## Main statements

* `CausalProduct.run_piKron`: the state after a sequence of operations on parts is the product of
  the states of the parts, each after its own operations.
* `CausalProduct.trace_run_piKron`: the probability is the product of those of the parts.

The product form of `ConstantOverheadProtocol.JointRun.law` does not follow from this file alone:
there a factory gives its outputs to the main computation, so its qubits belong to two parts.
`ConstantOverheadProtocol.circuitProb_eq_mul` (`FT/ConstantOverheadBornLaw.lean`) proves it.
-/

open Finset Matrix

namespace CausalProduct

variable {I : Type*} [Fintype I] [DecidableEq I] {H : I → Type*} [∀ i, Fintype (H i)]
  [∀ i, DecidableEq (H i)]

/-- **An operation on one part** of a product state changes only this part. -/
theorem piKron_update_one_conj (i : I) (K : Matrix (H i) (H i) ℂ)
    (ρ : ∀ i, Matrix (H i) (H i) ℂ) :
    piKronecker (Function.update (fun _ => 1) i K) * piKronecker ρ *
        (piKronecker (Function.update (fun _ => 1) i K))ᴴ =
      piKronecker (Function.update ρ i (K * ρ i * Kᴴ)) := by
  rw [conjTranspose_piKronecker, piKronecker_mul, piKronecker_mul]
  refine congrArg _ (funext fun j => ?_)
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

/-- The state after the Kraus operators `l`, each on one part, in the order of the list. -/
def run (l : List (Σ i, Matrix (H i) (H i) ℂ)) (ρ : Matrix (∀ i, H i) (∀ i, H i) ℂ) :
    Matrix (∀ i, H i) (∀ i, H i) ℂ :=
  l.foldl (fun ρ K => piKronecker (Function.update (fun _ => 1) K.1 K.2) * ρ *
    (piKronecker (Function.update (fun _ => 1) K.1 K.2))ᴴ) ρ

omit [Fintype I] [∀ i, DecidableEq (H i)] in
/-- The state of the part `i` after those of the operators `l` that act on it. -/
def runPart (i : I) (l : List (Σ i, Matrix (H i) (H i) ℂ)) (ρ : Matrix (H i) (H i) ℂ) :
    Matrix (H i) (H i) ℂ :=
  l.foldl (fun ρ K => if h : K.1 = i then (h ▸ K.2) * ρ * (h ▸ K.2)ᴴ else ρ) ρ

/-- **A product state stays a product** under operations that act on one part each. -/
theorem run_piKron (l : List (Σ i, Matrix (H i) (H i) ℂ)) (ρ : ∀ i, Matrix (H i) (H i) ℂ) :
    run l (piKronecker ρ) = piKronecker fun i => runPart i l (ρ i) := by
  induction l generalizing ρ with
  | nil => rfl
  | cons K l ih =>
    obtain ⟨i, K⟩ := K
    refine (congrArg (run l) (piKron_update_one_conj i K ρ)).trans ((ih _).trans ?_)
    refine congrArg _ (funext fun j => congrArg (runPart j l) ?_)
    by_cases h : i = j
    · subst h
      simp
    · simp [h, Ne.symm h]

/-- **The probability of a record is the product of the probabilities of the parts.** -/
theorem trace_run_piKron (l : List (Σ i, Matrix (H i) (H i) ℂ))
    (ρ : ∀ i, Matrix (H i) (H i) ℂ) :
    trace (run l (piKronecker ρ)) = ∏ i, trace (runPart i l (ρ i)) := by
  rw [run_piKron, trace_piKronecker]

end CausalProduct
