/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.NoisySuccessorTerminal

/-!
# Regression checks for successor branch weights and fresh footprints
-/

open Matrix Finset
open FTQCLean.AharonovBenOr.TwoBlockSumBoundary

/-- Two unequal branch traces of one selected older record add back to
that older weight, not to one. -/
example (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : ρ.trace = 1) :
    (∑ k : Bool, (if k then (1 / 8 : ℂ) else 3 / 8) • ρ).trace = 1 / 2 := by
  rw [← Finset.sum_smul, trace_smul, hρ, smul_eq_mul, mul_one]
  norm_num [Fintype.sum_bool]

/-- A common physical column is counted once, but the outgoing union can
still exceed an incoming singleton budget. -/
example :
    (({0, 1} : Finset (Fin 4)) ∪ {1, 2}).card = 3 ∧
      ¬ (({0, 1} : Finset (Fin 4)) ∪ {1, 2}) ⊆ {1} := by
  decide

#check ownedSuccessorTerminal_sum_eq
#check successorStochastic_traceNorm_le_event
