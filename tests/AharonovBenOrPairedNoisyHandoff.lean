/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.NoisyHandoff
/-! # Regressions for paired recovery with retained records -/

open Matrix Finset
open scoped Matrix BigOperators
open FTQCLean.AharonovBenOr FTQCLean.AharonovBenOr.TwoBlockSumBoundary
open FTQCLean.AharonovBenOr.RepeatedExtraction
open FTQCLean.AharonovBenOr.RecoveryFaultSets

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
variable {R S T : Type}
local notation "U" => Word I p
local notation "W" => WordPair I p

example (M : Matrix (S × U) U ℂ) (N : Matrix (T × U) U ℂ)
    (v : (R × Bool) × W → ℂ) (r : R) (s : S) (t : T) (w : W) :
    appendPairRecovery M N v ((r, (false, s, t)), w) =
      applyLocalPair M N (fun y : R × W => v ((y.1, false), y.2)) ((r, (s, t)), w) :=
  appendPairRecovery_slice M N v false s t (r, w)

example (M : Matrix (S × U) U ℂ) (N : Matrix (T × U) U ℂ) (s : S) (t : T)
    (v : R × W → ℂ) :
    pairRecoverySlice M N s t (v - v) = 0 := by simp

/-- Different coherent inputs, rather than only a diagonal norm:
the operation preserves the Gram entry after summing true outcomes. -/
example {J L : Type} [Fintype R] [Fintype S] [Fintype T] [Fintype J] [Fintype L]
    (M : J → Matrix (S × U) U ℂ) (N : L → Matrix (T × U) U ℂ)
    (hM : ∑ j, (M j)ᴴ * M j = 1) (hN : ∑ l, (N l)ᴴ * N l = 1)
    (v w : (R × Bool) × W → ℂ) :
    (∑ j, ∑ l, jointPair (appendPairRecovery (M j) (N l) v)
      (appendPairRecovery (M j) (N l) w)) = jointPair v w :=
  appendPairRecovery_complete M N hM hN v w
