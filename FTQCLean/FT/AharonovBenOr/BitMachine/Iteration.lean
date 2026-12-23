/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BitMachine.Counter

/-!
# Reusing one code block for a bounded number of iterations
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

open Lane Block

variable {x y z h u v : Bits}

def Block.times (P : Block) := loop keep top ((pop keep).seq P)

def Block.iterate (P : Block) := (start.seq (times P)).seq (pop keep)

variable {P : Block}

theorem Runs.times (n t : ℕ) (h : Bits) (s : ℕ → Bits)
    (hs : ∀ i < n, ∀ y, Runs P (store (s i) y [] []) (store (s (i + 1)) y [] []) t) :
    Runs (Block.times P) (store (s 0) (counter n h) [] [])
      (store (s n) (false :: h) [] []) (n * (t + 2) + 1) := by
  induction n generalizing s with
  | zero =>
    rw [Nat.zero_mul]
    exact Runs.stop rfl
  | succ n ih =>
    have hi := ih (fun i => s (i + 1)) (fun i h => hs _ (Nat.succ_lt_succ h))
    have he : counter (n + 1) h = true :: counter n h := by simp [counter]
    rw [he, Nat.succ_mul]
    apply (Runs.more (i := keep) (p := top) rfl
      ((Runs.drop_keep (s 0) (counter n h) [] [] true).seq
        (hs 0 (Nat.succ_pos _) _)) hi).mono
    omega

theorem Runs.iterate (n t : ℕ) (h : Bits) (s : ℕ → Bits)
    (hs : ∀ i < n, ∀ y, Runs P (store (s i) y [] []) (store (s (i + 1)) y [] []) t) :
    Runs (Block.iterate P) (store (pair (unary n) (s 0)) h [] [])
      (store (s n) h [] []) (5 * n + 3 + (n * (t + 2) + 1) + 1) :=
  ((Runs.start n (s 0) h).seq (Runs.times n t h s hs)).seq (Runs.drop_keep _ _ _ _ _)

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
