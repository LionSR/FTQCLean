/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.CompilerBitProjections

/-!
# A unary loop counter on the caller stack
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

open Lane Block

variable {x y z h u v : Bits}

def unary (n : ℕ) : Bits := List.replicate n true

@[simp] theorem unary_zero : unary 0 = [] := rfl
@[simp] theorem unary_succ (n : ℕ) : unary (n + 1) = true :: unary n := List.replicate_succ
@[simp] theorem unary_length (n : ℕ) : (unary n).length = n := List.length_replicate

def counter (n : ℕ) (h : Bits) := unary n ++ false :: h

def Block.start := (push keep false).seq (decode main (fun _ => push keep true))

theorem Runs.load_counter (x h : Bits) (n : ℕ) :
    Runs (each main (fun _ => Block.push keep true)) (store (pair (unary n) x) h [] [])
      (store (false :: x) (unary n ++ h) [] []) (5 * n + 1) := by
  induction n generalizing h with
  | zero => exact Runs.stop rfl
  | succ n ih =>
    have he : unary (n + 1) ++ h = unary n ++ true :: h := by
      unfold unary
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [he]
    have hz : Runs (Block.push keep true)
        (Function.update (store (pair (unary (n + 1)) x) h [] []) main (pair (unary n) x))
        (store (pair (unary n) x) (true :: h) [] []) 1 := by
      rw [set_main]
      exact Runs.write_keep _ _ _ _ _
    apply (Runs.each_cons (i := main) (s := store (pair (unary (n + 1)) x) h [] [])
      (f := fun _ => Block.push keep true) (b := true)
      (by rw [store_main, unary_succ, pair_cons]) hz (ih (true :: h))).mono
    omega

theorem Runs.start (n : ℕ) (x h : Bits) :
    Runs Block.start (store (pair (unary n) x) h [] [])
      (store x (counter n h) [] []) (5 * n + 3) := by
  apply ((Runs.write_keep _ _ _ _ false).seq
    ((Runs.load_counter x (false :: h) n).seq (Runs.drop_main _ _ _ _ _))).mono
  omega

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
