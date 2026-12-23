/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BitMachine.Constants

/-!
# Reconstructing the saved field, with or without delimiters
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

open Lane Block

variable {x y z h u v : Bits}

def Block.restore (g : Bool → Bits) := decode keep (fun b => Block.write (g b))

theorem Runs.restore_aux (g : Bool → Bits) (hg : ∀ b, (g b).length ≤ 2)
    (y x h u v : Bits) :
    Runs (each keep (fun b => Block.write (g b))) (store x (pair y h) u v)
      (store (y.reverse.flatMap g ++ x) (false :: h) u v) (7 * y.length + 1) := by
  induction y generalizing x with
  | nil => exact Runs.stop rfl
  | cons b y ih =>
    have hh := ih (g b ++ x)
    rw [List.reverse_cons, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    have hm : Runs (Block.write (g b))
        (Function.update (store x (pair (b :: y) h) u v) keep (pair y h))
        (store (g b ++ x) (pair y h) u v) ((g b).length + 1) := by
      rw [set_keep]
      exact Runs.prepend _ _ _ _ _
    apply (Runs.each_cons (i := keep) (s := store x (pair (b :: y) h) u v)
      (f := fun b => Block.write (g b)) (b := b) rfl hm hh).mono
    rw [List.length_cons]
    have := hg b
    omega

theorem Runs.restore (g : Bool → Bits) (hg : ∀ b, (g b).length ≤ 2)
    (y x h u v : Bits) :
    Runs (Block.restore g) (store x (pair y.reverse h) u v)
      (store (y.flatMap g ++ x) h u v) (7 * y.length + 2) := by
  have hh := Runs.restore_aux g hg y.reverse x h u v
  rw [List.reverse_reverse, List.length_reverse] at hh
  exact hh.seq (Runs.drop_keep _ _ _ _ _)

def Block.restoreRaw := restore (fun b => [b])

theorem Runs.restore_raw (y h u v : Bits) :
    Runs restoreRaw (store [] (pair y.reverse h) u v) (store y h u v)
      (7 * y.length + 2) := by
  simpa [Block.restoreRaw] using Runs.restore (fun b => [b]) (by simp) y [] h u v

def Block.join := (push main false).seq (restore (fun b => [true, b]))

theorem Runs.join (y x h : Bits) :
    Runs Block.join (store x (pair y.reverse h) [] []) (store (pair y x) h [] [])
      (1 + (7 * y.length + 2)) :=
  (Runs.write_main _ _ _ _ false).seq
    (Runs.restore (fun b => [true, b]) (by simp) y (false :: x) _ [] [])

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
