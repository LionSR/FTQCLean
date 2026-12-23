/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.CompilerBitConstants

/-!
# Saving one copy of the argument for each branch of a pair
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

open Lane Block

variable {x y z h u v : Bits}

def Block.stamp (b : Bool) := (push keep b).seq (push keep true)

theorem Runs.stamp (x h u v : Bits) (b : Bool) :
    Runs (Block.stamp b) (store x h u v) (store x (true :: b :: h) u v) 2 :=
  (Runs.write_keep _ _ _ _ b).seq (Runs.write_keep _ _ _ _ true)

def Block.cloneBit (b : Bool) := (stamp b).seq (push tmp b)

theorem Runs.clone_aux (x h u : Bits) :
    Runs (scan main cloneBit) (store x h u [])
      (store [] (tag x.reverse ++ h) (x.reverse ++ u) []) (6 * x.length + 1) := by
  induction x generalizing h u with
  | nil => exact Runs.scan_nil rfl
  | cons b x ih =>
    rw [tag_rev_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    have hs : Runs (cloneBit b)
        (Function.update (store (b :: x) h u []) main x)
        (store x (true :: b :: h) (b :: u) []) 3 := by
      rw [set_main]
      exact (Runs.stamp _ _ _ _ _).seq (Runs.write_tmp _ _ _ _ _)
    have ht := ih (true :: b :: h) (b :: u)
    apply (Runs.scan_cons (i := main) (s := store (b :: x) h u [])
      (b := b) (f := cloneBit) rfl hs ht).mono
    rw [List.length_cons]
    omega

theorem Runs.save_aux (v x h : Bits) :
    Runs (scan aux Block.stamp) (store x h [] v)
      (store x (tag v.reverse ++ h) [] []) (5 * v.length + 1) := by
  induction v generalizing h with
  | nil => exact Runs.scan_nil rfl
  | cons b v ih =>
    rw [tag_rev_cons]
    have hs : Runs (Block.stamp b)
        (Function.update (store x h [] (b :: v)) aux v)
        (store x (true :: b :: h) [] v) 2 := by
      rw [set_aux]
      exact Runs.stamp _ _ _ _ _
    apply (Runs.scan_cons (i := aux) (s := store x h [] (b :: v))
      (b := b) (f := Block.stamp) rfl hs (ih (true :: b :: h))).mono
    rw [List.length_cons]
    omega

def Block.copy :=
  ((push keep false).seq (scan main cloneBit)).seq (move tmp main)

theorem Runs.copy (x h : Bits) :
    Runs Block.copy (store x h [] []) (store x (pair x.reverse h) [] [])
      (10 * x.length + 3) := by
  have hc := Runs.clone_aux x (false :: h) []
  rw [List.append_nil] at hc
  have hm := Runs.transfer (by decide : tmp ≠ main)
    (store [] (tag x.reverse ++ false :: h) x.reverse [])
  simp only [set_tmp, set_main, store_tmp, store_main, List.reverse_reverse,
    List.append_nil, List.length_reverse] at hm
  apply (((Runs.write_keep _ _ _ _ _).seq hc).seq hm).mono
  omega

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
