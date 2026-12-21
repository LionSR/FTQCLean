/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.CompilerBitPayload

/-!
# Fixed strings, clearing, identity and constants
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

open Lane Block

variable {x y z h u v : Bits}

def Block.nop := loop main (fun _ => false) (pop main)

theorem Runs.nop (s : Store) : Runs Block.nop s s 1 :=
  Runs.stop rfl

def Block.write : Bits → Block
  | [] => nop
  | b :: x => (write x).seq (push main b)

theorem Runs.prepend (y x h u v : Bits) :
    Runs (Block.write y) (store x h u v) (store (y ++ x) h u v) (y.length + 1) := by
  induction y with
  | nil => exact Runs.nop _
  | cons b y ih => exact ih.seq (Runs.write_main _ _ _ _ b)

def Block.clear := loop main Option.isSome (pop main)

theorem Runs.clear (x h u v : Bits) :
    Runs Block.clear (store x h u v) (store [] h u v) (2 * x.length + 1) := by
  induction x with
  | nil => exact Runs.stop rfl
  | cons b x ih =>
    rw [List.length_cons, show 2 * (x.length + 1) + 1 = 1 + (1 + (2 * x.length + 1)) by omega]
    exact Runs.more rfl (Runs.drop_main _ _ _ _ _) ih

theorem Fast.identity (a : α → Bits) : Fast a a id :=
  ⟨Bound.same _, Block.nop, _, Bound.const _ 1, fun _ _ => Runs.nop _⟩

theorem Fast.const {a : α → Bits} {b : β → Bits} (v : β) : Fast a b fun _ => v := by
  refine ⟨Bound.const _ _, Block.clear.seq (Block.write (b v)), _,
    (Bound.affine (length a) 2 1).add (Bound.const _ ((b v).length + 1)), ?_⟩
  intro x h
  have hh := (Runs.clear (a x) h [] []).seq (Runs.prepend (b v) _ _ _ _)
  simpa only [List.append_nil, length] using hh

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
