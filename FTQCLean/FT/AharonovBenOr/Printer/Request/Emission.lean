/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Request.Stack

/-!
# Output bit count for a complete finished computation
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

namespace Concise

theorem trajectory [Fintype L] (P : L → Statement L) (i : Lane)
    (c : Option (State L)) (n : ℕ) :
    height i ((fun z : Option (State L) => z.bind (TM2.step P))^[n] c) ≤
      height i c + n * pace P := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.succ_mul, ← Nat.add_assoc]
    exact (growth P i _).trans (Nat.add_le_add_right ih _)

def speed (M : FinitePrecision.BitTime.Block) := pace (L := Option M.Lab) M.bundle.m

theorem emits (M : FinitePrecision.BitTime.Block) {x y : Bits}
    (h : Nonempty (TM2OutputsInTime M.bundle x (some y) n)) :
    y.length ≤ x.length + n * speed M := by
  obtain ⟨c⟩ := h
  let P : Option M.Lab → Statement (Option M.Lab) := M.bundle.m
  have he := c.evals_in_steps
  change (fun z : Option (State (Option M.Lab)) => z.bind (TM2.step P))^[c.steps]
    (some (initList M.bundle x)) = some (haltList M.bundle y) at he
  have hz := trajectory P Lane.main (some (initList M.bundle x)) c.steps
  rw [he] at hz
  exact hz.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ c.steps_le_m) _)

end Concise

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
