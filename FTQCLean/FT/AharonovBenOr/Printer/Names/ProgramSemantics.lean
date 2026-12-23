/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Names.FiniteProgram

/-!
# Renumbering the control preserves the machine trace
-/

namespace FTQCLean.AharonovBenOr.GateNames

noncomputable section

open Turing StateTransition FinitePrecision.BitTime

variable {α β L J : Type} {n m k : ℕ}

def renameState (e : L → Fin n) (s : State L) : State (Fin n) :=
  ⟨s.l.map e, s.var, s.stk⟩

theorem pack_step (e : L → Fin n) (p : Statement L) (x : Bool) (s : Store) :
    renameState e (TM2.stepAux p x s) = TM2.stepAux (pack e p).read x s := by
  induction p generalizing x s with
  | push k a p h | peek k a p h | pop k a p h | load a p h =>
    simp only [TM2.stepAux, pack, Instruction.read, h]
  | branch a p q h k =>
    cases ha : a x <;> simp only [TM2.stepAux, pack, Instruction.read, ha,
      Bool.cond_true, Bool.cond_false, h, k]
  | goto | halt => rfl

def relocate (e : L ≃ Fin n) (P : L → Statement L) (i : Fin n) :=
  (pack e (P (e.symm i))).read

theorem rename_step (e : L ≃ Fin n) (P : L → Statement L) (c : Option (State L)) :
    (c.bind (TM2.step P)).map (renameState e) =
      (c.map (renameState e)).bind (TM2.step (relocate e P)) := by
  rcases c with _ | ⟨_ | i, x, s⟩
  · rfl
  · rfl
  change some (renameState e (TM2.stepAux (P i) x s)) =
    some (TM2.stepAux (relocate e P (e i)) x s)
  rw [relocate, Equiv.symm_apply_apply, pack_step]

def renamed (e : L ≃ Fin n) {P : L → Statement L} {x y : State L}
    (h : EvalsTo (TM2.step P) x (some y)) :
    EvalsTo (TM2.step (relocate e P)) (renameState e x) (some (renameState e y)) := by
  have he : Function.Semiconj (Option.map (renameState e))
      (fun c : Option (State L) => c.bind (TM2.step P))
      (fun c : Option (State (Fin n)) => c.bind (TM2.step (relocate e P))) :=
    rename_step e P
  refine ⟨h.steps, ?_⟩
  exact ((he.iterate_right h.steps) (some x)).symm.trans
    (congrArg (Option.map (renameState e)) h.evals_in_steps)

end

end FTQCLean.AharonovBenOr.GateNames
