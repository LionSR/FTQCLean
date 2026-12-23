/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BitMachine.Machine
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Network

/-!
# Growth of the main stack during a finite instruction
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

/-- A TM2 step may perform more than one push. This constant
accounts for the entire straight-line statement and both branches. -/
def pushes : Statement L → ℕ
  | .push _ _ q => pushes q + 1
  | .pop _ _ q | .peek _ _ q | .load _ q => pushes q
  | .branch _ p q => max (pushes p) (pushes q)
  | .goto _ | .halt => 0

theorem single_growth (p : Statement L) (x : Bool) (s : Store) (i : Lane) :
    ((TM2.stepAux p x s).stk i).length ≤ (s i).length + pushes p := by
  induction p generalizing x s with
  | push j a p hp =>
    rw [TM2.stepAux, pushes]
    apply (hp _ _).trans
    by_cases h : i = j
    · subst j
      rw [Function.update_self, List.length_cons]
      omega
    rw [Function.update_of_ne h]
    omega
  | pop j a p hp =>
    rw [TM2.stepAux, pushes]
    apply (hp _ _).trans
    by_cases h : i = j
    · subst j
      rw [Function.update_self, List.length_tail]
      omega
    rw [Function.update_of_ne h]
  | peek j a p hp | load a p hp => exact hp _ _
  | branch a p q hp hq =>
    cases hx : a x <;> simp only [TM2.stepAux, hx, Bool.cond_true, Bool.cond_false, pushes]
    · exact (hq _ _).trans (Nat.add_le_add_left (le_max_right _ _) _)
    exact (hp _ _).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto | halt => exact Nat.le_refl _

def pace [Fintype L] (P : L → Statement L) := ∑ x, pushes (P x)

def height (i : Lane) (c : Option (State L)) := c.elim 0 fun s => (s.stk i).length

theorem growth [Fintype L] (P : L → Statement L) (i : Lane) (c : Option (State L)) :
    height i (c.bind (TM2.step P)) ≤ height i c + pace P := by
  rcases c with _ | ⟨_ | l, x, s⟩
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  exact (single_growth (P l) x s i).trans (Nat.add_le_add_left
    (Finset.single_le_sum (f := fun y => pushes (P y)) (fun _ _ => Nat.zero_le _)
      (mem_univ l)) _)

end Concise

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
