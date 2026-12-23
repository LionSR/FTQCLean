/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Groups
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Quotient
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Table

/-!
# Polynomial time for a full local decoding pass
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

theorem groups_fast [DecidableEq E] [Finite E] (S : Ports) [Nonempty S]
    {a : E → Bits} (ha : Tests a) (b : F → Bits) (f : (S → E) → F) (zero : E) :
    Fast (lists a) (lists b) (groups S f zero) := by
  have h := indices_fast.comp ((quotient_fast (Fintype.card S) Fintype.card_pos).comp
    (Fast.list_length a))
  let g (p : List E × ℕ) (j : S) := p.1[p.2 * Fintype.card S + position S j]?.getD zero
  have hg (j : S) : Fast (both (lists a) unary) a (fun p => g p j) :=
    Fast₂.getD.comp ((Fast₂.get a).comp Fast.fst
      (Fast₂.add.comp (Fast₂.mul.comp Fast.snd (Fast.const _)) (Fast.const _)))
      (Fast.const zero)
  have hv : Fast₂ (lists a) unary b (fun l i => f (g (l, i))) :=
    ha.table g hg f b zero
  exact h.map hv

variable [Fintype E]

def stride (a : E → Bits) := ∑ x, (2 * (a x).length + 2)

theorem list_bound (a : E → Bits) (l : List E) :
    (lists a l).length ≤ l.length * stride a + 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h : 2 * (a x).length + 2 ≤ stride a :=
      Finset.single_le_sum (f := fun y => 2 * (a y).length + 2) (fun _ _ => Nat.zero_le _)
        (mem_univ x)
    rw [lists_cons, List.length_cons, Nat.succ_mul l.length]
    omega

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
