/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Ordered
import FTQCLean.FT.AharonovBenOr.BitMachine.Sizes

/-!
# Exact bit budgets for the two ordered ports of a routing token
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

def listCost (n : ℕ) := n * (2 * n + 2) + 1

def tokenCost (n b : ℕ) := 10 + b + 3 * listCost n

theorem order_limit (f : A → ℕ) (h : Fintype.card A ≤ n) (hf : ∀ i, f i ≤ n) :
    (lists unary (order A f)).length ≤ listCost n := by
  refine (lists_bound (n := n) ?_).trans ?_
  · intro j hj
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
    rw [unary_length]
    exact hf _
  rw [order, List.length_ofFn]
  exact Nat.succ_le_succ (Nat.mul_le_mul_right _ h)

theorem map_limit (i : C ≃ A) (h : Fintype.card A ≤ n) :
    (lists unary (portMap i)).length ≤ listCost n :=
  order_limit _ ((Fintype.card_congr i).trans_le h)
    fun _ => (Fintype.equivFin A _).isLt.le.trans h

theorem sum_limit (A C : Ports) (h : Fintype.card A + Fintype.card C ≤ n) :
    (lists unary (portSum A C)).length ≤ listCost n := by
  refine order_limit _ (Fintype.card_sum.trans_le h) ?_
  rintro (a | c)
  · exact (Fintype.equivFin A a).isLt.le.trans ((Nat.le_add_right _ _).trans h)
  exact (Nat.add_le_add_left (Fintype.equivFin C c).isLt.le _).trans h

theorem route_limit (a : E → Bits) (b : ℕ) {p q : List ℕ}
    (ht : t ≤ 2) (hp : (lists unary p).length ≤ listCost n)
    (hq : (lists unary q).length ≤ listCost n) :
    (tokenCode a (.inr (t, p, q))).length ≤ tokenCost n b := by
  simp only [tokenCode, FinitePrecision.BitTime.union, routeCode, both,
    List.length_cons, unary_length, pair_length, tokenCost]
  omega

end Concise

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
