/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Levels

/-!
# Polynomial-time iteration for the encoded circuit without external panels
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

variable (P : Book G S m) (a : G.Symbol → Bits) (e : G.Symbol ≃ Fin n)

theorem internal_growth [Fintype G.Symbol] (l : List (Token G.Symbol)) (i : ℕ) :
    (file a ((growFile P)^[i] l)).length ≤
      (multiplier P a + 1) ^ i * (file a l).length := by
  induction i with
  | zero => rw [pow_zero, one_mul]; exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', pow_succ', Nat.mul_assoc]
    exact (grow_size P _ _).trans (Nat.mul_le_mul (Nat.le_succ _) ih)

theorem internal_fast {b : E → Bits} {j : E → ℕ} {u : E → List (Token G.Symbol)}
    (hu : Fast b (file (symbol e)) u) (hj : Fast b unary j)
    (hp : Bound (FinitePrecision.BitTime.length b) fun x => 2 ^ j x) :
    Fast b (file (symbol e)) fun x => (growFile P)^[j x] (u x) := by
  let := Fintype.ofEquiv (Fin n) e.symm
  let k := multiplier P (symbol e) + 1
  have hr := (fixed_exp k hp).mul hu.size
  refine Fast.iterate (s := fun x i => (growFile P)^[i] (u x)) hj hu (grow_fast P e)
    (fun _ _ _ => (Function.iterate_succ_apply' ..).symm) hr ?_
  intro x i hi
  exact (internal_growth P _ _ _).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) hi))

theorem internal_file {u : Net G J A B} {x y l} (h : Spells u x y l) (r : ℕ) :
    Spells (P.compile r u) (regionOrder S r x) (regionOrder S r y) ((growFile P)^[r] l) := by
  induction r generalizing J A B l with
  | zero => exact h
  | succ r ih =>
    rw [Function.iterate_succ_apply]
    exact ih (grow_file P h)

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
