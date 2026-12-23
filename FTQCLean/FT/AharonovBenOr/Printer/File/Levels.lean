/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Growth

/-!
# Polynomial bit time through a logarithmic number of levels

It suffices that two to the chosen depth be polynomial in the
input length. The calculation bounds every intermediate file,
including on prefixes before the last iteration.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

theorem pow_two_size (i : ℕ) : 2 ^ i.size ≤ 2 * i + 1 := by
  cases h : i.size with
  | zero => rw [pow_zero]; omega
  | succ k =>
    have hh : 2 ^ k ≤ i := Nat.lt_size.mp (by omega)
    rw [pow_succ']
    omega

variable {a : E → Bits} {j : E → ℕ}

theorem size_fast : Fast unary unary Nat.size :=
  Fast.binary_size.comp binary_fast

theorem exp_size_bound (h : Fast a unary j) :
    Bound (FinitePrecision.BitTime.length a) (fun x => 2 ^ (j x).size) :=
  ((Bound.const _ 2).mul h.unary_bound).succ.mono fun _ => pow_two_size _

theorem fixed_exp (b : ℕ) (h : Bound (FinitePrecision.BitTime.length a) fun x => 2 ^ j x) :
    Bound (FinitePrecision.BitTime.length a) (fun x => b ^ j x) := by
  apply (h.pow b).mono
  intro x
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (show b < 2 ^ b from Nat.lt_two_pow_self).le _

variable (P : Book G S m) (F R : Reader G S m) (e : G.Symbol ≃ Fin n)

theorem levels_fast {u : E → Buffer G.Symbol} (hu : Fast a (memory (symbol e)) u)
    (hj : Fast a unary j) (hp : Bound (FinitePrecision.BitTime.length a) fun x => 2 ^ j x) :
    Fast a (memory (symbol e)) fun x => (pass P F R)^[j x] (u x) := by
  let := Fintype.ofEquiv (Fin n) e.symm
  let b := growth P F R (symbol e)
  have hr := (Bound.const _ 4).mul ((fixed_exp b hp).mul hu.size)
  refine Fast.iterate (s := fun x i => (pass P F R)^[i] (u x))
    hj hu (pass_fast P F R e) (fun _ _ _ => (Function.iterate_succ_apply' ..).symm) hr ?_
  intro x i hi
  refine (footprint_bound _ _).2.trans (Nat.mul_le_mul_left _ ?_)
  apply (iterated_growth _ _ _ _ _ _).trans
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (growth_pos _ _ _ _) hi)
    (footprint_bound _ _).1

theorem protect_fast {l : E → List (Token G.Symbol)} {i k : E → ℕ}
    (hl : Fast a (file (symbol e)) l) (hi : Fast a unary i) (hk : Fast a unary k)
    (hj : Fast a unary j) (hp : Bound (FinitePrecision.BitTime.length a) fun x => 2 ^ j x) :
    Fast a (file (symbol e)) fun x => protect P F R (j x) (i x) (k x) (l x) :=
  (complete_fast _).comp
    (levels_fast P F R e ((hi.pair hk).pair (hl.pair (Fast.const []))) hj hp)

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
