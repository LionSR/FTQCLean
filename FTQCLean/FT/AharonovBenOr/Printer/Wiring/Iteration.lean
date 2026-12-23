/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Contraction
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Broadcast

/-!
# Bounds at every intermediate state of the classical input and output passes
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

theorem symbol_passes {a : I → Bits} {b : E → Bits} [Finite E]
    {l : I → List E} {j : I → ℕ} {f : List E → List E} (m : ℕ) (hm : 0 < m)
    (hl : Fast a (lists b) l) (hj : Fast a unary j) (hf : Fast (lists b) (lists b) f)
    (he : ∀ s, (f s).length ≤ s.length * m)
    (hp : Bound (FinitePrecision.BitTime.length a) fun x => m ^ j x) :
    Fast a (lists b) fun x => f^[j x] (l x) := by
  let := Fintype.ofFinite E
  have hk (s : List E) (n : ℕ) : (f^[n] s).length ≤ s.length * m ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ, ← Nat.mul_assoc]
      exact (he _).trans (Nat.mul_le_mul_right _ ih)
  have hr := ((hl.size.mul hp).mul (Bound.const _ (stride b))).succ
  refine Fast.iterate (s := fun x i => f^[i] (l x)) hj hl hf
    (fun _ _ _ => (Function.iterate_succ_apply' ..).symm) hr ?_
  intro x i hi
  apply (list_bound b _).trans
  exact Nat.succ_le_succ (Nat.mul_le_mul_right _
    ((hk _ _).trans (Nat.mul_le_mul (count_le _ _) (Nat.pow_le_pow_right hm hi))))

theorem broadcast_fast (a : E → Bits) (s : ℕ) :
    Fast (lists a) (lists a) (broadcast s) := by
  have hv (n : ℕ) : Fast a (lists a) (fun x => List.replicate n x) := by
    induction n with
    | zero => exact Fast.const []
    | succ n ih =>
      apply (Fast₂.cons.comp (Fast.identity _) ih).of_eq
      exact fun _ => List.replicate_succ.symm
  have hh : Fast₂ (lists a) a (lists a) (fun _ x => List.replicate s x) :=
    (hv s).comp Fast.snd
  exact (Fast.identity _).flatMap hh

theorem broadcast_levels_fast {a : I → Bits} {b : E → Bits} [Finite E]
    {l : I → List E} {j : I → ℕ} (s : ℕ) (hs : 0 < s)
    (hl : Fast a (lists b) l) (hj : Fast a unary j)
    (hp : Bound (FinitePrecision.BitTime.length a) fun x => 2 ^ j x) :
    Fast a (lists b) fun x => (broadcast s)^[j x] (l x) :=
  symbol_passes s hs hl hj (broadcast_fast b s)
    (fun x => (broadcast_length _ x).le) (fixed_exp s hp)

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
