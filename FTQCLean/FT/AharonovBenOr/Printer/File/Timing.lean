/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Levels

/-!
# Computing the depth and local bit precision in integers

A power of two slightly above the bit budget lets both logarithmic
ceilings in the physical theorem be met without real operations.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

def targetBits (c k v : ℕ) := 4 * (k + v.size + c + 1)

def exponent (c k v : ℕ) := (targetBits c k v).size

def scale (c k v : ℕ) := 2 ^ exponent c k v

def localPrecision (c k v : ℕ) := 2 * (scale c k v + 1) - 1

def rounds (c k v : ℕ) := exponent c k v + 2

theorem nextPower_fast : Fast unary unary (fun i => 2 ^ i.size) := by
  have hh := exp_size_bound (Fast.identity unary)
  have hd : Fast unary unary (fun i => 2 * i) :=
    Fast₂.mul.comp (Fast.const 2) (Fast.identity _)
  refine Fast.iterate (s := fun _ i => 2 ^ i) size_fast
    (Fast.const 1) hd (fun _ _ _ => (pow_succ' _ _).symm) hh ?_
  intro x i hi
  rw [unary_length]
  exact Nat.pow_le_pow_right (by decide) hi

variable {a : E → Bits} {k v : E → ℕ} (c : ℕ)

theorem target_fast (hk : Fast a unary k) (hv : Fast a unary v) :
    Fast a unary (fun x => targetBits c (k x) (v x)) :=
  Fast₂.mul.comp (Fast.const 4) (Fast.succ.comp
    (Fast₂.add.comp (Fast₂.add.comp hk (size_fast.comp hv)) (Fast.const c)))

theorem local_fast (hk : Fast a unary k) (hv : Fast a unary v) :
    Fast a unary (fun x => localPrecision c (k x) (v x)) :=
  Fast.pred.comp (Fast₂.mul.comp (Fast.const 2)
    (Fast.succ.comp (nextPower_fast.comp (target_fast c hk hv))))

theorem rounds_fast (hk : Fast a unary k) (hv : Fast a unary v) :
    Fast a unary (fun x => rounds c (k x) (v x)) :=
  Fast.succ.comp (Fast.succ.comp (size_fast.comp (target_fast c hk hv)))

theorem rounds_bound (hk : Fast a unary k) (hv : Fast a unary v) :
    Bound (FinitePrecision.BitTime.length a) (fun x => 2 ^ rounds c (k x) (v x)) := by
  apply ((exp_size_bound (target_fast c hk hv)).mul (Bound.const _ 4)).mono
  intro x
  rw [rounds, pow_add]
  exact le_rfl

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
