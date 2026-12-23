/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Computable.Balance
import FTQCLean.FT.AharonovBenOr.Numbers.Computable.Algebraic

/-!
# Dyadic iterations with bounded intermediate storage
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing

variable {α β γ : Type} {a : α → Bits} {b : β → Bits} {c : γ → Bits}
    {d k l m n t : ℕ} {x y z : ℂ}

abbrev Point := ℕ × Digit
def pointCode := both unary digitCode
def valueAt (q : Point) := dyad q.1 q.2

def iterateDigit (p : ℕ) (v : Digit) (step : Point → ℕ → Digit) : ℕ → Digit
  | 0 => v
  | k + 1 => step (p + k, reduceDigit (iterateDigit p v step k)) (p + k + 1)

theorem value_reduced (t : ℕ) (v : Digit) : dyad t (reduceDigit v) = dyad t v := by
  rw [dyad, dyad, reduce_value]

theorem storage {v : Digit} (h : ‖dyad k v‖ ≤ (2 : ℝ) ^ l) :
    (digitCode (reduceDigit v)).length ≤ 40 * (k + l + 1) + 16 := by
  apply digit_length
  apply reduced_within
  rw [← scale_dyad k, norm_mul, norm_pow, Nat.cast_pow, pow_add]
  simpa only [Complex.norm_ofNat, Nat.cast_ofNat] using
    (mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 2 ^ k by positivity))

theorem iterate_fast {p : ℕ} {v : Digit} {step : Point → ℕ → Digit}
    (hs : Fast₂ pointCode unary digitCode step)
    (h : ∀ k : ℕ, ‖dyad (p + k) (iterateDigit p v step k)‖ ≤ (2 : ℝ) ^ l) :
    Fast unary digitCode fun k => reduceDigit (iterateDigit p v step k) := by
  let s (_ k : ℕ) := reduceDigit (iterateDigit p v step k)
  let f (_ : ℕ) (q : Point) := reduceDigit (step (p + q.1, q.2) (p + q.1 + 1))
  have hk : Fast pointCode unary (fun q => p + q.1) :=
    Fast₂.add.comp (Fast.const p) Fast.fst
  have hf : Fast pointCode digitCode (f 0) :=
    reduce_fast.comp (hs.comp (hk.pair Fast.snd) (Fast.succ.comp hk))
  have hb := ((Bound.const _ 40).mul (((Bound.const _ p).add
    (Fast.identity unary).unary_bound).add (Bound.const _ l)).succ).add (Bound.const _ 16)
  refine Fast.recurse (s := s) (f := f) (Fast.identity unary) (Fast.const _)
    (hf.comp Fast.snd) (fun _ _ _ => rfl) hb ?_
  intro x i hi
  exact (storage (h i)).trans (by dsimp only [id]; omega)

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
