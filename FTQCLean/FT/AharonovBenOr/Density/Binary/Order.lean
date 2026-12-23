/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Density.Polynomial.Infinite

/-!
# Rational overlap and the order of a product of reflections

A prime denominator in the rational trace forces a nonzero residue
at every positive time, including characteristic two. This last
case is needed for three Hadamards on the CSS gate alphabet.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialDensity

noncomputable section

variable {N : Type} [Fintype N] [DecidableEq N]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {K : Subgroup (Matrix.unitaryGroup N ℂ)} {i j k : N}

open ClosedSubgroupTangent
open scoped Matrix.Norms.L2Operator

namespace RationalTurn

variable {p : ℕ} {k : ℤ} {t : ℂ} {s : ℕ → ℂ}

structure Trace (s : ℕ → ℂ) (t : ℂ) : Prop where
  zero : s 0 = 2
  one : s 1 = t
  next : ∀ n, s (n + 2) = t * s (n + 1) - s n

def numerator (p : ℕ) (k : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => k
  | n + 2 => k * numerator p k (n + 1) - (p : ℤ) ^ 2 * numerator p k n

theorem residue [Fact p.Prime] (hk : (k : ZMod p) ≠ 0) :
    ∀ n : ℕ, (numerator p k (n + 1) : ZMod p) ≠ 0
  | 0 => hk
  | n + 1 => by
    rw [numerator, Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_pow,
      Int.cast_natCast, ZMod.natCast_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
      zero_mul, sub_zero]
    exact mul_ne_zero hk (residue hk n)

theorem Trace.clear (h : Trace s t) (ht : (p : ℂ) * t = k) :
    ∀ n : ℕ, (numerator p k n : ℂ) = p ^ n * s n
  | 0 => by norm_num [numerator, h.zero]
  | 1 => by rw [numerator, pow_one, h.one, ht]
  | n + 2 => by
    rw [numerator, Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_pow,
      Int.cast_natCast, h.clear ht (n + 1), h.clear ht n, h.next, ← ht]
    ring

theorem Trace.no_return [Fact p.Prime] (h : Trace s t) (ht : (p : ℂ) * t = k)
    (hk : (k : ZMod p) ≠ 0) (n : ℕ) (hn : 0 < n) : s n ≠ 2 := by
  intro he
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hq := h.clear ht (n + 1)
  rw [he] at hq
  have hz : numerator p k (n + 1) = (p : ℤ) ^ (n + 1) * 2 := by exact_mod_cast hq
  apply residue hk n
  rw [hz, Int.cast_mul, Int.cast_pow, Int.cast_natCast, ZMod.natCast_self,
    zero_pow hn.ne', zero_mul]

end RationalTurn

end

end FTQCLean.AharonovBenOr.PolynomialDensity
