/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.Quantum.Code.Subsystem.LogicalCoherence
import FTQCLean.Quantum.Code.Subsystem.PauliPair
import FTQCLean.Quantum.Code.Subsystem.ChebyshevWindow

/-!
# Gauge expansion during a burst

Suppose all errors on at most t unknown sites carry a logical system
from an input encoding W into an output encoding V. An off-diagonal
matrix unit for W has no Pauli coefficient below weight 2t+1. Pair
it with the corresponding matrix unit for V. Their signed weight
integrates every polynomial of degree at most t as a point mass at zero.

Consequently any polynomial of degree at most t bounded in modulus by
one on the integers from 2t+1 to n gives a lower bound on the ratio
of output to input gauge dimensions. The bound is the square of the
value at zero. The Chebyshev polynomial gives an explicit example.
-/

open Matrix Pauli OperatorQEC
open scoped Polynomial

namespace Reliability.ExactMemory.LocalFaults

open Harper

variable {ι A G H : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
  [Nontrivial A] [Fintype G] [DecidableEq G] [Nonempty G] [Fintype H] [DecidableEq H]
  {t d : ℕ} {W : Matrix (Word ι) (A × G) ℂ} {V : Matrix (Word ι) (A × H) ℂ}

/-- Polynomial tests bound the relative expansion of the gauge. -/
theorem Carries.polynomial (h : Carries W V t) (hw : Wᴴ * W = 1) (hv : Vᴴ * V = 1)
    {p : ℝ[X]} (hp : p.natDegree ≤ t)
    (hb : ∀ j : ℕ, 2 * t + 1 ≤ j → j ≤ Fintype.card ι → |p.eval (j : ℝ)| ≤ 1) :
    p.eval 0 ^ 2 * Fintype.card G ≤ (Fintype.card H : ℝ) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  refine PauliPair.amplification (M := Logical.unit W a b) (N := Logical.unit V a b)
    (by positivity) ?_ ?_ (Logical.low (h.distance hw hv) hab) ?_ hp hb
  · rw [Logical.square hw, Complex.natCast_re]
  · rw [Logical.square hv, Complex.natCast_re]
  intro v hv'
  rw [Logical.pairing h hw hv a b v hv', Complex.natCast_re]

/-- At every cutoff d ≤ 2t+1 below n, use a Chebyshev test on [d,n]. -/
theorem Carries.chebyshev (h : Carries W V t) (hw : Wᴴ * W = 1) (hv : Vᴴ * V = 1)
    (hd : d ≤ 2 * t + 1) (hn : d < Fintype.card ι) :
    Real.cosh ((t : ℝ) * Window.angle (Fintype.card ι) d) ^ 2 * Fintype.card G ≤
      (Fintype.card H : ℝ) := by
  rw [← Window.at_zero hn]
  exact h.polynomial hw hv (Window.degree _ _ _) fun _ hl hu ↦
    Window.bounded hn t (by exact_mod_cast hd.trans hl) (by exact_mod_cast hu)

variable {N : KrausFamily (Word ι) (Word ι)}

/-- The output rank before any recovery must pay this factor on
the entire initial code, with all gauge states included. -/
theorem rank_polynomial (hw : Wᴴ * W = 1) (hn : N.IsTP) (hc : Correctable N W)
    (ht : siteErrors (fun _ : ι ↦ F2) t ≤ Submodule.span ℂ (Set.range N.op))
    {p : ℝ[X]} (hp : p.natDegree ≤ t)
    (hb : ∀ j : ℕ, 2 * t + 1 ≤ j → j ≤ Fintype.card ι → |p.eval (j : ℝ)| ≤ 1) :
    (Fintype.card A : ℝ) * (p.eval 0 ^ 2 * Fintype.card G) ≤ outputRank W N := by
  obtain ⟨m, V, _, hv, hr, h⟩ := carries_image hw hn hc ht
  rw [hr, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (by simpa using h.polynomial hw hv hp hb) (by positivity)

end Reliability.ExactMemory.LocalFaults
