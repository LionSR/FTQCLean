/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.Quantum.Code.Subsystem.SubsystemMoments
import FTQCLean.Quantum.Code.Subsystem.ChebyshevWindow

/-!
# Distance versus the fraction occupied by a subsystem code

If the distance is d and the ambient dimension is 2ⁿ, the code
dimension (including the gauge) is at most 2ⁿ divided by the square
of cosh((d−1) arcosh((n+d)/(n−d))/2). No assumption is made on
the structure of the encoding or on the initial gauge state.
-/

open Matrix Pauli Finset
open scoped Polynomial

namespace Reliability.SubsystemDistance

open Harper PauliPair

variable {ι A G : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
  [Nontrivial A] [Fintype G] [DecidableEq G] [Nonempty G] {d : ℕ}
  {W : Matrix (Word ι) (A × G) ℂ}

/-- A polynomial test for the full code dimension. Nonnegativity is
only required on integer weights. -/
theorem polynomial (h : SubsystemDistance W d) {p : ℝ[X]} (hp : p.natDegree < d)
    (hl : ∀ j : ℕ, j ≤ Fintype.card ι → 0 ≤ p.eval (j : ℝ))
    (hu : ∀ j : ℕ, d ≤ j → j ≤ Fintype.card ι → p.eval (j : ℝ) ≤ 1) :
    p.eval 0 * ((Fintype.card A : ℝ) * Fintype.card G) ≤ 2 ^ Fintype.card ι := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  let M := Logical.unit W a b
  let P := W * Wᴴ
  have hn (E : QubitOp ι) (v : Symp ι F2) : 0 ≤ pair E E v := by
    rw [self]
    positivity
  have he (v : Symp ι F2) :
      p.eval (Symp.weight v : ℝ) * pair M M v ≤ pair M M v := by
    rcases lt_or_ge (Symp.weight v) d with hm | hm
    · simp [M, self, Logical.low h hab v hm]
    exact mul_le_of_le_one_left (hn _ _) (hu _ hm (Symp.weight_le_card _))
  have hs : p.eval 0 * ((Fintype.card A : ℝ) * Fintype.card G) ^ 2 ≤
      (Fintype.card A : ℝ) * (2 ^ Fintype.card ι * Fintype.card G) := by
    calc
      _ = p.eval (Symp.weight (0 : Symp ι F2) : ℝ) * pair P P 0 := by
        simp [P, Logical.origin h.1]
      _ ≤ ∑ u, p.eval (Symp.weight u : ℝ) * pair P P u :=
        single_le_sum (f := fun u ↦ p.eval (Symp.weight u : ℝ) * pair P P u)
          (fun u _ ↦ mul_nonneg (hl _ (Symp.weight_le_card u)) (hn _ _)) (mem_univ _)
      _ = (Fintype.card A : ℝ) * ∑ u, p.eval (Symp.weight u : ℝ) * pair M M u :=
        Logical.moments h a b hp
      _ ≤ (Fintype.card A : ℝ) * ∑ u, pair M M u :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun u _ ↦ he u) (by positivity)
      _ = _ := by unfold M; rw [total, Logical.square h.1, Complex.natCast_re]
  apply le_of_mul_le_mul_right _ (show 0 < (Fintype.card A : ℝ) * Fintype.card G by positivity)
  linarith only [hs]

/-- At fixed positive occupied fraction the distance is at most of
order the cube root of the width. This is the finite Chebyshev bound. -/
theorem fraction (h : SubsystemDistance W d) (hd : 0 < d) (hn : d < Fintype.card ι) :
    Real.cosh (((d : ℝ) - 1) * Window.angle (Fintype.card ι) d / 2) ^ 2 *
      ((Fintype.card A : ℝ) * Fintype.card G) ≤ 2 ^ Fintype.card ι := by
  have hh := h.polynomial ((Window.degree_positive _ _ (d - 1)).trans_lt
    (by omega : d - 1 < d)) (fun _ hx ↦ Window.nonneg hn _ (by exact_mod_cast hx))
    (fun _ hx hy ↦ Window.upper hn _ (by exact_mod_cast hx) (by exact_mod_cast hy))
  rwa [Window.positive_zero hn, Nat.cast_sub hd, Nat.cast_one] at hh

end Reliability.SubsystemDistance
