/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Entropy.Pulse
import QICLean.Entropy.Relative.PauliDissipation

/-!
# Two Pauli directions as a product of binary averages

We use QICLean's generator and its exponential, in the normalization of
PauliDissipation.twoPauliGenerator. The two biases at time t are exp(-2γt).
-/

open Matrix SpinCover PauliDissipation
open scoped ComplexOrder Kronecker

namespace Reliability.Pauli

noncomputable section

open Reliability.Entropy

local notation "Qubit" => Matrix (Fin 2) (Fin 2) ℂ

/-- Two successive averages with the given biases. -/
def pair (a b : Fin 3) (x y : ℝ) : Module.End ℂ Qubit :=
  pulse (pauli b) y ∘ₗ pulse (pauli a) x

theorem unitary (a : Fin 3) : (pauli a)ᴴ * pauli a = 1 := by simp

theorem pair_channel (a b : Fin 3) {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y)
    (hy' : y ≤ 1) : IsKrausCPTP (pair a b x y) :=
  isKrausCPTP_comp (pulse_channel (unitary a) hx hx') (pulse_channel (unitary b) hy hy')

private theorem pulse_one (a : Fin 3) (x : ℝ) : pulse (pauli a) x 1 = 1 := by
  rw [pulse_apply, mix, Matrix.mul_one, pauli_conjTranspose, pauli_sq, ← add_smul]
  rw [show (1 + x) / 2 + (1 - x) / 2 = 1 by ring, one_smul]

private theorem pulse_pauli (a k : Fin 3) (x : ℝ) :
    pulse (pauli a) x (pauli k) = (if a = k then (1 : ℂ) else (x : ℂ)) • pauli k := by
  rw [pulse_apply, mix, pauli_conjTranspose, pauli_mul_pauli_mul]
  split
  · rw [← add_smul, show (1 + x) / 2 + (1 - x) / 2 = 1 by ring, one_smul, one_smul]
  · rw [smul_neg, ← sub_eq_add_neg, ← sub_smul,
      show (1 + x) / 2 - (1 - x) / 2 = x by ring, ← Complex.coe_smul]

theorem pair_erase {a b : Fin 3} (hab : a ≠ b) (A : Qubit) :
    pair a b 0 0 A = (A.trace / 2) • (1 : Qubit) := by
  have he (k : Fin 3) : pair a b 0 0 (pauli k) = 0 := by
    rw [pair, LinearMap.comp_apply, pulse_pauli, map_smul, pulse_pauli]
    by_cases h : a = k
    · simp [← h, hab.symm]
    · simp [h]
  have hi : pair a b 0 0 1 = 1 := by rw [pair, LinearMap.comp_apply, pulse_one, pulse_one]
  conv_lhs => rw [pauli_expansion A]
  simp only [map_add, map_smul, map_sum, he, hi, smul_zero, Finset.sum_const_zero, add_zero]

open scoped TNOperatorSpace in
private theorem real_eigen {L : Module.End ℂ Qubit} {X : Qubit} {r : ℝ}
    (h : L X = (r : ℂ) • X) (t : ℝ) :
    expSemigroup L t X = (Real.exp (r * t) : ℂ) • X := by
  let : AddCommGroup Qubit := Matrix.linftyOpNormedAddCommGroup.toAddCommGroup
  let : NormedAddCommGroup Qubit := Matrix.linftyOpNormedAddCommGroup
  let : Module ℝ Qubit := (TNOperatorSpace.instNormedSpaceRealMatrixComplex (Fin 2)).toModule
  let : TopologicalSpace Qubit := PseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let : NormedSpace ℝ Qubit := TNOperatorSpace.instNormedSpaceRealMatrixComplex (Fin 2)
  let : ContinuousSMul ℝ Qubit := inferInstance
  let f := fun u : ℝ ↦ Complex.exp (r * ((t : ℂ) - u)) • expSemigroup L u X
  have hd (u : ℝ) : HasDerivAt f 0 u := by
    have hc := (((hasDerivAt_const u (t : ℂ)).sub
      Complex.ofRealCLM.hasDerivAt).const_mul (r : ℂ)).cexp
    have hg := hasDerivAt_expSemigroup_apply L X u
    rw [h, map_smul] at hg
    have hs := hc.fun_smul hg
    simp only [Pi.sub_apply, show Complex.ofRealCLM 1 = 1 from Complex.ofReal_one,
      zero_sub, mul_neg, mul_one, smul_smul, neg_smul, add_neg_cancel] at hs
    exact hs
  have he := is_const_of_deriv_eq_zero (f := f) (fun u ↦ (hd u).differentiableAt)
    (fun u ↦ (hd u).deriv) t 0
  simpa [f, expSemigroup_zero, Complex.ofReal_exp] using he

/-- The factorization is exact as a linear map on all complex matrices. -/
theorem semigroup (a b : Fin 3) (g h : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    expSemigroup (twoPauliGenerator a b g h) t =
      pair a b (Real.exp (-2 * g * t)) (Real.exp (-2 * h * t)) := by
  let L := twoPauliGenerator a b g h
  let T := pair a b (Real.exp (-2 * g * t)) (Real.exp (-2 * h * t))
  have hi : expSemigroup L t 1 = T 1 := by
    rw [expSemigroup_apply_eq_self_of_generator_apply_eq_zero L
      (twoPauliGenerator_one a b g h) t ht]
    simp only [T, pair, LinearMap.comp_apply, pulse_one]
  have he (k : Fin 3) : expSemigroup L t (pauli k) = T (pauli k) := by
    rw [real_eigen (twoPauliGenerator_pauli a b k g h)]
    simp only [T, pair, LinearMap.comp_apply, pulse_pauli, map_smul, smul_smul, mul_add,
      add_mul, Real.exp_add, Complex.ofReal_mul]
    split_ifs <;> simp
  change expSemigroup L t = T
  apply LinearMap.ext
  intro X
  rw [pauli_expansion X]
  simp only [map_add, map_sum, map_smul, hi, he]

end

end Reliability.Pauli
