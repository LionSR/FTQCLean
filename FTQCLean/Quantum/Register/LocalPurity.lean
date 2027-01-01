/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Register.PauliReduction
import FTQCLean.Quantum.Code.Enumerators.WeightEnumerator

/-!
# Purity decomposition on arbitrary qubit regions

The excess of normalized purity over its value at the maximally mixed
state is a nonnegative weighted count of nonempty supports contained
in the region. The weights are independent of the choice of region.
-/

open Finset Pauli

namespace Matrix

/-- Dimension times purity minus one. On states it vanishes exactly
at the maximally mixed state. -/
noncomputable def purityExcess {α : Type*} [Fintype α] (ρ : Matrix α α ℂ) : ℝ :=
  Fintype.card α * (ρ * ρ).trace.re - 1

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {ρ : Matrix (ι → F2) (ι → F2) ℂ}

private theorem lifted_parseval (hρ : ρ.IsHermitian) (A : Finset ι) :
    (2 : ℂ) ^ A.card * (liftReduction A ρ * ρ).trace =
      ∑ v : Symp ι F2, if v.support ⊆ A then
        (Complex.normSq (sigma v * ρ).trace : ℂ) else 0 := by
  conv_lhs => enter [2, 1, 1, 2]; rw [eq_sum_trace_smul_sigma ρ]
  rw [map_sum, Finset.sum_mul, trace_sum, Finset.mul_sum]
  refine sum_congr rfl fun v _ => ?_
  have hc : star (sigma v * ρ).trace = (sigma v * ρ).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, hρ.eq, conjTranspose_sigma, trace_mul_comm]
  have hp : (2 : ℂ) ^ Fintype.card ι = 2 ^ A.card * 2 ^ Aᶜ.card := by
    rw [← pow_add, card_add_card_compl]
  rw [Complex.normSq_eq_conj_mul_self, ← Complex.star_def, hc, map_smul,
    liftReduction_pauli, GenPauli.support, toSymp_herm]
  split_ifs
  · rw [smul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, hp]
    field_simp
  simp

/-- Local Parseval identity with the scalar Pauli removed. It needs
Hermiticity and normalization, without positivity. -/
theorem purityExcess_reducedOn (hρ : ρ.IsHermitian) (ht : ρ.trace = 1) (A : Finset ι) :
    purityExcess (reducedOn (X := fun _ : ι => F2) A ρ) =
      ∑ v : Symp ι F2 with v ≠ 0, if v.support ⊆ A then
        Complex.normSq (sigma v * ρ).trace else 0 := by
  have he := lifted_parseval hρ A
  change (2 : ℂ) ^ A.card * (placeOn (X := fun _ : ι => F2) A (reducedOn A ρ) * ρ).trace =
    _ at he
  rw [trace_placeOn_mul] at he
  have h := congrArg Complex.re he
  rw [← add_sum_erase _ _ (mem_univ (0 : Symp ι F2))] at h
  have hzero : sigma (0 : Symp ι F2) = 1 := by simp [sigma]
  simp only [Symp.support_zero, empty_subset, ite_true, hzero, one_mul, ht, Complex.normSq_one,
    Complex.ofReal_one, Complex.add_re, Complex.one_re, Complex.re_sum, apply_ite Complex.re,
    Complex.ofReal_re, Complex.zero_re, Complex.mul_re,
    ← Complex.ofReal_ofNat, ← Complex.ofReal_pow, Complex.ofReal_im, zero_mul, sub_zero] at h
  rw [purityExcess, Fintype.card_fun, ZMod.card, Fintype.card_coe, Nat.cast_pow, Nat.cast_ofNat,
    filter_ne']
  linarith only [h]

end Matrix
