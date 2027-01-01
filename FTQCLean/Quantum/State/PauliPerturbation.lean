/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Capacity.RegularizedConverse
import FTQCLean.Quantum.State.EntropyDeficit

/-!
# Single-Pauli perturbations of maximal mixing

The marginal deficit of a state with one nonidentity Pauli coefficient
is either zero or its full-system deficit, according to containment of
the Pauli support. This works in every dimension of the qubit register.
-/

open Finset Matrix Real Pauli Capacity
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : Matrix (ι → F2) (ι → F2) ℂ}

/-- Extending a reduced state by a maximally mixed complement preserves
its deficit from maximal entropy. -/
theorem entropyDeficit_liftReduction (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (A : Finset ι) :
    entropyDeficit (((2 : ℂ) ^ Aᶜ.card)⁻¹ • liftReduction A ρ) =
      entropyDeficit (reducedOn (X := fun _ => F2) A ρ) := by
  let X := fun _ : ι => F2
  let α := {i // i ∉ A} → F2
  let τ := ((Fintype.card α : ℝ)⁻¹) • (1 : Matrix α α ℂ)
  let σ := reducedOn (X := X) A ρ
  have hp : σ.PosSemidef := hρ.reducedOn (X := X) A
  have hs : σ.trace = 1 := (trace_reducedOn _ _).trans ht
  have hτ : τ.PosSemidef := PosSemidef.one.smul (by positivity)
  have h₁ : τ.trace = 1 := by
    unfold τ
    rw [trace_smul, trace_one, Complex.real_smul]
    push_cast
    exact inv_mul_cancel₀ (by positivity)
  have hc : Fintype.card α = 2 ^ Aᶜ.card := by
    unfold α
    rw [Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl, Fintype.card_coe, card_compl]
  have he : ((2 : ℂ) ^ Aᶜ.card)⁻¹ • liftReduction A ρ =
      reindex (Register.cut X A).symm (Register.cut X A).symm (σ ⊗ₖ τ) := by
    unfold τ
    rw [hc, Nat.cast_pow, Nat.cast_ofNat, ← Complex.coe_smul, Complex.ofReal_inv,
      Complex.ofReal_pow, Complex.ofReal_ofNat, kronecker_smul]
    rfl
  rw [entropyDeficit, he, traceEntropy_reindex _ (hp.kronecker hτ).isHermitian,
    traceEntropy_kronecker hp hτ hs h₁, traceEntropy_maxMixed, entropyDeficit, hc]
  unfold σ X
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_coe, Nat.cast_pow,
    Nat.cast_ofNat, log_pow]
  rw [← show (A.card : ℝ) + Aᶜ.card = Fintype.card ι by exact_mod_cast card_add_card_compl A]
  ring

end Matrix

namespace Pauli

variable {ι : Type} [Fintype ι] [DecidableEq ι] (v : Symp ι F2) (t : ℝ)

/-- Density matrix with a single nonidentity coefficient t, for
nonzero v and |t| ≤ 1. -/
noncomputable def bias : Matrix (ι → F2) (ι → F2) ℂ :=
  ((2 : ℂ) ^ Fintype.card ι)⁻¹ • (1 + (t : ℂ) • sigma v)

private theorem sigma_order : -1 ≤ sigma v ∧ sigma v ≤ 1 := by
  have hu : sigma v ∈ unitary (Matrix (ι → F2) (ι → F2) ℂ) := by
    rw [Unitary.mem_iff]
    simp [Matrix.star_eq_conjTranspose, conjTranspose_sigma]
  have hs := (sigma_isHermitian v).isSelfAdjoint
  simpa only [CStarRing.norm_of_mem_unitary hu, map_one] using
    And.intro hs.neg_algebraMap_norm_le_self hs.le_algebraMap_norm_self

theorem bias_bounds (ht : 0 ≤ t) : (bias v t).RelativeBounds (1 - t) (1 + t) := by
  let d := (2 : ℝ) ^ Fintype.card ι
  have he : bias v t = d⁻¹ • ((1 : Matrix (ι → F2) (ι → F2) ℂ) + t • sigma v) := by
    simp only [d, bias, ← Complex.coe_smul, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
  have hd : 0 ≤ d⁻¹ := by unfold d; positivity
  have h := sigma_order v
  rw [RelativeBounds, he, Set.mem_Icc, Fintype.card_fun, ZMod.card, Nat.cast_pow,
    Nat.cast_ofNat, div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, sub_smul,
    add_smul, one_smul, sub_eq_add_neg]
  exact ⟨smul_le_smul_of_nonneg_left (add_le_add_right
    (by rw [← smul_neg]; exact smul_le_smul_of_nonneg_left h.1 ht) _) hd,
    smul_le_smul_of_nonneg_left (add_le_add_right (smul_le_smul_of_nonneg_left h.2 ht) _) hd⟩

theorem bias_posSemidef (ht : 0 ≤ t) (ht' : t ≤ 1) : (bias v t).PosSemidef := by
  exact nonneg_iff_posSemidef.mp ((smul_nonneg
    (div_nonneg (sub_nonneg.mpr ht') (Nat.cast_nonneg _)) zero_le_one).trans
    (bias_bounds v t ht).1)

variable {v} {t}

private theorem trace_sigma_of_ne (hv : v ≠ 0) : (sigma v).trace = 0 := by
  simpa only [sigma_zero, Matrix.mul_one, ite_eq_right hv] using trace_sigma_mul_sigma v 0

theorem trace_bias (hv : v ≠ 0) (t : ℝ) : (bias v t).trace = 1 := by
  rw [bias, trace_smul, trace_add, trace_smul, trace_sigma_of_ne hv, trace_one,
    Fintype.card_fun, ZMod.card]
  simp

theorem trace_sigma_mul_bias (hv : v ≠ 0) (t : ℝ) : (sigma v * bias v t).trace = t := by
  rw [bias, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, sigma_mul_self,
    trace_smul, trace_add, trace_smul, trace_sigma_of_ne hv, trace_one,
    Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat, zero_add, smul_eq_mul, smul_eq_mul]
  field_simp

theorem bias_ne_uniform (hv : v ≠ 0) (ht : 0 < t) :
    bias v t ≠ ((2 : ℂ) ^ Fintype.card ι)⁻¹ • 1 := by
  intro he
  have h := trace_sigma_mul_bias hv t
  rw [he, Matrix.mul_smul, Matrix.mul_one, trace_smul, trace_sigma_of_ne hv, smul_zero] at h
  exact ht.ne (by exact_mod_cast h)

theorem purityExcess_bias (hv : v ≠ 0) (t : ℝ) : purityExcess (bias v t) = t ^ 2 := by
  have he : (bias v t * bias v t).trace =
      (((2 : ℝ) ^ Fintype.card ι)⁻¹ * (1 + t ^ 2) : ℝ) := by
    conv_lhs => enter [1, 1]; rw [bias]
    rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, trace_smul,
      trace_add, trace_smul, trace_bias hv, trace_sigma_mul_bias hv]
    push_cast
    simp only [smul_eq_mul, sq]
  rw [purityExcess, he, Complex.ofReal_re, Fintype.card_fun, ZMod.card, Nat.cast_pow,
    Nat.cast_ofNat, mul_inv_cancel_left₀ (by positivity)]
  ring

theorem entropyDeficit_bias_pos (hv : v ≠ 0) (ht : 0 < t) (ht' : t ≤ 1) :
    0 < entropyDeficit (bias v t) := by
  have h := ((bias_bounds v t ht.le).deficit (sub_nonneg.mpr ht')
    (bias_posSemidef v t ht.le ht').isHermitian (trace_bias hv t)).1
  rw [purityExcess_bias hv] at h
  exact (mul_pos (InformationTheory.klSlope_pos (by positivity)) (by positivity)).trans_le h

private theorem liftReduction_bias (v : Symp ι F2) (t : ℝ) (A : Finset ι) :
    ((2 : ℂ) ^ Aᶜ.card)⁻¹ • liftReduction A (bias v t) =
      if v.support ⊆ A then bias v t else ((2 : ℂ) ^ Fintype.card ι)⁻¹ • 1 := by
  have h (z : Symp ι F2) : liftReduction A (sigma z) =
      if z.support ⊆ A then (2 : ℂ) ^ Aᶜ.card • sigma z else 0 := by
    rw [liftReduction_pauli, GenPauli.support, toSymp_herm]
  have he : liftReduction A 1 = (2 : ℂ) ^ Aᶜ.card • 1 := by
    simpa only [sigma_zero, Symp.support_zero, empty_subset, ite_true] using h 0
  rw [bias, map_smul, map_add, he, map_smul, h, smul_comm, smul_add, smul_comm _ (t : ℂ)]
  split_ifs <;> simp

/-- All-or-nothing deficit of a single-Pauli bias on a marginal. -/
theorem entropyDeficit_reducedOn_bias (hv : v ≠ 0) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (A : Finset ι) :
    entropyDeficit (reducedOn (X := fun _ => F2) A (bias v t)) =
      if v.support ⊆ A then entropyDeficit (bias v t) else 0 := by
  rw [← entropyDeficit_liftReduction (bias_posSemidef v t ht ht') (trace_bias hv t),
    liftReduction_bias]
  split_ifs
  · rfl
  have he := traceEntropy_maxMixed (k := ι → F2)
  rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat, ← Complex.coe_smul,
    Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat] at he
  rw [entropyDeficit, he, Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat, sub_self]

end Pauli
