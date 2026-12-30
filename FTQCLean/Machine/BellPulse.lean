/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.BellLayout
import FTQCLean.Machine.RydbergPreparation
import FTQCLean.Quantum.EntanglementDistillation
import FTQCLean.Quantum.Channel.ErrorModels

/-!
# A maximally entangled source in one matching pulse

Apply local Hadamards to the all-zero array, a single global CZ
on isolated data–controller pairs, and inverse Hadamards on the
controller. The computational column is exactly the Bell vector
of the two blocks. The resource count here is only for creating
the source and does not include any joint controller measurement.
-/

open Finset Matrix BellPair
open scoped ComplexOrder MatrixOrder Kronecker

namespace AtomArray

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private noncomputable def controllerH (ι : Type) : ι ⊕ ι → Matrix F2 F2 ℂ :=
  Sum.elim (fun _ => 1) (fun _ => Qubit.hadamardᴴ)

/-- Source unitary, including the initial and final local rotations. -/
noncomputable def bellPulse (cfg : RydbergConfig (ι ⊕ ι)) :
    Matrix (ι ⊕ ι → F2) (ι ⊕ ι → F2) ℂ :=
  FT.transversal1 (controllerH ι) * (cfg.toMatrix * Clifford.transversalH (ι ⊕ ι))

theorem preparation_bellPulse (cfg : RydbergConfig (ι ⊕ ι)) :
    Preparation 1 (bellPulse cfg) := by
  have hu : Qubit.hadamard ∈ unitaryGroup F2 ℂ :=
    mem_unitaryGroup_iff.mpr qubit_hadamard_mul_conjTranspose
  have h₀ : Preparation 0 (Clifford.transversalH (ι ⊕ ι)) := by
    simpa only [FT.transversal1, Clifford.transversalH, Matrix.mul_one] using
      (Preparation.init (ι := ι ⊕ ι)).localLayer (W := fun _ => Qubit.hadamard) (fun _ => hu)
  refine (h₀.pulse cfg).localLayer ?_
  rintro (i | i)
  · exact one_mem _
  · exact Unitary.star_mem hu

private theorem amplitude :
    amp (ι → F2) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card ι := by
  have h : Real.sqrt ((2 : ℝ) ^ Fintype.card ι) = Real.sqrt 2 ^ Fintype.card ι := by
    apply (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).mpr
    rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]
  rw [amp, Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat, Real.sqrt_inv, h]
  push_cast
  rw [inv_pow]

private theorem controllerH_entry (x y u v : ι → F2) :
    FT.transversal1 (controllerH ι) (Sum.elim x y) (Sum.elim u v) =
      (1 : Matrix (ι → F2) (ι → F2) ℂ) x u * (Clifford.transversalH ι)ᴴ y v := by
  have hI : (1 : Matrix (ι → F2) (ι → F2) ℂ) =
      piKron (fun _ : ι => (1 : Matrix F2 F2 ℂ)) := piKron_one.symm
  rw [FT.transversal1, piKron_apply, Fintype.prod_sum_type, hI, Clifford.transversalH,
    piKron_conjTranspose, piKron_apply, piKron_apply]
  rfl

private theorem after_pulse {cfg : RydbergConfig (ι ⊕ ι)} (hc : cfg.pairs = alignedPairs ι)
    (x y : ι → F2) :
    (cfg.toMatrix * Clifford.transversalH (ι ⊕ ι)) (Sum.elim x y) 0 =
      Clifford.transversalH ι y x * amp (ι → F2) := by
  rw [cfg.toMatrix_eq_diagonal, diagonal_mul, hc, alignedPairs,
    prod_image (alignedPair_injective.injOn), Clifford.transversalH, piKron_apply,
    Fintype.prod_sum_type, Clifford.transversalH, piKron_apply, amplitude]
  simp only [czPhase_mk, Sum.elim_inl, Sum.elim_inr, Qubit.hadamard, Pi.zero_apply,
    ZMod.val_zero, mul_zero, pow_zero, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    mul_one, prod_const, card_univ, prod_mul_distrib]
  simp only [mul_comm (x _).val]
  ring

/-- **Exact Bell amplitude after one matching CZ pulse.**
The `inl` sites are the retained data. The `inr` sites go to the
controller. No untracked global phase occurs. -/
theorem bellPulse_apply {cfg : RydbergConfig (ι ⊕ ι)} (hc : cfg.pairs = alignedPairs ι)
    (x y : ι → F2) :
    bellPulse cfg (Sum.elim x y) 0 = phiPlus (ι → F2) (x, y) := by
  have hu : (Clifford.transversalH ι)ᴴ * Clifford.transversalH ι = 1 :=
    Clifford.transversalH_mem_unitaryGroup.1
  rw [bellPulse, Matrix.mul_apply, ← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow ι ι F2).symm,
    Fintype.sum_prod_type]
  change ∑ u, ∑ v, FT.transversal1 (controllerH ι) (Sum.elim x y) (Sum.elim u v) *
    (cfg.toMatrix * Clifford.transversalH (ι ⊕ ι)) (Sum.elim u v) 0 = _
  simp only [controllerH_entry, after_pulse hc, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    ← ite_sum_zero, sum_ite_eq, mem_univ, ite_true]
  simp only [← mul_assoc, ← sum_mul, ← Matrix.mul_apply, hu, Matrix.one_apply, phiPlus,
    ite_mul, one_mul, zero_mul, eq_comm]

end AtomArray
