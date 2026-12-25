/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.HierarchyLevels
import FTQCLean.Codes.Quantum.MagicTwirl
import FTQCLean.FT.BravyiKitaevAngles

/-!
# The face state `|R⟩` implements a gate outside the Clifford hierarchy

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
L12105–12110 (Section 13.5.3), states without proof that a probabilistic procedure using Clifford
gates and Pauli measurements turns copies of the face state
`|R⟩ = cos β |0⟩ + e^{iπ/4} sin β |1⟩`, `cos 2β = 1/√3`, into a state that implements a unitary
non-Clifford gate by teleportation, and that this gate is not in the third level `𝒞₃` of the
Clifford hierarchy. The procedure is that of Bravyi and Kitaev, *Universal quantum computation
with ideal Clifford gates and noisy ancillas*, PRA 71 (2005) 022316, arXiv:quant-ph/0403025v2, §3,
where `|R⟩` is their `T`-type magic state `|T⟩` (`BravyiKitaevAngles.tKet`):

1. measure `Z ⊗ Z` on `|R⟩ ⊗ |R⟩`; the outcome `+1` occurs with probability `2/3`
   (`FaceStateConversion.conversion_prob`), otherwise discard and repeat;
2. apply `CNOT` from the first qubit to the second and then the Hadamard gate on the first qubit;
   the second qubit is left in `|0⟩` and the first one in `|A_{−π/6}⟩ = (|0⟩ + e^{−iπ/6}|1⟩)/√2`,
   up to a global phase (`FaceStateConversion.conversion`);
3. teleporting through `|A_{−π/6}⟩` (a `Z ⊗ Z` measurement and a `CNOT`) applies
   `Λ(e^{−iπ/6}) = diag(1, e^{−iπ/6})` or, with the other outcome, `Λ(e^{iπ/6})` up to a phase
   (`FaceStateConversion.teleportation`), each with probability `1/2` whatever the input
   (`FaceStateConversion.zz_teleportation_prob`); repeating gives the random walk of
   `FTQCLean/FT/BravyiKitaevRandomWalk.lean`.

`Λ(e^{iθ})` lies in the `k`-th level of the Clifford hierarchy exactly when `θ/2` is an integer
multiple of `π/2^k` (`FaceStateConversion.lambdaU_mem_hierarchy_iff`); since `π/12` is not,
`Λ(e^{∓iπ/6})` lies in no level of the hierarchy, in particular not in `𝒞₃`
(`FaceStateConversion.lambdaU_pi_div_six_notMem_hierarchy`).

The two-qubit register is `Fin 2 → F2` with product vectors `GateTeleportation.tensorVec`, as in
`FTQCLean/FT/AngleTeleportation.lean`; `FT.Magic.aState θ = |0⟩ + e^{iθ}|1⟩` is unnormalized.

## Main statements

* `FaceStateConversion.vecMulVec_tKet`: `|R⟩⟨R| = ½ (1 + (X + Y + Z)/√3)`, the face state of
  `MagicTwirl.projRPlus` (Gottesman, eq. (13.33)).
* `FaceStateConversion.conversion_prob`, `FaceStateConversion.conversion`: the conversion.
* `FaceStateConversion.teleportation`, `FaceStateConversion.zz_teleportation_prob`: the gate
  `Λ(e^{∓iπ/6})` it teleports, each outcome with probability `1/2`.
* `FaceStateConversion.lambdaU_pi_div_six_notMem_hierarchy`,
  `FaceStateConversion.lambdaU_neg_pi_div_six_notMem_hierarchy_three`: the gate is in no level of
  the Clifford hierarchy, in particular not in `𝒞₃`.
-/

open Matrix

namespace FaceStateConversion

open FT.Magic BravyiKitaevAngles

/-! ### The face state -/

/-- `cos 2β = 1/√3` (Gottesman L12105; Bravyi–Kitaev, arXiv:quant-ph/0403025v2, eq. `T-state`). -/
theorem cos_two_mul_beta : Real.cos (2 * beta) = (√3)⁻¹ := by
  rw [Real.cos_two_mul, cos_beta_sq]
  ring

private theorem beta_nonneg : 0 ≤ beta := by
  rw [beta]
  exact div_nonneg (Real.arccos_nonneg _) zero_le_two

private theorem beta_le : beta ≤ Real.pi / 2 := by
  rw [beta]
  exact div_le_div_of_nonneg_right (Real.arccos_le_pi _) zero_le_two

/-- `sin β cos β √2 √3 = 1`, from `sin²β cos²β = 1/6` and `0 ≤ β ≤ π/2`. -/
private theorem sin_mul_cos_beta : Real.sin beta * Real.cos beta * (√2 * √3) = 1 := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi beta_nonneg (beta_le.trans (by linarith
    [Real.pi_pos]))
  have hc := Real.cos_nonneg_of_mem_Icc ⟨by linarith [beta_nonneg, Real.pi_pos], beta_le⟩
  have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h3 : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h3' : (√3 : ℝ) ≠ 0 := by positivity
  have hsq : (Real.sin beta * Real.cos beta * (√2 * √3)) ^ 2 = 1 := by
    have : (Real.sin beta * Real.cos beta * (√2 * √3)) ^ 2 =
        Real.sin beta ^ 2 * Real.cos beta ^ 2 * (√2 * √2) * (√3 * √3) := by ring
    rw [this, sin_beta_sq, cos_beta_sq, h2, h3]
    field_simp
    linear_combination h3
  have hpos : 0 ≤ Real.sin beta * Real.cos beta * (√2 * √3) := by positivity
  nlinarith

/-- `|R⟩` is a unit vector. -/
theorem star_tKet_dotProduct : star tKet ⬝ᵥ tKet = 1 := by
  have he : star (Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) *
      Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal,
      Complex.conj_I, mul_neg, neg_add_cancel, Complex.exp_zero]
  have h := congrArg (fun x : ℝ ↦ (x : ℂ)) (Real.cos_sq_add_sin_sq beta)
  simp only [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one] at h
  simp only [dotProduct, MagicTwirl.sum_F2, Pi.star_apply, tKet, ite_true,
    show (1 : F2) ≠ 0 by decide, ite_false, Complex.star_def, map_mul, Complex.conj_ofReal]
  simp only [Complex.star_def] at he
  linear_combination (Real.sin beta : ℂ) ^ 2 * he + h

/-- **`|R⟩` is the face state** (Gottesman, eq. (13.33) and L12105; Bravyi–Kitaev,
arXiv:quant-ph/0403025v2, §1, the definition of `|T⟩⟨T| = ½ (I + (σ^x + σ^y + σ^z)/√3)`): the
projector onto `cos β |0⟩ + e^{iπ/4} sin β |1⟩` is `½ (1 + (X + Y + Z)/√3)`. -/
theorem vecMulVec_tKet : vecMulVec tKet (star tKet) = MagicTwirl.projRPlus := by
  have he : Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) =
      ((√2 : ℝ) : ℂ) / 2 * (1 + Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
      Real.sin_pi_div_four]
    push_cast
    ring
  have hc := congrArg (fun x : ℝ ↦ (x : ℂ)) cos_beta_sq
  have hs := congrArg (fun x : ℝ ↦ (x : ℂ)) sin_beta_sq
  have hx := congrArg (fun x : ℝ ↦ (x : ℂ)) sin_mul_cos_beta
  simp only [Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_inv, Complex.ofReal_ofNat, Complex.ofReal_mul] at hc hs hx
  have h3 : ((√3 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show (√3 : ℝ) ≠ 0 by positivity)
  have h2c : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hinv : ((√3 : ℝ) : ℂ)⁻¹ =
      ((√2 : ℝ) : ℂ) * (Real.sin beta : ℂ) * (Real.cos beta : ℂ) := by
    exact inv_eq_of_mul_eq_one_right (by linear_combination hx)
  ext a b
  simp only [vecMulVec_apply, Pi.star_apply, tKet, MagicTwirl.projRPlus, MagicTwirl.faceState,
    MagicTwirl.invSqrt3, MagicTwirl.sigmaSum, MagicTwirl.sigmaX, MagicTwirl.sigmaY,
    MagicTwirl.sigmaZ, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    MagicTwirl.xzMat_apply, smul_eq_mul]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp only [ite_true, show (1 : F2) ≠ 0 by decide, show (0 : F2) ≠ 1 by decide, ite_false,
      show (0 : F2) + 1 = 1 from rfl, show (1 : F2) + 1 = 0 from rfl, zero_add, add_zero,
      show (1 : F2).val = 1 from rfl, ZMod.val_zero, mul_zero, mul_one, pow_zero, pow_one,
      star_mul', Complex.star_def, Complex.conj_ofReal, he, map_div₀, map_add, map_one,
      Complex.conj_I, map_ofNat]
  · linear_combination hc
  · rw [hinv]; ring
  · rw [hinv]; ring
  · linear_combination hs + ((Real.sin beta : ℂ) ^ 2 / 2) * h2c -
      (((√2 : ℝ) : ℂ) ^ 2 * (Real.sin beta : ℂ) ^ 2 / 4) * Complex.I_sq

/-! ### The conversion -/

/-- The state `cos²β |0⟩ + i sin²β |1⟩`, proportional to `cos γ |0⟩ + i sin γ |1⟩`, `γ = π/12`
(Bravyi–Kitaev, arXiv:quant-ph/0403025v2, §3). -/
noncomputable def gammaKet : F2 → ℂ := fun a ↦ if a = 0 then ((Real.cos beta ^ 2 : ℝ) : ℂ)
  else Complex.I * ((Real.sin beta ^ 2 : ℝ) : ℂ)

private theorem exp_pi_div_four_sq :
    Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) ^ 2 = Complex.I := by
  rw [← Complex.exp_natCast_mul, show ((2 : ℕ) : ℂ) * (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) =
    (Real.pi / 2 : ℂ) * Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I]

private theorem sum_fin_two_arrow (f : (Fin 2 → F2) → ℂ) :
    ∑ t, f t = ∑ a : F2, ∑ b : F2, f ![a, b] := by
  rw [← (finTwoArrowEquiv F2).symm.sum_comp, Fintype.sum_prod_type]
  simp

/-- A matrix on the first qubit of two acts on the first factor of a product vector. -/
theorem onSite_zero_mulVec_tensorVec (K : Matrix F2 F2 ℂ) (φ χ : F2 → ℂ) :
    Qubit.onSite (0 : Fin 2) K *ᵥ GateTeleportation.tensorVec φ χ =
      GateTeleportation.tensorVec (K *ᵥ φ) χ := by
  funext s
  simp only [mulVec, dotProduct, Qubit.onSite_apply, GateTeleportation.tensorVec]
  rw [sum_fin_two_arrow]
  simp only [Fin.forall_fin_two, ne_eq, not_true_eq_false, IsEmpty.forall_iff, true_and,
    Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, not_false_eq_true, forall_const,
    Matrix.cons_val_zero, Matrix.cons_val_one, ite_mul, zero_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  ring

theorem tensorVec_smul_left (c : ℂ) (φ χ : F2 → ℂ) :
    GateTeleportation.tensorVec (c • φ) χ = c • GateTeleportation.tensorVec φ χ := by
  funext s
  simp [GateTeleportation.tensorVec, mul_assoc]

/-- **Measuring `Z ⊗ Z` on `|R⟩ ⊗ |R⟩` and applying `CNOT`** (Bravyi–Kitaev,
arXiv:quant-ph/0403025v2, §3): with outcome `+1` the state becomes
`(cos²β |0⟩ + i sin²β |1⟩) ⊗ |0⟩`. -/
theorem cnot_measProj_tKet :
    Clifford.cnot 0 1 *ᵥ (Pauli.measProj (Pauli.ofZ 1) 0 *ᵥ
        GateTeleportation.tensorVec tKet tKet) =
      GateTeleportation.tensorVec gammaKet GateTeleportation.ketZero := by
  funext s
  rw [GateTeleportation.cnot_mulVec_apply (by decide), measProj_ofZ_mulVec]
  simp only [GateTeleportation.tensorVec, Function.update_self,
    Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide), dotProduct, Fin.sum_univ_two,
    Pi.one_apply, one_mul, GateTeleportation.ketZero, Pi.single_apply, tKet, gammaKet]
  generalize s 0 = x
  generalize s 1 = y
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;> rcases F2.eq_zero_or_eq_one y with rfl | rfl <;>
    simp only [zero_add, add_zero, show (1 : F2) + 1 = 0 from rfl, ite_true,
      show (1 : F2) ≠ 0 from by decide, ite_false, mul_one,
      mul_zero, Complex.ofReal_pow] <;>
    first
    | ring1
    | linear_combination (Real.sin beta : ℂ) ^ 2 * exp_pi_div_four_sq

/-- **The outcome `+1` of the `Z ⊗ Z` measurement on `|R⟩ ⊗ |R⟩` has probability `2/3`**
(Gottesman L12105–12110; Bravyi–Kitaev, arXiv:quant-ph/0403025v2, §3:
`p₊ = cos⁴β + sin⁴β = 2/3`). -/
theorem conversion_prob :
    star (Pauli.measProj (Pauli.ofZ 1) 0 *ᵥ GateTeleportation.tensorVec tKet tKet) ⬝ᵥ
      (Pauli.measProj (Pauli.ofZ 1) 0 *ᵥ GateTeleportation.tensorVec tKet tKet) = 2 / 3 := by
  rw [← zzPlus_tKet_prob, dotProduct, dotProduct, sum_fin_two_arrow, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have h : (Pauli.measProj (Pauli.ofZ 1) 0 *ᵥ GateTeleportation.tensorVec tKet tKet) ![a, b] =
      zzPlus (OperatorQEC.tensorVec tKet tKet) (a, b) := by
    rw [measProj_ofZ_mulVec]
    simp only [dotProduct, Fin.sum_univ_two, Pi.one_apply, one_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, zzPlus, GateTeleportation.tensorVec, OperatorQEC.tensorVec]
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
      simp [show (1 : F2) + 1 = 0 from rfl, show (1 : F2) ≠ 0 by decide]
  rw [Pi.star_apply, Pi.star_apply, h]

/-- **The conversion of `|R⟩ ⊗ |R⟩` into a resource state** (Gottesman L12105–12110;
Bravyi–Kitaev, arXiv:quant-ph/0403025v2, §3): measuring `Z ⊗ Z` with outcome `+1`, applying
`CNOT` and the Hadamard gate on the first qubit gives `|A_{−π/6}⟩ ⊗ |0⟩` times
`√(2/3) e^{iπ/12}`, where `|A_θ⟩ = (|0⟩ + e^{iθ}|1⟩)/√2`; the factor `√(2/3)` is the amplitude
of the outcome (`FaceStateConversion.conversion_prob`) and `e^{iπ/12}` a global phase. -/
theorem conversion :
    Clifford.hadamard 0 *ᵥ (Clifford.cnot 0 1 *ᵥ (Pauli.measProj (Pauli.ofZ 1) 0 *ᵥ
        GateTeleportation.tensorVec tKet tKet)) =
      ((√(2 / 3) : ℝ) * Complex.exp (((Real.pi / 12 : ℝ) : ℂ) * Complex.I)) •
        GateTeleportation.tensorVec (((√2 : ℝ) : ℂ)⁻¹ • aState (-(Real.pi / 6)))
          GateTeleportation.ketZero := by
  rw [cnot_measProj_tKet, Clifford.hadamard, onSite_zero_mulVec_tensorVec,
    show Qubit.hadamard *ᵥ gammaKet = _ from hadamard_gammaKet, tensorVec_smul_left,
    tensorVec_smul_left, smul_smul]

/-- **Teleportation through `|A_{−π/6}⟩`** (Gottesman L12105–12110; Bravyi–Kitaev,
arXiv:quant-ph/0403025v2, §3): measuring `Z ⊗ Z` on `|ψ⟩ ⊗ |A_{−π/6}⟩` and applying `CNOT`
leaves `Λ(e^{−iπ/6})|ψ⟩ ⊗ |0⟩` (outcome `+1`) or `e^{−iπ/6} Λ(e^{iπ/6})|ψ⟩ ⊗ |1⟩`
(outcome `−1`), where `Λ(e^{iθ}) = diag(1, e^{iθ})` is `FT.Magic.phaseRot θ`. -/
theorem teleportation (ψ : F2 → ℂ) :
    Clifford.cnot 0 1 *ᵥ (Pauli.measProj (Pauli.ofZ 1) 0 *ᵥ
        GateTeleportation.tensorVec ψ (aState (-(Real.pi / 6)))) =
      GateTeleportation.tensorVec (phaseRot (-(Real.pi / 6)) *ᵥ ψ) GateTeleportation.ketZero ∧
    Clifford.cnot 0 1 *ᵥ (Pauli.measProj (Pauli.ofZ 1) 1 *ᵥ
        GateTeleportation.tensorVec ψ (aState (-(Real.pi / 6)))) =
      Complex.exp ((-(Real.pi / 6) : ℝ) * Complex.I) •
        GateTeleportation.tensorVec (phaseRot (Real.pi / 6) *ᵥ ψ) GateTeleportation.ketOne := by
  refine ⟨zz_teleportation_zero _ ψ, ?_⟩
  have h := zz_teleportation_one (-(Real.pi / 6)) ψ
  rwa [neg_neg] at h

/-- **Each outcome of the `Z ⊗ Z` teleportation has probability `1/2`** (Bravyi–Kitaev,
arXiv:quant-ph/0403025v2, §3, "with probability 1/2"): for a unit vector `|ψ⟩` and the
normalized resource `|A_θ⟩ = (|0⟩ + e^{iθ}|1⟩)/√2`, both outcomes `b` of the measurement of
`Z ⊗ Z` on `|ψ⟩ ⊗ |A_θ⟩` occur with probability `1/2`, whatever `|ψ⟩` is. Repeated gadgets
therefore produce independent fair outcomes, the uniform law on outcome sequences used in
`FTQCLean/FT/BravyiKitaevRandomWalk.lean`. -/
theorem zz_teleportation_prob (θ : ℝ) {ψ : F2 → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) (b : F2) :
    star (Pauli.measProj (Pauli.ofZ 1) b *ᵥ
        GateTeleportation.tensorVec ψ (((√2 : ℝ) : ℂ)⁻¹ • aState θ)) ⬝ᵥ
      (Pauli.measProj (Pauli.ofZ 1) b *ᵥ
        GateTeleportation.tensorVec ψ (((√2 : ℝ) : ℂ)⁻¹ • aState θ)) = 1 / 2 := by
  have he : star (Complex.exp (θ * Complex.I)) * Complex.exp (θ * Complex.I) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal,
      Complex.conj_I, mul_neg, neg_add_cancel, Complex.exp_zero]
  have hr : star (((√2 : ℝ) : ℂ)⁻¹) * ((√2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num)]
    push_cast
    ring
  rw [dotProduct, MagicTwirl.sum_F2] at hψ
  rw [measProj_ofZ_mulVec, dotProduct, sum_fin_two_arrow]
  simp only [MagicTwirl.sum_F2, dotProduct, Fin.sum_univ_two, Pi.one_apply, one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, GateTeleportation.tensorVec, Pi.smul_apply,
    smul_eq_mul, aState, Pi.star_apply]
  generalize Complex.exp (θ * Complex.I) = e at he ⊢
  generalize ((√2 : ℝ) : ℂ)⁻¹ = r at hr ⊢
  rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp only [show (1 : F2) + 1 = 0 from rfl, zero_add, add_zero, ite_true, ite_false,
      show (1 : F2) ≠ 0 by decide, show (0 : F2) ≠ 1 by decide, star_zero, mul_zero,
      show (1 : F2).val = 1 from rfl, ZMod.val_zero, pow_zero, pow_one, mul_one, star_mul']
  · linear_combination (1 / 2 : ℂ) * hψ + (star (ψ 0) * ψ 0 + star (ψ 1) * ψ 1) * hr +
      star (ψ 1) * ψ 1 * star r * r * he
  · linear_combination (1 / 2 : ℂ) * hψ + (star (ψ 0) * ψ 0 + star (ψ 1) * ψ 1) * hr +
      star (ψ 0) * ψ 0 * star r * r * he

/-! ### The gate is outside the Clifford hierarchy -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The global phase `e^{ix}` as a unitary. -/
noncomputable def phaseU (x : ℝ) : Matrix.unitaryGroup (ι → F2) ℂ :=
  ⟨Complex.exp (x * Complex.I) • 1, by
    rw [Matrix.mem_unitaryGroup_iff, star_smul, star_one, smul_mul_smul_comm, Matrix.one_mul,
      Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal,
      Complex.conj_I, mul_neg, add_neg_cancel, Complex.exp_zero, one_smul]⟩

theorem phaseU_mem_hierarchy_zero (x : ℝ) : (phaseU x : Matrix.unitaryGroup (ι → F2) ℂ) ∈
    Clifford.hierarchy ι 0 :=
  ⟨_, rfl⟩

/-- The gate `Λ(e^{iθ}) = diag(1, e^{iθ})` on the qubit `j`, as the unitary
`e^{iθ/2} R_{θ/2}` (Bravyi–Kitaev, arXiv:quant-ph/0403025v2, §3). -/
noncomputable def lambdaU (θ : ℝ) (j : ι) : Matrix.unitaryGroup (ι → F2) ℂ :=
  phaseU (θ / 2) * Clifford.rotU (θ / 2) j

/-- `lambdaU θ j` is `Λ(e^{iθ}) = FT.Magic.phaseRot θ` on the qubit `j`. -/
theorem coe_lambdaU (θ : ℝ) (j : ι) :
    (lambdaU θ j : Matrix (ι → F2) (ι → F2) ℂ) = Qubit.onSite j (phaseRot θ) := by
  rw [phaseRot_eq_rot]
  change (Complex.exp ((θ / 2 : ℝ) * Complex.I) • (1 : Matrix (ι → F2) (ι → F2) ℂ)) *
      Clifford.rot (θ / 2) j = _
  rw [Matrix.smul_mul, Matrix.one_mul, Clifford.rot]
  ext t s
  rw [Matrix.smul_apply, Qubit.onSite_apply, Qubit.onSite_apply, Matrix.smul_apply, smul_eq_mul,
    smul_eq_mul]
  split_ifs <;> simp

/-- **`Λ(e^{iθ})` lies in the `k`-th level of the Clifford hierarchy exactly when `θ/2` is an
integer multiple of `π/2^k`** (from `Clifford.rot_mem_hierarchy_iff`, since `Λ(e^{iθ})` is
`R_{θ/2}` up to a global phase). -/
theorem lambdaU_mem_hierarchy_iff (k : ℕ) (θ : ℝ) (j : ι) :
    lambdaU θ j ∈ Clifford.hierarchy ι k ↔ ∃ m : ℤ, θ / 2 = m * Real.pi / 2 ^ k := by
  rw [← Clifford.rot_mem_hierarchy_iff k (θ / 2) j]
  constructor
  · intro h
    have := Clifford.mul_mem_hierarchy_of_mem_zero_left
      (Clifford.inv_mem_hierarchy_zero (phaseU_mem_hierarchy_zero (θ / 2))) h
    rwa [lambdaU, inv_mul_cancel_left] at this
  · exact Clifford.mul_mem_hierarchy_of_mem_zero_left (phaseU_mem_hierarchy_zero (θ / 2))

/-- `π/12` is not an integer multiple of `π/2^k`: `2^k = 12 m` is impossible modulo `3`. -/
theorem pi_div_twelve_ne (k : ℕ) (m : ℤ) : Real.pi / 12 ≠ m * Real.pi / 2 ^ k := by
  intro h
  field_simp at h
  have h2 : (2 : ℤ) ^ k = 12 * m := by exact_mod_cast h
  have h3 := congrArg (fun z : ℤ ↦ (z : ZMod 3)) h2
  simp only [Int.cast_pow, Int.cast_ofNat, Int.cast_mul,
    show (12 : ZMod 3) = 0 by decide, zero_mul] at h3
  exact absurd (eq_zero_of_pow_eq_zero h3) (by decide)

/-- **The gate teleported by the face state is in no level of the Clifford hierarchy**
(Gottesman L12105–12110): `Λ(e^{±iπ/6})` is not in `𝒞_k` for any `k`, since `±π/12` is not an
integer multiple of `π/2^k`. -/
theorem lambdaU_pi_div_six_notMem_hierarchy (j : ι) (k : ℕ) :
    lambdaU (-(Real.pi / 6)) j ∉ Clifford.hierarchy ι k ∧
      lambdaU (Real.pi / 6) j ∉ Clifford.hierarchy ι k := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨m, hm⟩ := (lambdaU_mem_hierarchy_iff k _ j).1 h
    refine pi_div_twelve_ne k (-m) ?_
    rw [Int.cast_neg]
    linear_combination -hm
  · obtain ⟨m, hm⟩ := (lambdaU_mem_hierarchy_iff k _ j).1 h
    refine pi_div_twelve_ne k m ?_
    linear_combination hm

/-- **The gate teleported by the face state is a unitary outside `𝒞₃`** (Gottesman
L12105–12110): `Λ(e^{−iπ/6})`, the gate of `FaceStateConversion.teleportation` for the outcome
`+1`, is neither in the Clifford group `𝒞₂` nor in the third level `𝒞₃`. -/
theorem lambdaU_neg_pi_div_six_notMem_hierarchy_three (j : ι) :
    lambdaU (-(Real.pi / 6)) j ∉ Clifford.hierarchy ι 2 ∧
      lambdaU (-(Real.pi / 6)) j ∉ Clifford.hierarchy ι 3 :=
  ⟨(lambdaU_pi_div_six_notMem_hierarchy j 2).1, (lambdaU_pi_div_six_notMem_hierarchy j 3).1⟩

end FaceStateConversion
