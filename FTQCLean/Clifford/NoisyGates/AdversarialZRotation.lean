/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.NoisyGates.DepolarizingThreshold
import FTQCLean.Quantum.Register.MatrixIdentities

/-!
# Exact adversarial and depolarizing Clifford-mixture thresholds for all `Z`-rotations

`FTQCLean.Clifford.NoisyGates.DepolarizingThreshold` determines the exact worst-case
depolarizing threshold `θ̂ = (6 - 2√2)/7`, the exact depolarizing threshold of `rzGate θ` on
`θ ∈ [0, π/4]`, and the exact adversarial noise threshold `p_T = (2 - √2)/4` of the `T` (`π/8`)
gate `rzGate (π/4)`.

This file gives the **exact closed-form adversarial and depolarizing noise thresholds for every
single-qubit `Z`-rotation `rzGate θ` (`θ : ℝ`)**, extending Reichardt (arXiv:quant-ph/0608085)
and Buhrman–Cleve–Laurent–Linden–Schrijver–Unger (arXiv:quant-ph/0604141v2, Section 5):

* **Clifford invariance of `pU` and `pDep`**: left- and right-multiplication by any one-qubit
  Clifford unitary leaves `admissible`, `pU`, `depolAdmissible`, and `pDep` invariant
  (`pU_clifford_left`, `pU_clifford_right`, `pDep_clifford_left`, `pDep_clifford_right`).
* **Group law and quarter-turn periodicity**: `rzGate (θ₁ + θ₂) = rzGate θ₁ * rzGate θ₂`,
  `rzGate (π/2) ∈ Clifford (Fin 1)` (the phase gate `S`), and `σX * rzGate θ * σX = rzGate (-θ)`,
  giving `pU (rzGate (θ + π/2)) = pU (rzGate θ)`, `pU (rzGate (-θ)) = pU (rzGate θ)`, and the
  exact same symmetries for `pDep`.
* **Exact adversarial noise threshold for every `θ ∈ [0, π/2]`**:
  `Clifford.WorstCaseNoise.pU_rzGate_eq` and `Clifford.WorstCaseNoise.pU_rzGate_eq_sin`:
  $$p_U(\mathrm{rzGate}\,\theta)
    = 1 - \frac{\cos^2(\pi / 8)}{\cos^2(\pi / 8 - \theta / 2)}
    = \frac{\sin(\theta / 2)\,\sin(\pi / 4 - \theta / 2)}{\cos^2(\pi / 8 - \theta / 2)}.$$
  The lower bound evaluates the Choi functional against the `T` gate `rzGate (π/4)` (bounded by
  `2 + √2 = 4 cos²(π/8)` on every Clifford unitary); the upper bound is attained by a 2-Clifford
  mixture of `I` and `S` with weights `μ₁ = √2 (cos(π/8)/cos(π/8 - θ/2)) sin(θ/2)` and
  `μ₀ = 1 - μ₁`.
* **Strict separation from the worst-case adversarial threshold `θ̃`**:
  `Clifford.WorstCaseNoise.pU_rzGate_le_pU_T`, `Clifford.WorstCaseNoise.sSup_pU_rzGate_eq`, and
  `Clifford.WorstCaseNoise.pU_rzGate_lt_thetaTilde`: for **every** `θ : ℝ`,
  `pU (rzGate θ) ≤ (2 - √2)/4 ≈ 14.64% < (5 - 2√2)/8 = θ̃ ≈ 27.14%`, with supremum attained at
  the `T` gate `θ = π/4`. Thus, unlike depolarizing noise (where `T` attains `θ̂`), no
  `Z`-rotation comes close to the worst-case adversarial noise threshold `θ̃`.
* **Exact depolarizing threshold on `[0, π/2]` and all `θ : ℝ`**:
  `Clifford.WorstCaseNoise.pDep_rzGate_eq_halfPi` extends `pDep_rzGate_eq` from `[0, π/4]` to
  all `θ ∈ [0, π/2]` via `S`-symmetry (`π/2 - θ`).
-/

open Matrix

namespace Clifford

namespace WorstCaseNoise

open Pauli

/-! ### Clifford invariance of `admissible`, `pU`, `depolAdmissible`, and `pDep` -/

private theorem Matrix.mul_conjTranspose_of_mem_unitaryGroup {U : Q1}
    (hU : U ∈ Matrix.unitaryGroup (Fin 1 → F2) ℂ) : U * Uᴴ = 1 := by
  rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.1 hU

private theorem Matrix.conjTranspose_mul_of_mem_unitaryGroup {U : Q1}
    (hU : U ∈ Matrix.unitaryGroup (Fin 1 → F2) ℂ) : Uᴴ * U = 1 := by
  rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.1 hU

private theorem isCliffordMixture_comp_left {C : Matrix.unitaryGroup (Fin 1 → F2) ℂ}
    (hC : C ∈ Clifford (Fin 1)) {Ψ : Q1 → Q1} (hΨ : IsCliffordMixture Ψ) :
    IsCliffordMixture (fun ρ => (C : Q1) * Ψ ρ * (C : Q1)ᴴ) := by
  obtain ⟨r, q, V, hV, hq, hs, heq⟩ := hΨ
  refine ⟨r, q, fun j => C * V j, fun j => Subgroup.mul_mem _ hC (hV j), hq, hs, fun ρ => ?_⟩
  dsimp only
  rw [heq ρ, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp only [Submonoid.coe_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem isCliffordMixture_comp_right {C : Matrix.unitaryGroup (Fin 1 → F2) ℂ}
    (hC : C ∈ Clifford (Fin 1)) {Ψ : Q1 → Q1} (hΨ : IsCliffordMixture Ψ) :
    IsCliffordMixture (fun ρ => Ψ ((C : Q1) * ρ * (C : Q1)ᴴ)) := by
  obtain ⟨r, q, V, hV, hq, hs, heq⟩ := hΨ
  refine ⟨r, q, fun j => V j * C, fun j => Subgroup.mul_mem _ (hV j) hC, hq, hs, fun ρ => ?_⟩
  dsimp only
  rw [heq _]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  simp only [Submonoid.coe_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem isCPTP_comp_left {C : Matrix.unitaryGroup (Fin 1 → F2) ℂ} {E : Q1 → Q1}
    (hE : IsCPTP E) : IsCPTP (fun ρ => (C : Q1) * E ρ * (C : Q1)ᴴ) := by
  refine ⟨?_, fun ρ => ?_⟩
  · have h := hE.1.conj_comp (C : Q1) (1 : Q1)
    simpa [conjTranspose_one, Matrix.one_mul, Matrix.mul_one] using h
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      Matrix.conjTranspose_mul_of_mem_unitaryGroup C.property,
      Matrix.one_mul, hE.2 ρ]

private theorem isCPTP_comp_right {C : Matrix.unitaryGroup (Fin 1 → F2) ℂ} {E : Q1 → Q1}
    (hE : IsCPTP E) : IsCPTP (fun ρ => E ((C : Q1) * ρ * (C : Q1)ᴴ)) := by
  refine ⟨?_, fun ρ => ?_⟩
  · have h := hE.1.conj_comp (1 : Q1) (C : Q1)
    simpa [conjTranspose_one, Matrix.one_mul, Matrix.mul_one] using h
  · rw [hE.2 _, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      Matrix.conjTranspose_mul_of_mem_unitaryGroup C.property,
      Matrix.one_mul]

/-- Left-multiplication by a Clifford unitary preserves `admissible`. -/
theorem admissible_clifford_left {C : Matrix.unitaryGroup (Fin 1 → F2) ℂ}
    (hC : C ∈ Clifford (Fin 1)) (U : Q1) : admissible ((C : Q1) * U) = admissible U := by
  have hsub : ∀ {D : Matrix.unitaryGroup (Fin 1 → F2) ℂ}, D ∈ Clifford (Fin 1) →
      ∀ W : Q1, admissible W ⊆ admissible ((D : Q1) * W) :=
    fun {D} hD W p ⟨hp0, hp1, E, hE, hm⟩ => by
    refine ⟨hp0, hp1, fun ρ => (D : Q1) * E ρ * (D : Q1)ᴴ, isCPTP_comp_left hE, ?_⟩
    have hmix := isCliffordMixture_comp_left hD hm
    convert hmix using 1
    funext ρ
    simp only [noisy, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.conjTranspose_mul, Matrix.mul_assoc]
  refine Set.Subset.antisymm ?_ (hsub hC U)
  have hinv := hsub (Subgroup.inv_mem _ hC) ((C : Q1) * U)
  have hCU : ((C⁻¹ : Matrix.unitaryGroup (Fin 1 → F2) ℂ) : Q1) * ((C : Q1) * U) = U := by
    rw [← Matrix.mul_assoc, ← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one,
      Matrix.one_mul]
  rwa [hCU] at hinv

/-- Right-multiplication by a Clifford unitary preserves `admissible`. -/
theorem admissible_clifford_right {C : Matrix.unitaryGroup (Fin 1 → F2) ℂ}
    (hC : C ∈ Clifford (Fin 1)) (U : Q1) : admissible (U * (C : Q1)) = admissible U := by
  have hsub : ∀ {D : Matrix.unitaryGroup (Fin 1 → F2) ℂ}, D ∈ Clifford (Fin 1) →
      ∀ W : Q1, admissible W ⊆ admissible (W * (D : Q1)) :=
    fun {D} hD W p ⟨hp0, hp1, E, hE, hm⟩ => by
    refine ⟨hp0, hp1, fun ρ => E ((D : Q1) * ρ * (D : Q1)ᴴ), isCPTP_comp_right hE, ?_⟩
    have hmix := isCliffordMixture_comp_right hD hm
    convert hmix using 1
    funext ρ
    simp only [noisy, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  refine Set.Subset.antisymm ?_ (hsub hC U)
  have hinv := hsub (Subgroup.inv_mem _ hC) (U * (C : Q1))
  have hUC : U * (C : Q1) * ((C⁻¹ : Matrix.unitaryGroup (Fin 1 → F2) ℂ) : Q1) = U := by
    rw [Matrix.mul_assoc, ← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one,
      Matrix.mul_one]
  rwa [hUC] at hinv

/-- Left-multiplication by a Clifford unitary preserves the adversarial noise threshold `pU`. -/
theorem pU_clifford_left {C : Matrix.unitaryGroup (Fin 1 → F2) ℂ}
    (hC : C ∈ Clifford (Fin 1)) (U : Q1) : pU ((C : Q1) * U) = pU U := by
  rw [pU, pU, admissible_clifford_left hC]

/-- Right-multiplication by a Clifford unitary preserves the adversarial noise threshold `pU`. -/
theorem pU_clifford_right {C : Matrix.unitaryGroup (Fin 1 → F2) ℂ}
    (hC : C ∈ Clifford (Fin 1)) (U : Q1) : pU (U * (C : Q1)) = pU U := by
  rw [pU, pU, admissible_clifford_right hC]

/-- Left-multiplication by a Clifford unitary preserves `depolAdmissible`. -/
theorem depolAdmissible_clifford_left {C : Matrix.unitaryGroup (Fin 1 → F2) ℂ}
    (hC : C ∈ Clifford (Fin 1)) (U : Q1) :
    depolAdmissible ((C : Q1) * U) = depolAdmissible U := by
  have hsub : ∀ {D : Matrix.unitaryGroup (Fin 1 → F2) ℂ}, D ∈ Clifford (Fin 1) →
      ∀ W : Q1, depolAdmissible W ⊆ depolAdmissible ((D : Q1) * W) :=
    fun {D} hD W p ⟨hp0, hp1, hm⟩ => by
      refine ⟨hp0, hp1, ?_⟩
      have hmix := isCliffordMixture_comp_left hD hm
      convert hmix using 1
      funext ρ
      simp only [depolNoisy, depolOp, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.conjTranspose_mul, Matrix.mul_one, Matrix.mul_assoc]
      rw [Matrix.mul_conjTranspose_of_mem_unitaryGroup D.property]
  refine Set.Subset.antisymm ?_ (hsub hC U)
  have hinv := hsub (Subgroup.inv_mem _ hC) ((C : Q1) * U)
  have hCU : ((C⁻¹ : Matrix.unitaryGroup (Fin 1 → F2) ℂ) : Q1) * ((C : Q1) * U) = U := by
    rw [← Matrix.mul_assoc, ← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one,
      Matrix.one_mul]
  rwa [hCU] at hinv

/-- Right-multiplication by a Clifford unitary preserves `depolAdmissible`. -/
theorem depolAdmissible_clifford_right {C : Matrix.unitaryGroup (Fin 1 → F2) ℂ}
    (hC : C ∈ Clifford (Fin 1)) (U : Q1) :
    depolAdmissible (U * (C : Q1)) = depolAdmissible U := by
  have hsub : ∀ {D : Matrix.unitaryGroup (Fin 1 → F2) ℂ}, D ∈ Clifford (Fin 1) →
      ∀ W : Q1, depolAdmissible W ⊆ depolAdmissible (W * (D : Q1)) :=
    fun {D} hD W p ⟨hp0, hp1, hm⟩ => by
      refine ⟨hp0, hp1, ?_⟩
      have hmix := isCliffordMixture_comp_right hD hm
      convert hmix using 1
      funext ρ
      simp only [depolNoisy]
      rw [depolOp_conj_unitary D.property]
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  refine Set.Subset.antisymm ?_ (hsub hC U)
  have hinv := hsub (Subgroup.inv_mem _ hC) (U * (C : Q1))
  have hUC : U * (C : Q1) * ((C⁻¹ : Matrix.unitaryGroup (Fin 1 → F2) ℂ) : Q1) = U := by
    rw [Matrix.mul_assoc, ← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one,
      Matrix.mul_one]
  rwa [hUC] at hinv

theorem pDep_clifford_left {C : Matrix.unitaryGroup (Fin 1 → F2) ℂ}
    (hC : C ∈ Clifford (Fin 1)) (U : Q1) : pDep ((C : Q1) * U) = pDep U := by
  rw [pDep, pDep, depolAdmissible_clifford_left hC]

theorem pDep_clifford_right {C : Matrix.unitaryGroup (Fin 1 → F2) ℂ}
    (hC : C ∈ Clifford (Fin 1)) (U : Q1) : pDep (U * (C : Q1)) = pDep U := by
  rw [pDep, pDep, depolAdmissible_clifford_right hC]

/-! ### Group law and symmetries of `rzGate` -/

private def v4 (a b c d : ℝ) : Fin 4 → ℝ
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

private theorem rzGate_eq_v4 (θ : ℝ) :
    rzGate θ = Uq (v4 (Real.cos (θ / 2)) 0 0 (Real.sin (θ / 2))) := by
  rw [rzGate]; congr 1; funext j; fin_cases j <;> rfl

private theorem rzGate_entries (θ : ℝ) :
    rzGate θ b0 b0 = (Real.cos (θ / 2) : ℂ) - Complex.I * (Real.sin (θ / 2) : ℂ) ∧
    rzGate θ b0 b1 = 0 ∧
    rzGate θ b1 b0 = 0 ∧
    rzGate θ b1 b1 = (Real.cos (θ / 2) : ℂ) + Complex.I * (Real.sin (θ / 2) : ℂ) := by
  have he := Uq_entries ![Real.cos (θ / 2), 0, 0, Real.sin (θ / 2)]
  simp only [rzGate, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Complex.ofReal_zero, neg_zero, mul_zero, sub_zero] at he ⊢
  exact he

/-- Group law of `Z`-rotations: `rzGate (θ₁ + θ₂) = rzGate θ₁ * rzGate θ₂`. -/
theorem rzGate_add (θ₁ θ₂ : ℝ) : rzGate (θ₁ + θ₂) = rzGate θ₁ * rzGate θ₂ := by
  have h1 := rzGate_entries θ₁
  have h2 := rzGate_entries θ₂
  have h12 := rzGate_entries (θ₁ + θ₂)
  have hcos : Real.cos ((θ₁ + θ₂) / 2) =
      Real.cos (θ₁ / 2) * Real.cos (θ₂ / 2) - Real.sin (θ₁ / 2) * Real.sin (θ₂ / 2) := by
    rw [show (θ₁ + θ₂) / 2 = θ₁ / 2 + θ₂ / 2 by ring, Real.cos_add]
  have hsin : Real.sin ((θ₁ + θ₂) / 2) =
      Real.sin (θ₁ / 2) * Real.cos (θ₂ / 2) + Real.cos (θ₁ / 2) * Real.sin (θ₂ / 2) := by
    rw [show (θ₁ + θ₂) / 2 = θ₁ / 2 + θ₂ / 2 by ring, Real.sin_add]
  apply ext_bits <;>
    simp only [mul_apply_bits, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2,
      h2.1, h2.2.1, h2.2.2.1, h2.2.2.2, h12.1, h12.2.1, h12.2.2.1, h12.2.2.2, hcos, hsin] <;>
    push_cast <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

private theorem isV_I : IsV (v4 1 0 0 0) :=
  ⟨0, ![1, 0, 0, 0], by decide, funext fun j => by fin_cases j <;> simp [v4, cT, dec]⟩

private theorem isV_S : IsV (v4 (Real.sqrt 2 / 2) 0 0 (Real.sqrt 2 / 2)) :=
  ⟨2, ![1, 0, 0, 1], by decide, funext fun j => by fin_cases j <;> simp [v4, cT, dec]⟩

private theorem isV_X : IsV (v4 0 1 0 0) :=
  ⟨0, ![0, 1, 0, 0], by decide, funext fun j => by fin_cases j <;> simp [v4, cT, dec]⟩

/-- The quarter-turn `Z`-rotation `rzGate (π / 2)` is the Clifford phase gate `S`. -/
theorem rzGate_pi_div_two_eq_Uv : rzGate (Real.pi / 2) = (Uv isV_S : Q1) := by
  rw [rzGate_eq_v4]
  change Uq (v4 (Real.cos (Real.pi / 2 / 2)) 0 0 (Real.sin (Real.pi / 2 / 2))) =
    Uq (v4 (Real.sqrt 2 / 2) 0 0 (Real.sqrt 2 / 2))
  rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four, Real.sin_pi_div_four]

/-- Conjugating `rzGate θ` by the Clifford gate `(-i σX)` negates the angle `θ`. -/
theorem conj_X_rzGate (θ : ℝ) :
    (Uv isV_X : Q1) * rzGate θ * (Uv isV_X : Q1) = -rzGate (-θ) := by
  have hX := Uq_entries (v4 0 1 0 0)
  simp only [v4, Complex.ofReal_zero, Complex.ofReal_one, neg_zero, mul_zero, zero_sub,
    add_zero, mul_one] at hX
  have hθ := rzGate_entries θ
  have hmθ := rzGate_entries (-θ)
  have hcos : Real.cos (-θ / 2) = Real.cos (θ / 2) := by
    rw [show -θ / 2 = -(θ / 2) by ring, Real.cos_neg]
  have hsin : Real.sin (-θ / 2) = -Real.sin (θ / 2) := by
    rw [show -θ / 2 = -(θ / 2) by ring, Real.sin_neg]
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  change Uq (v4 0 1 0 0) * rzGate θ * Uq (v4 0 1 0 0) = -rzGate (-θ)
  apply ext_bits <;>
    simp only [Matrix.neg_apply, mul_apply_bits, hX.1, hX.2.1, hX.2.2.1, hX.2.2.2,
      hθ.1, hθ.2.1, hθ.2.2.1, hθ.2.2.2, hmθ.1, hmθ.2.1, hmθ.2.2.1, hmθ.2.2.2, hcos, hsin] <;>
    push_cast <;> ring_nf <;> simp only [Complex.I_sq, hI3] <;> ring

private theorem pU_neg (U : Q1) : pU (-U) = pU U := by
  have heq : admissible (-U) = admissible U := by
    ext p
    have hnoisy : ∀ E : Q1 → Q1, noisy (-U) p E = noisy U p E := fun E => by
      funext ρ; simp [noisy]
    simp only [admissible, Set.mem_ofPred_eq, hnoisy]
  rw [pU, pU, heq]

private theorem pDep_neg (U : Q1) : pDep (-U) = pDep U := by
  have heq : depolAdmissible (-U) = depolAdmissible U := by
    ext p
    have hdep : depolNoisy (-U) p = depolNoisy U p := by
      funext ρ; simp [depolNoisy]
    simp only [depolAdmissible, Set.mem_ofPred_eq, hdep]
  rw [pDep, pDep, heq]

/-- Quarter-turn periodicity of `pU (rzGate θ)`: `pU (rzGate (θ + π / 2)) = pU (rzGate θ)`. -/
theorem pU_rzGate_add_pi_div_two (θ : ℝ) : pU (rzGate (θ + Real.pi / 2)) = pU (rzGate θ) := by
  rw [add_comm, rzGate_add, rzGate_pi_div_two_eq_Uv]
  exact pU_clifford_left (Uv_mem_clifford isV_S) (rzGate θ)

/-- Integer quarter-turn periodicity of `pU (rzGate θ)`. -/
theorem pU_rzGate_add_zsmul_pi_div_two (θ : ℝ) (k : ℤ) :
    pU (rzGate (θ + k * (Real.pi / 2))) = pU (rzGate θ) := by
  induction k using Int.induction_on generalizing θ with
  | zero => simp
  | succ n ih =>
    rw [show θ + ((n : ℤ) + 1 : ℤ) * (Real.pi / 2) =
      (θ + (n : ℤ) * (Real.pi / 2)) + Real.pi / 2 by push_cast; ring,
      pU_rzGate_add_pi_div_two, ih]
  | pred n ih =>
    have hstep := pU_rzGate_add_pi_div_two (θ + (-(n : ℤ) - 1 : ℤ) * (Real.pi / 2))
    rw [show θ + (-(n : ℤ) - 1 : ℤ) * (Real.pi / 2) + Real.pi / 2 =
      θ + (-(n : ℤ) : ℤ) * (Real.pi / 2) by push_cast; ring] at hstep
    exact hstep.symm.trans (ih θ)

/-- Angle negation symmetry: `pU (rzGate (-θ)) = pU (rzGate θ)`. -/
theorem pU_rzGate_neg (θ : ℝ) : pU (rzGate (-θ)) = pU (rzGate θ) := by
  rw [← pU_neg, ← conj_X_rzGate θ, pU_clifford_right (Uv_mem_clifford isV_X),
    pU_clifford_left (Uv_mem_clifford isV_X)]

/-- Quarter-turn periodicity of `pDep (rzGate θ)`: `pDep (rzGate (θ + π / 2)) = pDep (rzGate θ)`. -/
theorem pDep_rzGate_add_pi_div_two (θ : ℝ) :
    pDep (rzGate (θ + Real.pi / 2)) = pDep (rzGate θ) := by
  rw [add_comm, rzGate_add, rzGate_pi_div_two_eq_Uv]
  exact pDep_clifford_left (Uv_mem_clifford isV_S) (rzGate θ)

/-- Angle negation symmetry: `pDep (rzGate (-θ)) = pDep (rzGate θ)`. -/
theorem pDep_rzGate_neg (θ : ℝ) : pDep (rzGate (-θ)) = pDep (rzGate θ) := by
  rw [← pDep_neg, ← conj_X_rzGate θ, pDep_clifford_right (Uv_mem_clifford isV_X),
    pDep_clifford_left (Uv_mem_clifford isV_X)]

/-- **Exact depolarizing threshold for every `Z`-rotation on `[0, π / 2]`** (extending
`pDep_rzGate_eq` from `[0, π / 4]` to `[0, π / 2]` by `S`-symmetry). -/
theorem pDep_rzGate_eq_halfPi {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 2) :
    pDep (rzGate θ) =
      2 * (Real.cos θ + Real.sin θ - 1) / (2 * (Real.cos θ + Real.sin θ) - 1) := by
  by_cases hq : θ ≤ Real.pi / 4
  · exact pDep_rzGate_eq hθ0 hq
  · let φ := Real.pi / 2 - θ
    have hφ0 : 0 ≤ φ := by simp only [φ]; linarith
    have hφ1 : φ ≤ Real.pi / 4 := by simp only [φ]; linarith
    have heq : pDep (rzGate θ) = pDep (rzGate φ) := by
      have h1 : θ = -φ + Real.pi / 2 := by simp only [φ]; ring
      rw [h1, pDep_rzGate_add_pi_div_two, pDep_rzGate_neg]
    rw [heq, pDep_rzGate_eq hφ0 hφ1]
    simp only [φ, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, add_comm (Real.sin θ)]

/-! ### Exact adversarial noise threshold for every `Z`-rotation on `[0, π / 2]` -/

private theorem cos_pi_div_eight_sq : Real.cos (Real.pi / 8) ^ 2 = (2 + Real.sqrt 2) / 4 := by
  have h1 := Real.cos_two_mul (Real.pi / 8)
  rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four] at h1
  linarith

private theorem cos_pi_div_eight_pos : 0 < Real.cos (Real.pi / 8) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private theorem sin_pi_div_eight_eq :
    Real.sin (Real.pi / 8) = (Real.sqrt 2 - 1) * Real.cos (Real.pi / 8) := by
  have hsin_pos : 0 ≤ Real.sin (Real.pi / 8) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hrhs_nn : 0 ≤ (Real.sqrt 2 - 1) * Real.cos (Real.pi / 8) := by
    have h1 : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    exact mul_nonneg (by linarith) cos_pi_div_eight_pos.le
  have hsq : Real.sin (Real.pi / 8) ^ 2 = ((Real.sqrt 2 - 1) * Real.cos (Real.pi / 8)) ^ 2 := by
    have hcs := Real.cos_sq_add_sin_sq (Real.pi / 8)
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [mul_pow, cos_pi_div_eight_sq]
    nlinarith [cos_pi_div_eight_sq, hcs, hs2]
  nlinarith [sq_nonneg (Real.sin (Real.pi / 8) - (Real.sqrt 2 - 1) * Real.cos (Real.pi / 8))]

private theorem normSq_trace_T_clifford_le {V : Matrix.unitaryGroup (Fin 1 → F2) ℂ}
    (hV : V ∈ Clifford (Fin 1)) :
    Complex.normSq (((rzGate (Real.pi / 4))ᴴ * (V : Q1)).trace) ≤ 2 + Real.sqrt 2 := by
  let U := rzGate (Real.pi / 4)
  have hU_unit : U ∈ Matrix.unitaryGroup (Fin 1 → F2) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.1 (rzGate_mem_specialUnitaryGroup _)).1
  have hUU : Uᴴ * U = 1 := Matrix.conjTranspose_mul_of_mem_unitaryGroup hU_unit
  have hB : ∀ i j : Fin 3, |blochEntry (fun ρ => U * ρ * Uᴴ) i j| ≤
      if i = 2 ∧ j = 2 then 1 else if i ≠ 2 ∧ j ≠ 2 then Real.sqrt 2 / 2 else 0 := by
    have h1 := Real.cos_two_mul (Real.pi / 4 / 2)
    have h2 : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
    have hcos : Real.cos (Real.pi / 4 / 2) * Real.cos (Real.pi / 4 / 2) -
        Real.sin (Real.pi / 4 / 2) * Real.sin (Real.pi / 4 / 2) = Real.sqrt 2 / 2 := by
      rw [show 2 * (Real.pi / 4 / 2) = Real.pi / 4 by ring, h2] at h1
      nlinarith [Real.cos_sq_add_sin_sq (Real.pi / 4 / 2)]
    have hsin : 2 * (Real.cos (Real.pi / 4 / 2) * Real.sin (Real.pi / 4 / 2)) =
        Real.sqrt 2 / 2 := by
      have h1 := Real.sin_two_mul (Real.pi / 4 / 2)
      rw [show 2 * (Real.pi / 4 / 2) = Real.pi / 4 by ring, Real.sin_pi_div_four] at h1
      linarith
    have hcs : Real.cos (Real.pi / 4 / 2) * Real.cos (Real.pi / 4 / 2) +
        Real.sin (Real.pi / 4 / 2) * Real.sin (Real.pi / 4 / 2) = 1 := by
      simpa [sq] using Real.cos_sq_add_sin_sq (Real.pi / 4 / 2)
    intro i j
    rw [show (fun ρ => U * ρ * Uᴴ) = fun ρ =>
      Uq ![Real.cos (Real.pi / 4 / 2), 0, 0, Real.sin (Real.pi / 4 / 2)] * ρ *
        (Uq ![Real.cos (Real.pi / 4 / 2), 0, 0, Real.sin (Real.pi / 4 / 2)])ᴴ from rfl,
      blochEntry_Uq]
    fin_cases i <;> fin_cases j <;>
      simp only [rot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add,
        sub_zero, zero_sub, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
        not_true_eq_false, not_false_eq_true, ne_eq] <;>
      first
      | (rw [abs_zero])
      | (rw [hcos, abs_of_nonneg (by positivity)])
      | (rw [show 2 * -(Real.cos (Real.pi / 4 / 2) * Real.sin (Real.pi / 4 / 2)) =
          -(Real.sqrt 2 / 2) by linarith, abs_neg, abs_of_nonneg (by positivity)])
      | (rw [hsin, abs_of_nonneg (by positivity)])
      | (rw [hcs, abs_one])
  choose b ε hε hb using exists_conj_sig hV
  have hVV : (V : Q1) * (V : Q1)ᴴ = 1 := Matrix.mul_conjTranspose_of_mem_unitaryGroup V.property
  have hVV' : (V : Q1)ᴴ * V = 1 := Matrix.conjTranspose_mul_of_mem_unitaryGroup V.property
  have hbinj : Function.Injective b := by
    intro a a' h
    by_contra hne
    apply sig_ne_smul_sig hne (ε a * ε a')
    have e1 : sig a = (V : Q1)ᴴ * (ε a • sig (b a)) * V := by
      rw [← hb a]; simp only [← Matrix.mul_assoc, hVV', Matrix.one_mul]
      rw [Matrix.mul_assoc, hVV', Matrix.mul_one]
    have e2 : sig a' = (V : Q1)ᴴ * (ε a' • sig (b a')) * V := by
      rw [← hb a']; simp only [← Matrix.mul_assoc, hVV', Matrix.one_mul]
      rw [Matrix.mul_assoc, hVV', Matrix.mul_one]
    have hsq : ε a' * ε a' = 1 := by rcases hε a' with h | h <;> rw [h] <;> norm_num
    rw [e1, e2, h, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, mul_assoc (ε a), hsq, mul_one]
  have hεr : ∀ a, ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ (e : ℂ) = ε a := fun a => by
    rcases hε a with h | h
    · exact ⟨1, Or.inl rfl, by rw [h]; norm_num⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; norm_num⟩
  choose er her1 her2 using hεr
  have hterm : ∀ a, ((sig a * (Uᴴ * (V : Q1)) * sig a * (Uᴴ * (V : Q1))ᴴ).trace).re =
      er a * (2 * blochEntry (fun ρ => U * ρ * Uᴴ) (b a) a) := fun a => by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have e : sig a * (Uᴴ * (V : Q1)) * sig a * ((V : Q1)ᴴ * U) =
        (sig a * Uᴴ * ((V : Q1) * sig a * (V : Q1)ᴴ)) * U := by simp only [Matrix.mul_assoc]
    rw [e, Matrix.trace_mul_comm, hb a, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul, ← her2 a]
    have hcyc : (U * (sig a * Uᴴ * sig (b a))).trace =
        (sig (b a) * (U * sig a * Uᴴ)).trace := by
      rw [Matrix.trace_mul_comm (sig (b a))]; simp only [Matrix.mul_assoc]
    rw [hcyc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, blochEntry]
    simp only [Complex.div_ofNat_re]; ring
  have hWW : ((Uᴴ * (V : Q1)) * (Uᴴ * (V : Q1))ᴴ).trace = 2 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      show Uᴴ * (V : Q1) * ((V : Q1)ᴴ * U) = Uᴴ * ((V : Q1) * (V : Q1)ᴴ) * U by
        simp only [Matrix.mul_assoc], hVV, Matrix.mul_one, hUU, trace_bits]
    simp only [Matrix.one_apply_eq]; norm_num
  have key := congrArg Complex.re (two_mul_normSq_trace (Uᴴ * (V : Q1)))
  rw [hWW, Complex.star_def, Complex.mul_conj] at key
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.re_sum, hterm] at key
  have hsum_le : ∑ a : Fin 3, er a * blochEntry (fun ρ => U * ρ * Uᴴ) (b a) a ≤
      1 + Real.sqrt 2 := by
    have h1 : ∀ a : Fin 3, er a * blochEntry (fun ρ => U * ρ * Uᴴ) (b a) a ≤
        |blochEntry (fun ρ => U * ρ * Uᴴ) (b a) a| := fun a => by
      rcases her1 a with h | h <;> rw [h]
      · simpa using le_abs_self _
      · simpa using neg_le_abs _
    refine (Finset.sum_le_sum fun a _ => (h1 a).trans (hB (b a) a)).trans ?_
    rw [Fin.sum_univ_three]
    have h01 := hbinj.ne (show (0 : Fin 3) ≠ 1 by decide)
    have h02 := hbinj.ne (show (0 : Fin 3) ≠ 2 by decide)
    have h12 := hbinj.ne (show (1 : Fin 3) ≠ 2 by decide)
    generalize b 0 = x at h01 h02
    generalize b 1 = y at h01 h12
    generalize b 2 = z at h02 h12
    fin_cases x <;> fin_cases y <;> fin_cases z <;>
      first
      | exact absurd rfl h01
      | exact absurd rfl h02
      | exact absurd rfl h12
      | (simp; linarith [Real.sqrt_nonneg 2])
  have hrew : ∑ a : Fin 3, er a * (2 * blochEntry (fun ρ => U * ρ * Uᴴ) (b a) a) =
      2 * ∑ a : Fin 3, er a * blochEntry (fun ρ => U * ρ * Uᴴ) (b a) a := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
  rw [hrew] at key
  norm_num at key
  linarith

private theorem trace_T_conj_rzGate (θ : ℝ) :
    ((rzGate (Real.pi / 4))ᴴ * rzGate θ).trace = (2 * Real.cos (Real.pi / 8 - θ / 2) : ℝ) := by
  have hT := rzGate_entries (Real.pi / 4)
  have hθ := rzGate_entries θ
  have hcos : Real.cos (Real.pi / 8 - θ / 2) =
      Real.cos (Real.pi / 8) * Real.cos (θ / 2) + Real.sin (Real.pi / 8) * Real.sin (θ / 2) :=
    Real.cos_sub _ _
  rw [trace_bits, mul_apply_bits, mul_apply_bits]
  simp only [conjTranspose_apply, hT.1, hT.2.1, hT.2.2.1, hT.2.2.2,
    hθ.1, hθ.2.1, hθ.2.2.1, hθ.2.2.2, show Real.pi / 4 / 2 = Real.pi / 8 by ring,
    star_sub, star_add, star_mul', star_zero, Complex.star_def, Complex.conj_ofReal,
    Complex.conj_I, hcos]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Lower bound on the adversarial noise threshold of every `Z`-rotation:
`1 - cos²(π/8) / cos²(π/8 - θ/2) ≤ pU (rzGate θ)` whenever `cos(π/8 - θ/2) ≠ 0`. -/
theorem pU_rzGate_ge {θ : ℝ} (hcos : Real.cos (Real.pi / 8 - θ / 2) ≠ 0) :
    1 - Real.cos (Real.pi / 8) ^ 2 / Real.cos (Real.pi / 8 - θ / 2) ^ 2 ≤ pU (rzGate θ) := by
  let U := rzGate θ
  let T := rzGate (Real.pi / 4)
  have hne : (admissible U).Nonempty :=
    ⟨pStar, pStar_mem_admissible (rzGate_mem_specialUnitaryGroup θ)⟩
  refine le_csInf hne fun p ⟨hp0, _, E, hE, hmix⟩ => ?_
  obtain ⟨r, q, V, hV, hq, hq1, heq⟩ := hmix
  have hL : BoundMagic.choiFunctional (noisy U p E) T =
      ((1 - p : ℝ) : ℂ) * (Complex.normSq ((Tᴴ * U).trace) : ℂ) +
        (p : ℂ) * BoundMagic.choiFunctional E T := by
    change BoundMagic.choiFunctional
      (fun ρ => ((1 - p : ℝ) : ℂ) • (U * ρ * Uᴴ) + (p : ℂ) • E ρ) T = _
    rw [choiFunctional_add_smul, choiFunctional_ad, Complex.star_def, Complex.mul_conj]
  have hR : BoundMagic.choiFunctional (noisy U p E) T =
      ∑ j, (q j : ℂ) * (Complex.normSq ((Tᴴ * (V j : Q1)).trace) : ℂ) := by
    have hfun : noisy U p E = fun ρ => ∑ j, (q j : ℂ) • ((V j : Q1) * ρ * (V j : Q1)ᴴ) :=
      funext heq
    rw [hfun, choiFunctional_sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [choiFunctional_ad, Complex.star_def, Complex.mul_conj]
  have hre := congrArg Complex.re (hL.symm.trans hR)
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_sum,
    zero_mul, sub_zero] at hre
  have hE_nn : 0 ≤ (BoundMagic.choiFunctional E T).re :=
    (BoundMagic.IsKraus.choiFunctional_nonneg hE.1 T).1
  have hTU : Complex.normSq ((Tᴴ * U).trace) = 4 * Real.cos (Real.pi / 8 - θ / 2) ^ 2 := by
    rw [trace_T_conj_rzGate, Complex.normSq_ofReal]; ring
  have hsum_ub : ∑ j, q j * Complex.normSq ((Tᴴ * (V j : Q1)).trace) ≤
      4 * Real.cos (Real.pi / 8) ^ 2 := by
    have h4 : 2 + Real.sqrt 2 = 4 * Real.cos (Real.pi / 8) ^ 2 := by
      rw [cos_pi_div_eight_sq]; ring
    calc ∑ j, q j * Complex.normSq ((Tᴴ * (V j : Q1)).trace)
        ≤ ∑ j, q j * (4 * Real.cos (Real.pi / 8) ^ 2) :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (h4 ▸ normSq_trace_T_clifford_le (hV j)) (hq j)
      _ = 4 * Real.cos (Real.pi / 8) ^ 2 := by rw [← Finset.sum_mul, hq1, one_mul]
  rw [hTU] at hre
  have hpos : 0 < Real.cos (Real.pi / 8 - θ / 2) ^ 2 := sq_pos_of_ne_zero hcos
  have h1p : (1 - p) * (4 * Real.cos (Real.pi / 8 - θ / 2) ^ 2) ≤
      4 * Real.cos (Real.pi / 8) ^ 2 := by nlinarith [mul_nonneg hp0 hE_nn]
  have hdiv : 1 - p ≤ Real.cos (Real.pi / 8) ^ 2 / Real.cos (Real.pi / 8 - θ / 2) ^ 2 := by
    rw [le_div_iff₀ hpos]; linarith
  linarith

private theorem Φ_sum_fin {r : ℕ} (G : Fin r → Fin 4 → Fin 4 → ℝ) (ρ : Q1) :
    ∑ k, Φ (G k) ρ = Φ (fun j l => ∑ k, G k j l) ρ := by
  simp only [Φ, Complex.ofReal_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

private theorem pU_rzGate_zero_admissible {θ : ℝ}
    (hsin_nn : 0 ≤ Real.sin (θ / 2)) (hcos_ge_sin : Real.sin (θ / 2) ≤ Real.cos (θ / 2))
    (hprod0 : Real.sin (θ / 2) * (Real.cos (θ / 2) - Real.sin (θ / 2)) = 0) :
    (0 : ℝ) ∈ admissible (rzGate θ) := by
  refine ⟨le_rfl, zero_le_one, id,
    ⟨⟨1, fun _ => 1, fun X => by simp⟩, fun _ => rfl⟩, ?_⟩
  have hnoisy0 : noisy (rzGate θ) 0 id = fun ρ => rzGate θ * ρ * (rzGate θ)ᴴ := by
    funext ρ; simp [noisy]
  rw [hnoisy0]
  rcases mul_eq_zero.1 hprod0 with hsin0 | hcos_eq
  · have hcos1 : Real.cos (θ / 2) = 1 := by
      have hcs := Real.cos_sq_add_sin_sq (θ / 2)
      rw [hsin0] at hcs
      have hnn : 0 ≤ Real.cos (θ / 2) := by linarith
      nlinarith
    have hU_I : rzGate θ = (Uv isV_I : Q1) := by
      rw [rzGate_eq_v4, hcos1, hsin0]; rfl
    rw [hU_I]
    exact ⟨1, fun _ => 1, fun _ => Uv isV_I, fun _ => Uv_mem_clifford isV_I,
      fun _ => zero_le_one, by simp, fun ρ => by simp⟩
  · have hval : Real.sin (θ / 2) = Real.sqrt 2 / 2 ∧
        Real.cos (θ / 2) = Real.sqrt 2 / 2 := by
      have hcs := Real.cos_sq_add_sin_sq (θ / 2)
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h1 : Real.sin (θ / 2) ^ 2 = (Real.sqrt 2 / 2) ^ 2 := by nlinarith
      have hs : Real.sin (θ / 2) = Real.sqrt 2 / 2 := by
        nlinarith [sq_nonneg (Real.sin (θ / 2) - Real.sqrt 2 / 2), Real.sqrt_nonneg 2]
      exact ⟨hs, by linarith⟩
    have hU_S : rzGate θ = (Uv isV_S : Q1) := by
      rw [rzGate_eq_v4, hval.1, hval.2]; rfl
    rw [hU_S]
    exact ⟨1, fun _ => 1, fun _ => Uv isV_S, fun _ => Uv_mem_clifford isV_S,
      fun _ => zero_le_one, by simp, fun ρ => by simp⟩

private theorem pU_rzGate_pos_admissible {θ : ℝ}
    (hsin_nn : 0 ≤ Real.sin (θ / 2)) (hcos_ge_sin : Real.sin (θ / 2) ≤ Real.cos (θ / 2))
    (hcθ_pos : 0 < Real.cos (Real.pi / 8 - θ / 2))
    (hlin : Real.cos (Real.pi / 8) *
        (Real.cos (θ / 2) + (Real.sqrt 2 - 1) * Real.sin (θ / 2)) =
      Real.cos (Real.pi / 8 - θ / 2))
    (hp_pos : 0 < 1 - (Real.cos (Real.pi / 8) / Real.cos (Real.pi / 8 - θ / 2)) ^ 2) :
    1 - (Real.cos (Real.pi / 8) / Real.cos (Real.pi / 8 - θ / 2)) ^ 2 ∈
      admissible (rzGate θ) := by
  let h : ℝ := Real.cos (Real.pi / 8) / Real.cos (Real.pi / 8 - θ / 2)
  have hh_pos : 0 < h := div_pos cos_pi_div_eight_pos hcθ_pos
  let p : ℝ := 1 - h ^ 2
  have hp_ne : p ≠ 0 := hp_pos.ne'
  have hp_le1 : p ≤ 1 := by simp only [p]; nlinarith [sq_nonneg h]
  let q : Fin 4 → ℝ := v4 (Real.cos (θ / 2)) 0 0 (Real.sin (θ / 2))
  have hU_eq : rzGate θ = Uq q := rzGate_eq_v4 θ
  have hq_sq : ∑ j, q j ^ 2 = 1 := by
    simp only [q, v4, Fin.sum_univ_four, sq, mul_zero, add_zero]
    simpa [sq] using Real.cos_sq_add_sin_sq (θ / 2)
  let v : Fin 2 → Fin 4 → ℝ
    | 0 => v4 1 0 0 0
    | 1 => v4 (Real.sqrt 2 / 2) 0 0 (Real.sqrt 2 / 2)
  have hv : ∀ k, IsV (v k) := fun k => by
    fin_cases k
    · exact isV_I
    · exact isV_S
  let μ : Fin 2 → ℝ
    | 0 => h * (Real.cos (θ / 2) - Real.sin (θ / 2))
    | 1 => Real.sqrt 2 * h * Real.sin (θ / 2)
  have hμ : ∀ k, 0 ≤ μ k := fun k => by
    fin_cases k
    · exact mul_nonneg hh_pos.le (by linarith)
    · exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hh_pos.le) hsin_nn
  have hμ1 : ∑ k, μ k = 1 := by
    rw [Fin.sum_univ_two]
    dsimp only [μ, h]
    calc Real.cos (Real.pi / 8) / Real.cos (Real.pi / 8 - θ / 2) *
            (Real.cos (θ / 2) - Real.sin (θ / 2)) +
          Real.sqrt 2 * (Real.cos (Real.pi / 8) / Real.cos (Real.pi / 8 - θ / 2)) *
            Real.sin (θ / 2)
        = (Real.cos (Real.pi / 8) *
            (Real.cos (θ / 2) + (Real.sqrt 2 - 1) * Real.sin (θ / 2))) /
            Real.cos (Real.pi / 8 - θ / 2) := by ring
      _ = 1 := by rw [hlin, div_self hcθ_pos.ne']
  have hcov : ∀ j, ∑ k, μ k * v k j = h * q j := fun j => by
    have hs2 : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
      have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num); linarith
    rw [Fin.sum_univ_two]
    fin_cases j <;> dsimp only [μ, v, q, v4]
    · calc h * (Real.cos (θ / 2) - Real.sin (θ / 2)) * 1 +
            Real.sqrt 2 * h * Real.sin (θ / 2) * (Real.sqrt 2 / 2)
          = h * (Real.cos (θ / 2) - Real.sin (θ / 2)) +
            (Real.sqrt 2 * (Real.sqrt 2 / 2)) * (h * Real.sin (θ / 2)) := by ring
        _ = h * Real.cos (θ / 2) := by rw [hs2]; ring
    · ring
    · ring
    · calc h * (Real.cos (θ / 2) - Real.sin (θ / 2)) * 0 +
            Real.sqrt 2 * h * Real.sin (θ / 2) * (Real.sqrt 2 / 2)
          = (Real.sqrt 2 * (Real.sqrt 2 / 2)) * (h * Real.sin (θ / 2)) := by ring
        _ = h * Real.sin (θ / 2) := by rw [hs2]; ring
  let d : Fin 2 → Fin 4 → ℝ := fun k j => v k j - h * q j
  have hdd : ∑ k, μ k * ∑ j, d k j ^ 2 = p := by
    have e : ∀ k, ∑ j, d k j ^ 2 = 1 - 2 * h * ∑ j, v k j * q j + h ^ 2 := fun k => by
      have hvn := (hv k).norm
      simp only [d, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_pow,
        ← Finset.mul_sum, hq_sq, hvn]
      rw [Finset.sum_congr rfl fun i _ =>
        show 2 * v k i * (h * q i) = 2 * h * (v k i * q i) by ring, ← Finset.mul_sum]
      ring
    have hm : ∑ k, μ k * (2 * h * ∑ j, v k j * q j) = 2 * h ^ 2 := by
      have e2 : ∀ k, μ k * (2 * h * ∑ j, v k j * q j) =
          ∑ j, 2 * h * q j * (μ k * v k j) := fun k => by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [Finset.sum_congr rfl fun k _ => e2 k, Finset.sum_comm]
      simp only [← Finset.mul_sum, hcov]
      rw [show ∑ j, 2 * h * q j * (h * q j) = 2 * h ^ 2 * ∑ j, q j ^ 2 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, hq_sq, mul_one]
    rw [Finset.sum_congr rfl fun k _ => by rw [e k]]
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_one,
      hμ1, hm, ← Finset.sum_mul, p]
    ring
  let E : Q1 → Q1 :=
    fun ρ => ∑ k, ((μ k / p : ℝ) : ℂ) • (Uq (d k) * ρ * (Uq (d k))ᴴ)
  refine ⟨hp_pos.le, hp_le1, E, ⟨?_, ?_⟩, ?_⟩
  · refine ⟨2, fun k => ((Real.sqrt (μ k / p) : ℝ) : ℂ) • Uq (d k), fun X => ?_⟩
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (div_nonneg (hμ k) hp_pos.le)]
  · intro ρ
    simp only [E, Matrix.trace_sum, Matrix.trace_smul, trace_Uq_conj, smul_eq_mul]
    have h1 : ∑ k, μ k / p * ∑ j, d k j ^ 2 = 1 := by
      simp only [div_mul_eq_mul_div, ← Finset.sum_div, hdd, div_self hp_ne]
    calc ∑ k, ((μ k / p : ℝ) : ℂ) * (((∑ j, d k j ^ 2 : ℝ) : ℂ) * ρ.trace)
        = ((∑ k, μ k / p * ∑ j, d k j ^ 2 : ℝ) : ℂ) * ρ.trace := by
          push_cast; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ρ.trace := by rw [h1]; simp
  · refine ⟨2, μ, fun k => Uv (hv k), fun k => Uv_mem_clifford (hv k), hμ, hμ1, fun ρ => ?_⟩
    have key : ∀ j l, (1 - p) * (q j * q l) +
        ∑ k, p * (μ k / p * (d k j * d k l)) = ∑ k, μ k * (v k j * v k l) := fun j l => by
      have e1 : ∀ k, p * (μ k / p * (d k j * d k l)) = μ k * (v k j * v k l) -
          h * q l * (μ k * v k j) - h * q j * (μ k * v k l) +
            h ^ 2 * q j * q l * μ k :=
        fun k => by simp only [d]; field_simp [hp_ne]; ring
      rw [Finset.sum_congr rfl fun k _ => e1 k]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hcov, hμ1, p]
      ring
    change noisy (rzGate θ) p E ρ = ∑ k, ((μ k : ℝ) : ℂ) • (Uq (v k) * ρ * (Uq (v k))ᴴ)
    rw [hU_eq]
    simp only [noisy, E, Uq_conj, Φ_smul, Φ_sum_fin, Φ_add]
    congr 1
    funext j l
    rw [Finset.mul_sum]
    exact key j l

/-- Upper bound on the adversarial noise threshold of every `Z`-rotation `rzGate θ` on `[0, π/2]`,
attained by an explicit 2-Clifford mixture of `I` and `S`. -/
theorem pU_rzGate_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 2) :
    pU (rzGate θ) ≤ 1 - Real.cos (Real.pi / 8) ^ 2 / Real.cos (Real.pi / 8 - θ / 2) ^ 2 := by
  let c8 := Real.cos (Real.pi / 8)
  let cθ := Real.cos (Real.pi / 8 - θ / 2)
  have hc8_pos : 0 < c8 := cos_pi_div_eight_pos
  have hcθ_pos : 0 < cθ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin_nn : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hcos_ge_sin : Real.sin (θ / 2) ≤ Real.cos (θ / 2) := by
    have h1 : Real.cos (θ / 2) - Real.sin (θ / 2) =
        Real.sqrt 2 * Real.sin (Real.pi / 4 - θ / 2) := by
      rw [Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]
      have hs : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
        have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num); linarith
      calc Real.cos (θ / 2) - Real.sin (θ / 2)
          = (Real.sqrt 2 * (Real.sqrt 2 / 2)) * (Real.cos (θ / 2) - Real.sin (θ / 2)) := by
            rw [hs, one_mul]
        _ = _ := by ring
    have h2 : 0 ≤ Real.sin (Real.pi / 4 - θ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
    nlinarith [Real.sqrt_nonneg 2]
  have hlin : c8 * (Real.cos (θ / 2) + (Real.sqrt 2 - 1) * Real.sin (θ / 2)) = cθ := by
    simp only [cθ, c8, Real.cos_sub]
    rw [sin_pi_div_eight_eq]; ring
  let h : ℝ := c8 / cθ
  let p : ℝ := 1 - h ^ 2
  have hp_eq : p = 1 - Real.cos (Real.pi / 8) ^ 2 / Real.cos (Real.pi / 8 - θ / 2) ^ 2 := by
    simp only [p, h, c8, cθ, div_pow]
  have hp_nn : 0 ≤ p := by
    have h1 : c8 ≤ cθ := by
      rw [← hlin]
      have htri : 1 ≤ Real.cos (θ / 2) + (Real.sqrt 2 - 1) * Real.sin (θ / 2) := by
        have hcs : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have h2 : (Real.cos (θ / 2) + (Real.sqrt 2 - 1) * Real.sin (θ / 2)) ^ 2 =
            1 + 2 * (Real.sqrt 2 - 1) * Real.sin (θ / 2) *
              (Real.cos (θ / 2) - Real.sin (θ / 2)) := by
          linear_combination hcs + Real.sin (θ / 2) ^ 2 * hsq2
        have hs1 : 0 ≤ Real.sqrt 2 - 1 := by
          have : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
          linarith
        have hprod : 0 ≤ 2 * (Real.sqrt 2 - 1) * Real.sin (θ / 2) *
            (Real.cos (θ / 2) - Real.sin (θ / 2)) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs1) hsin_nn) (by linarith)
        have hsum_nn : 0 ≤ Real.cos (θ / 2) + (Real.sqrt 2 - 1) * Real.sin (θ / 2) :=
          add_nonneg (by linarith) (mul_nonneg hs1 hsin_nn)
        have hsq_ge : 1 ^ 2 ≤ (Real.cos (θ / 2) + (Real.sqrt 2 - 1) * Real.sin (θ / 2)) ^ 2 := by
          linarith
        exact (sq_le_sq₀ (by norm_num) hsum_nn).1 hsq_ge
      exact le_mul_of_one_le_right hc8_pos.le htri
    have hh_le1 : h ≤ 1 := (div_le_one hcθ_pos).2 h1
    have hh_nn : 0 ≤ h := div_nonneg hc8_pos.le hcθ_pos.le
    have hsq_le : h ^ 2 ≤ 1 := by nlinarith
    simp only [p]; linarith
  rw [← hp_eq]
  rcases hp_nn.eq_or_lt with hp0 | hp_pos
  · have hh1 : h = 1 := by
      have hsq : h ^ 2 = 1 ^ 2 := by simp only [p] at hp0; linarith
      exact (sq_eq_sq₀ (div_nonneg hc8_pos.le hcθ_pos.le) (by norm_num)).1 hsq
    have hc_eq : cθ = c8 := ((div_eq_one_iff_eq hcθ_pos.ne').1 hh1).symm
    have hprod0 : Real.sin (θ / 2) * (Real.cos (θ / 2) - Real.sin (θ / 2)) = 0 := by
      have h1 : Real.cos (θ / 2) + (Real.sqrt 2 - 1) * Real.sin (θ / 2) = 1 :=
        mul_left_cancel₀ hc8_pos.ne' (by rw [hlin, hc_eq, mul_one])
      have hcs := Real.cos_sq_add_sin_sq (θ / 2)
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hlt : 0 < Real.sqrt 2 - 1 := by
        have : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
        linarith
      have h2 : 2 * (Real.sqrt 2 - 1) *
          (Real.sin (θ / 2) * (Real.cos (θ / 2) - Real.sin (θ / 2))) = 0 := by
        linear_combination (Real.cos (θ / 2) + (Real.sqrt 2 - 1) * Real.sin (θ / 2) + 1) * h1 -
          hcs - Real.sin (θ / 2) ^ 2 * hsq2
      exact (mul_eq_zero.1 h2).resolve_left (by linarith)
    rw [← hp0]
    exact csInf_le ⟨0, fun _ h => h.1⟩ (pU_rzGate_zero_admissible hsin_nn hcos_ge_sin hprod0)
  · exact csInf_le ⟨0, fun _ h => h.1⟩
      (pU_rzGate_pos_admissible hsin_nn hcos_ge_sin hcθ_pos hlin hp_pos)

/-- **Exact adversarial noise threshold for every `Z`-rotation `rzGate θ` on `[0, π / 2]`**:
`pU (rzGate θ) = 1 - cos²(π / 8) / cos²(π / 8 - θ / 2)` (Reichardt, arXiv:quant-ph/0608085;
extending BCLLSU §5 from the `T` gate `θ = π / 4` to all `Z`-rotations). -/
theorem pU_rzGate_eq {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 2) :
    pU (rzGate θ) = 1 - Real.cos (Real.pi / 8) ^ 2 / Real.cos (Real.pi / 8 - θ / 2) ^ 2 := by
  have hc_pos : 0 < Real.cos (Real.pi / 8 - θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  exact le_antisymm (pU_rzGate_le hθ0 hθ1) (pU_rzGate_ge hc_pos.ne')

/-- Equivalent sine-product form of the exact adversarial noise threshold for `θ ∈ [0, π / 2]`:
`pU (rzGate θ) = sin(θ / 2) * sin(π / 4 - θ / 2) / cos²(π / 8 - θ / 2)`. -/
theorem pU_rzGate_eq_sin {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 2) :
    pU (rzGate θ) =
      Real.sin (θ / 2) * Real.sin (Real.pi / 4 - θ / 2) /
        Real.cos (Real.pi / 8 - θ / 2) ^ 2 := by
  rw [pU_rzGate_eq hθ0 hθ1]
  have hc_pos : 0 < Real.cos (Real.pi / 8 - θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hnum : Real.cos (Real.pi / 8 - θ / 2) ^ 2 - Real.cos (Real.pi / 8) ^ 2 =
      Real.sin (θ / 2) * Real.sin (Real.pi / 4 - θ / 2) := by
    have h1 := Real.cos_two_mul (Real.pi / 8 - θ / 2)
    have h2 := Real.cos_two_mul (Real.pi / 8)
    have h3 : Real.sin (θ / 2) * Real.sin (Real.pi / 4 - θ / 2) =
        (Real.cos (Real.pi / 4 - θ) - Real.cos (Real.pi / 4)) / 2 := by
      have ha := Real.cos_sub (Real.pi / 4 - θ / 2) (θ / 2)
      have hb := Real.cos_add (Real.pi / 4 - θ / 2) (θ / 2)
      rw [show Real.pi / 4 - θ / 2 - θ / 2 = Real.pi / 4 - θ by ring] at ha
      rw [show Real.pi / 4 - θ / 2 + θ / 2 = Real.pi / 4 by ring] at hb
      linarith
    rw [show 2 * (Real.pi / 8 - θ / 2) = Real.pi / 4 - θ by ring] at h1
    rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring] at h2
    linarith
  rw [← hnum, sub_div, div_self (pow_ne_zero 2 hc_pos.ne')]

/-! ### Global maximum over all `Z`-rotations and strict separation from `θ̃` -/

/-- For **every** angle `θ : ℝ`, the adversarial noise threshold of `rzGate θ` is at most that of
the `T` gate, `(2 - √2) / 4 ≈ 14.64%`. -/
theorem pU_rzGate_le_pU_T (θ : ℝ) : pU (rzGate θ) ≤ (2 - Real.sqrt 2) / 4 := by
  have hpi : 0 < Real.pi / 2 := by linarith [Real.pi_pos]
  let k : ℤ := ⌊θ / (Real.pi / 2)⌋
  let φ : ℝ := θ - k * (Real.pi / 2)
  have hφ0 : 0 ≤ φ := by
    have hk : (k : ℝ) ≤ θ / (Real.pi / 2) := Int.floor_le _
    simp only [φ]
    nlinarith [(le_div_iff₀ hpi).1 hk]
  have hφ1 : φ ≤ Real.pi / 2 := by
    have hk : θ / (Real.pi / 2) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    simp only [φ]
    nlinarith [(div_lt_iff₀ hpi).1 hk]
  have hper : pU (rzGate θ) = pU (rzGate φ) := by
    have hθ : θ = φ + k * (Real.pi / 2) := by simp only [φ]; ring
    rw [hθ, pU_rzGate_add_zsmul_pi_div_two]
  rw [hper, pU_rzGate_eq hφ0 hφ1]
  have hc_pos : 0 < Real.cos (Real.pi / 8 - φ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hc_le1 : Real.cos (Real.pi / 8 - φ / 2) ^ 2 ≤ 1 := by
    have h1 := Real.cos_le_one (Real.pi / 8 - φ / 2)
    nlinarith [hc_pos]
  have hdiv_ge : Real.cos (Real.pi / 8) ^ 2 ≤
      Real.cos (Real.pi / 8) ^ 2 / Real.cos (Real.pi / 8 - φ / 2) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hc_pos)]
    nlinarith [sq_nonneg (Real.cos (Real.pi / 8))]
  rw [cos_pi_div_eight_sq] at hdiv_ge ⊢
  linarith

/-- The supremum of the adversarial noise threshold over all `Z`-rotations `rzGate θ` (`θ : ℝ`)
is exactly `(2 - √2) / 4 ≈ 14.64%`, attained at the `T` gate `θ = π / 4`. -/
theorem sSup_pU_rzGate_eq :
    sSup (Set.range fun θ : ℝ => pU (rzGate θ)) = (2 - Real.sqrt 2) / 4 := by
  refine le_antisymm ?_ ?_
  · exact csSup_le ⟨_, Real.pi / 4, rfl⟩ fun _ ⟨θ, h⟩ => h ▸ pU_rzGate_le_pU_T θ
  · rw [← pU_T_eq]
    exact le_csSup ⟨(2 - Real.sqrt 2) / 4, fun _ ⟨θ, h⟩ => h ▸ pU_rzGate_le_pU_T θ⟩
      ⟨Real.pi / 4, rfl⟩

/-- **Strict separation from the worst-case adversarial threshold `θ̃`**: every single-qubit
`Z`-rotation has adversarial noise threshold strictly below `θ̃ = (5 - 2√2) / 8 ≈ 27.14%`. -/
theorem pU_rzGate_lt_thetaTilde (θ : ℝ) : pU (rzGate θ) < thetaTilde := by
  have hle := pU_rzGate_le_pU_T θ
  rw [thetaTilde_eq]
  linarith

end WorstCaseNoise

end Clifford
