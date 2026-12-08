/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Universality.Qubit
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Universality of `H`, `T` and the phases on one qubit

A closed set of `2 × 2` matrices closed under multiplication that contains the Hadamard gate, the
gate `T = R_{π/8}` and the phases `μ · 1` contains every unitary
(`Qubit.unitary_mem_of_hadamardFin2`, and `Qubit.unitary_mem_of_hadamard_of_tGate` for the
matrices of the library).

The steps (Nielsen and Chuang, Section 4.5.2):

1. `T (H T H) T = R_A(α)` with `A = a₁ X + a₃ Z`, `a₁, a₃ > 0`, `cos α = cos (π/8) cos (π/4)`
   (`Qubit.su2Diag_mul_su2Xrot_mul_su2Diag`, `Qubit.eq_rotAxis_axisXZ`);
2. `α / 2π` is irrational, so the set contains `R_A(θ)` for all `θ`;
3. conjugation by `H R_{π/2}` gives the rotations `R_B(θ)` about `B = a₃ X - a₁ Z`;
4. the real rotation `W` with `W Z W† = A`, `W X W† = B` transports the Euler decomposition of
   `SU(2)` about `Z, X` to one about `A, B`;
5. a phase gives every unitary.

Source: Trivedi, NAT3045 (2026), Part 3; Gottesman, Section 6.5; Nielsen and Chuang,
Section 4.5.2; Boykin, Mor, Pulver, Roychowdhury and Vatan (1999).

## Main statements

* `Qubit.unitary_mem_of_hadamardFin2`: universality on `Fin 2`.
* `Qubit.unitary_mem_of_hadamard_of_tGate`: universality for the gates `Qubit.hadamard` and
  `Qubit.rot (π/8)` of the library.
-/

open Matrix SpinCover

namespace Qubit

/-! ### Rotations about the axes of the `X Z` plane -/

/-- The Pauli matrix `Z` on `Fin 2`. -/
def pauliZFin2 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The Pauli matrix `X` on `Fin 2`. -/
def pauliXFin2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The axis `a₁ X + a₃ Z` of the `X Z` plane. -/
def axisXZ (a₁ a₃ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![(a₃ : ℂ), a₁; a₁, -(a₃ : ℂ)]

/-- The rotation about the axis `[[a, b], [c, d]]`, entry by entry. -/
theorem rotAxis_fin_two (a b c d : ℂ) (θ : ℝ) :
    rotAxis !![a, b; c, d] θ =
      !![(Real.cos θ : ℂ) - Real.sin θ * Complex.I * a, -(Real.sin θ * Complex.I * b);
        -(Real.sin θ * Complex.I * c), (Real.cos θ : ℂ) - Real.sin θ * Complex.I * d] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotAxis]

/-- The axis `a₁ X + a₃ Z` squares to the identity when `a₁² + a₃² = 1`. -/
theorem axisXZ_mul_self {a₁ a₃ : ℝ} (h : a₁ ^ 2 + a₃ ^ 2 = 1) :
    axisXZ a₁ a₃ * axisXZ a₁ a₃ = 1 := by
  have h' : (a₁ : ℂ) ^ 2 + (a₃ : ℂ) ^ 2 = 1 := by exact_mod_cast h
  rw [axisXZ, mul_fin_two, one_fin_two]
  refine mat2_eq ?_ ?_ ?_ ?_ <;> first | linear_combination h' | ring

/-- The diagonal rotation `D(θ)` is the rotation `R_Z(θ/2)` about `Z`. -/
theorem su2Diag_eq_rotAxis (θ : ℝ) : su2Diag θ = rotAxis pauliZFin2 (θ / 2) := by
  rw [su2Diag_eq_cos_sin, pauliZFin2, rotAxis_fin_two]
  refine mat2_eq ?_ ?_ ?_ ?_ <;> ring

/-- The rotation `X(θ)` is the rotation `R_X(θ/2)` about `X`. -/
theorem su2Xrot_eq_rotAxis (θ : ℝ) : su2Xrot θ = rotAxis pauliXFin2 (θ / 2) := by
  rw [su2Xrot, pauliXFin2, rotAxis_fin_two]
  refine mat2_eq ?_ ?_ ?_ ?_ <;> ring

/-- Reversing the axis reverses the angle: `R_{-A}(θ) = R_A(-θ)`. -/
theorem rotAxis_neg_axis {n : Type*} [DecidableEq n] (A : Matrix n n ℂ) (θ : ℝ) :
    rotAxis (-A) θ = rotAxis A (-θ) := by
  simp only [rotAxis, Real.cos_neg, Real.sin_neg, smul_neg, Complex.ofReal_neg, neg_mul,
    neg_smul]

/-- The word `D(2θ) X(2φ) D(2θ)` in coordinates. -/
theorem su2Diag_mul_su2Xrot_mul_su2Diag (θ φ : ℝ) :
    su2Diag (2 * θ) * su2Xrot (2 * φ) * su2Diag (2 * θ) =
      !![(Real.cos φ : ℂ) * (Real.cos (2 * θ) - Real.sin (2 * θ) * Complex.I),
          -(Complex.I * Real.sin φ);
        -(Complex.I * Real.sin φ),
          (Real.cos φ : ℂ) * (Real.cos (2 * θ) + Real.sin (2 * θ) * Complex.I)] := by
  rw [su2Diag_eq_cos_sin, su2Xrot, mul_fin_two, mul_fin_two,
    show 2 * θ / 2 = θ by ring, show 2 * φ / 2 = φ by ring, Real.cos_two_mul, Real.sin_two_mul]
  have h : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  have hI := Complex.I_sq
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  refine mat2_eq ?_ ?_ ?_ ?_ <;>
    first
    | linear_combination (Real.cos φ : ℂ) * ((Real.sin θ : ℂ) ^ 2 * hI - h)
    | linear_combination (Real.cos φ : ℂ) * (h - (Real.sin θ : ℂ) ^ 2 * hI)
    | linear_combination (-(Complex.I * (Real.sin φ : ℂ))) * h +
        (Complex.I * (Real.sin φ : ℂ) * (Real.sin θ : ℂ) ^ 2) * hI

/-- A matrix `[[u e^{-iψ}, -iv], [-iv, u e^{iψ}]]` with `u² + v² = 1` is the rotation by the
angle `arccos (u cos ψ)` about the axis `(v X + u sin ψ Z) / σ` of the `X Z` plane, where
`σ = √(v² + u² sin² ψ)`. -/
theorem eq_rotAxis_axisXZ {u v ψ : ℝ} (huv : u ^ 2 + v ^ 2 = 1)
    (hσ : 0 < v ^ 2 + u ^ 2 * Real.sin ψ ^ 2) :
    !![(u : ℂ) * (Real.cos ψ - Real.sin ψ * Complex.I), -(Complex.I * v);
        -(Complex.I * v), (u : ℂ) * (Real.cos ψ + Real.sin ψ * Complex.I)] =
      rotAxis (axisXZ (v / √(v ^ 2 + u ^ 2 * Real.sin ψ ^ 2))
        (u * Real.sin ψ / √(v ^ 2 + u ^ 2 * Real.sin ψ ^ 2))) (Real.arccos (u * Real.cos ψ)) := by
  set σ := √(v ^ 2 + u ^ 2 * Real.sin ψ ^ 2) with hσdef
  have hσ0 : σ ≠ 0 := (Real.sqrt_pos.mpr hσ).ne'
  have hb : (u * Real.cos ψ) ^ 2 ≤ 1 := by
    nlinarith [Real.cos_sq_add_sin_sq ψ, sq_nonneg (u * Real.sin ψ), sq_nonneg v]
  have hcos : Real.cos (Real.arccos (u * Real.cos ψ)) = u * Real.cos ψ :=
    Real.cos_arccos (by nlinarith [sq_nonneg (u * Real.cos ψ + 1)])
      (by nlinarith [sq_nonneg (u * Real.cos ψ - 1)])
  have hsin : Real.sin (Real.arccos (u * Real.cos ψ)) = σ := by
    rw [Real.sin_arccos, hσdef]
    congr 1
    nlinarith [Real.cos_sq_add_sin_sq ψ]
  rw [axisXZ, rotAxis_fin_two, hcos, hsin]
  have hσc : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ0
  refine mat2_eq ?_ ?_ ?_ ?_ <;> push_cast <;> field_simp
  ring

/-! ### The Clifford conjugation and the frame -/

/-- The axis `a₃ X - a₁ Z`, orthogonal to `axisXZ a₁ a₃`. -/
def axisXZPerp (a₁ a₃ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![-(a₁ : ℂ), a₃; a₃, (a₁ : ℂ)]

/-- `(1/√2)² = 1/2`. -/
private theorem inv_sqrt_two_sq' :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- The rotation `D(π) = diag(-i, i)`. -/
theorem su2Diag_pi : su2Diag Real.pi = !![-Complex.I, 0; 0, Complex.I] := by
  rw [su2Diag_eq_cos_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp

/-- The rotation `D(-π) = diag(i, -i)`. -/
theorem su2Diag_neg_pi : su2Diag (-Real.pi) = !![Complex.I, 0; 0, -Complex.I] := by
  rw [su2Diag_eq_cos_sin, show -Real.pi / 2 = -(Real.pi / 2) by ring, Real.cos_neg,
    Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp

/-- The Clifford element `H R_{π/2}` maps the axis `a₁ X + a₃ Z` to `a₃ X - a₁ Z`. -/
theorem clifford_conj_axisXZ (a₁ a₃ : ℝ) :
    hadamardFin2 * su2Diag Real.pi * axisXZ a₁ a₃ * (su2Diag (-Real.pi) * hadamardFin2) =
      axisXZPerp a₁ a₃ := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = 1 / 2 := by rw [sq]; exact inv_sqrt_two_sq'
  have hI := Complex.I_sq
  rw [su2Diag_pi, su2Diag_neg_pi, hadamardFin2, axisXZ, axisXZPerp]
  simp only [mul_fin_two]
  refine mat2_eq ?_ ?_ ?_ ?_ <;> ring_nf <;> rw [hI, h] <;> ring

/-- The Clifford element `H D(π)` and `D(-π) H` are inverse to each other. -/
theorem clifford_mul_inv :
    hadamardFin2 * su2Diag Real.pi * (su2Diag (-Real.pi) * hadamardFin2) = 1 := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (su2Diag Real.pi), su2Diag_mul_su2Diag, add_neg_cancel,
    show su2Diag 0 = 1 by rw [su2Diag_eq_rotAxis, zero_div, rotAxis_zero], Matrix.one_mul,
    hadamardFin2_mul_self]

/-- The real rotation `[[p, -q], [q, p]]`. -/
def frame (p q : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![(p : ℂ), -(q : ℂ); q, p]

/-- The conjugate transpose of the real rotation `W = [[p, -q], [q, p]]`. -/
theorem frame_conjTranspose (p q : ℝ) : (frame p q)ᴴ = !![(p : ℂ), q; -(q : ℂ), p] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [frame]

/-- The real rotation `W` is unitary: `W W† = 1`. -/
theorem frame_mul_conjTranspose {p q : ℝ} (h : p ^ 2 + q ^ 2 = 1) :
    frame p q * (frame p q)ᴴ = 1 := by
  have h' : (p : ℂ) ^ 2 + (q : ℂ) ^ 2 = 1 := by exact_mod_cast h
  rw [frame_conjTranspose, frame, mul_fin_two, one_fin_two]
  refine mat2_eq ?_ ?_ ?_ ?_ <;> first | linear_combination h' | ring

/-- The real rotation `W` is unitary: `W† W = 1`. -/
theorem conjTranspose_mul_frame {p q : ℝ} (h : p ^ 2 + q ^ 2 = 1) :
    (frame p q)ᴴ * frame p q = 1 := by
  have h' : (p : ℂ) ^ 2 + (q : ℂ) ^ 2 = 1 := by exact_mod_cast h
  rw [frame_conjTranspose, frame, mul_fin_two, one_fin_two]
  refine mat2_eq ?_ ?_ ?_ ?_ <;> first | linear_combination h' | ring

/-- The real rotation `W` maps `Z` to the axis `A = a₁ X + a₃ Z`. -/
theorem frame_mul_pauliZ {p q a₁ a₃ : ℝ} (h3 : p ^ 2 - q ^ 2 = a₃) (h1 : 2 * p * q = a₁) :
    frame p q * pauliZFin2 * (frame p q)ᴴ = axisXZ a₁ a₃ := by
  have h3' : (p : ℂ) ^ 2 - (q : ℂ) ^ 2 = a₃ := by exact_mod_cast h3
  have h1' : 2 * (p : ℂ) * q = a₁ := by exact_mod_cast h1
  rw [frame_conjTranspose, frame, pauliZFin2, axisXZ, mul_fin_two, mul_fin_two]
  refine mat2_eq ?_ ?_ ?_ ?_
  · linear_combination h3'
  · linear_combination h1'
  · linear_combination h1'
  · linear_combination -h3'

/-- The real rotation `W` maps `X` to the orthogonal axis `B = a₃ X - a₁ Z`. -/
theorem frame_mul_pauliX {p q a₁ a₃ : ℝ} (h3 : p ^ 2 - q ^ 2 = a₃) (h1 : 2 * p * q = a₁) :
    frame p q * pauliXFin2 * (frame p q)ᴴ = axisXZPerp a₁ a₃ := by
  have h3' : (p : ℂ) ^ 2 - (q : ℂ) ^ 2 = a₃ := by exact_mod_cast h3
  have h1' : 2 * (p : ℂ) * q = a₁ := by exact_mod_cast h1
  rw [frame_conjTranspose, frame, pauliXFin2, axisXZPerp, mul_fin_two, mul_fin_two]
  refine mat2_eq ?_ ?_ ?_ ?_
  · linear_combination -h1'
  · linear_combination h3'
  · linear_combination h3'
  · linear_combination h1'

/-- A frame exists for every axis `a₁ X + a₃ Z` with `a₁ ≥ 0`. -/
theorem exists_frame {a₁ a₃ : ℝ} (h : a₁ ^ 2 + a₃ ^ 2 = 1) (ha₁ : 0 ≤ a₁) :
    ∃ p q : ℝ, p ^ 2 + q ^ 2 = 1 ∧ p ^ 2 - q ^ 2 = a₃ ∧ 2 * p * q = a₁ := by
  have h3 : a₃ ^ 2 ≤ 1 := by nlinarith
  have hp : 0 ≤ (1 + a₃) / 2 := by nlinarith [sq_nonneg (a₃ + 1)]
  have hq : 0 ≤ (1 - a₃) / 2 := by nlinarith [sq_nonneg (a₃ - 1)]
  refine ⟨√((1 + a₃) / 2), √((1 - a₃) / 2), ?_, ?_, ?_⟩
  · rw [Real.sq_sqrt hp, Real.sq_sqrt hq]; ring
  · rw [Real.sq_sqrt hp, Real.sq_sqrt hq]; ring
  · rw [mul_assoc, ← Real.sqrt_mul hp, show (1 + a₃) / 2 * ((1 - a₃) / 2) = (a₁ / 2) ^ 2 by
      nlinarith, Real.sqrt_sq (by linarith)]
    ring

/-! ### Universality on one qubit -/

/-- A special unitary `2 × 2` matrix is a product `R_A(α) R_B(β) R_A(γ)` of rotations about two
orthogonal axes `A = a₁ X + a₃ Z` and `B = a₃ X - a₁ Z` with `a₁ ≥ 0` (the Euler decomposition
`Qubit.exists_eq_su2Diag_mul`, transported by a real rotation). -/
theorem exists_eq_rotAxis_mul {a₁ a₃ : ℝ} (h : a₁ ^ 2 + a₃ ^ 2 = 1) (ha₁ : 0 ≤ a₁)
    {V : Matrix (Fin 2) (Fin 2) ℂ} (hV : V ∈ specialUnitaryGroup (Fin 2) ℂ) :
    ∃ α β γ : ℝ, V = rotAxis (axisXZ a₁ a₃) α * rotAxis (axisXZPerp a₁ a₃) β *
      rotAxis (axisXZ a₁ a₃) γ := by
  obtain ⟨p, q, hpq, h3, h1⟩ := exists_frame h ha₁
  set W := frame p q
  have hWW : W * Wᴴ = 1 := frame_mul_conjTranspose hpq
  have hWW' : Wᴴ * W = 1 := conjTranspose_mul_frame hpq
  have hWu : W ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose]; exact hWW
  have hWu' : Wᴴ ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]; exact hWW'
  have hV' : Wᴴ * V * W ∈ specialUnitaryGroup (Fin 2) ℂ := by
    rw [mem_specialUnitaryGroup_iff] at hV ⊢
    refine ⟨mul_mem (mul_mem hWu' hV.1) hWu, ?_⟩
    rw [det_mul, det_mul, hV.2, mul_one, ← det_mul, hWW', det_one]
  obtain ⟨α, β, γ, hE⟩ := exists_eq_su2Diag_mul hV'
  refine ⟨α / 2, β / 2, γ / 2, ?_⟩
  have hVW : V = W * (Wᴴ * V * W) * Wᴴ := by
    simp only [← Matrix.mul_assoc, hWW, Matrix.one_mul]
    rw [Matrix.mul_assoc, hWW, Matrix.mul_one]
  rw [hVW, hE, su2Diag_eq_rotAxis, su2Diag_eq_rotAxis, su2Xrot_eq_rotAxis,
    ← frame_mul_pauliZ h3 h1, ← frame_mul_pauliX h3 h1, ← mul_rotAxis_mul hWW,
    ← mul_rotAxis_mul hWW, ← mul_rotAxis_mul hWW]
  simp only [Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc Wᴴ W, hWW', Matrix.one_mul]

/-- The parameters of the word `T (H T H) T`: the axis `(v X + u sin ψ Z) / σ` for
`u = cos (π/8)`, `v = sin (π/8)`, `ψ = π/4`. -/
private noncomputable def σT : ℝ :=
  √(Real.sin (Real.pi / 8) ^ 2 + Real.cos (Real.pi / 8) ^ 2 * Real.sin (Real.pi / 4) ^ 2)

/-- The axis of the word `T (H T H) T` is nonzero. -/
private theorem σT_sq_pos :
    0 < Real.sin (Real.pi / 8) ^ 2 + Real.cos (Real.pi / 8) ^ 2 * Real.sin (Real.pi / 4) ^ 2 := by
  have : 0 < Real.sin (Real.pi / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  positivity

/-- A unitary `2 × 2` matrix is a phase times a special unitary. -/
theorem exists_eq_smul_of_mem_unitaryGroup {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ unitaryGroup (Fin 2) ℂ) :
    ∃ μ : ℂ, ‖μ‖ = 1 ∧ ∃ V ∈ specialUnitaryGroup (Fin 2) ℂ, U = μ • V := by
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq U.det (n := 2) two_pos
  have hdet : ‖U.det‖ = 1 := CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary hU)
  have hμn : ‖μ‖ = 1 := by
    have h : ‖μ‖ ^ 2 = 1 := by rw [← norm_pow, hμ, hdet]
    nlinarith [norm_nonneg μ]
  have hμ0 : μ ≠ 0 := fun h ↦ by simp [h] at hμn
  have hstar : star μ * μ = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hμn]; simp
  refine ⟨μ, hμn, μ⁻¹ • U, ?_, by rw [smul_smul, mul_inv_cancel₀ hμ0, one_smul]⟩
  rw [mem_specialUnitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [mem_unitaryGroup_iff, star_smul, smul_mul_smul, mem_unitaryGroup_iff.mp hU,
      star_inv₀]
    have : μ⁻¹ * (star μ)⁻¹ = 1 := by rw [← mul_inv, mul_comm, hstar, inv_one]
    rw [this, one_smul]
  · rw [det_smul, Fintype.card_fin, inv_pow, hμ, inv_mul_cancel₀]
    intro h; rw [h] at hdet; simp at hdet

/-- **Universality of `H`, `T` and the phases on one qubit.** A closed submonoid of the `2 × 2`
complex matrices that contains the Hadamard matrix, the gate `T = diag(e^{-iπ/8}, e^{iπ/8})`
and every phase `μ · 1` contains every unitary (Nielsen and Chuang, Section 4.5.2; Gottesman,
Section 6.5; quoted in Trivedi, NAT3045 (2026), Part 3). -/
theorem unitary_mem_of_hadamardFin2 (K : Submonoid (Matrix (Fin 2) (Fin 2) ℂ))
    (hK : IsClosed (K : Set (Matrix (Fin 2) (Fin 2) ℂ))) (hH : hadamardFin2 ∈ K)
    (hT : su2Diag (Real.pi / 4) ∈ K)
    (hph : ∀ μ : ℂ, ‖μ‖ = 1 → μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ K)
    {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ unitaryGroup (Fin 2) ℂ) : U ∈ K := by
  -- powers of `T`
  have hD : ∀ k : ℕ, su2Diag (k * (Real.pi / 4)) ∈ K := by
    intro k
    induction k with
    | zero => simp [su2Diag_eq_rotAxis]
    | succ k ih =>
      have := K.mul_mem ih hT
      rwa [su2Diag_mul_su2Diag, show (k : ℝ) * (Real.pi / 4) + Real.pi / 4 =
        ((k + 1 : ℕ) : ℝ) * (Real.pi / 4) by push_cast; ring] at this
  have hDm : su2Diag (-(Real.pi / 4)) ∈ K := by
    rw [← su2Diag_add_four_pi, show -(Real.pi / 4) + 4 * Real.pi = ((15 : ℕ) : ℝ) *
      (Real.pi / 4) by push_cast; ring]
    exact hD 15
  have hDpi : su2Diag Real.pi ∈ K := by
    rw [show Real.pi = ((4 : ℕ) : ℝ) * (Real.pi / 4) by push_cast; ring]; exact hD 4
  have hDmpi : su2Diag (-Real.pi) ∈ K := by
    rw [← su2Diag_add_four_pi, show -Real.pi + 4 * Real.pi = ((12 : ℕ) : ℝ) *
      (Real.pi / 4) by push_cast; ring]
    exact hD 12
  -- the axis
  set u := Real.cos (Real.pi / 8) with hu
  set v := Real.sin (Real.pi / 8) with hvdef
  set ψ := Real.pi / 4 with hψ
  have huv : u ^ 2 + v ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hσ : 0 < v ^ 2 + u ^ 2 * Real.sin ψ ^ 2 := σT_sq_pos
  set a₁ := v / √(v ^ 2 + u ^ 2 * Real.sin ψ ^ 2)
  set a₃ := u * Real.sin ψ / √(v ^ 2 + u ^ 2 * Real.sin ψ ^ 2)
  set α := Real.arccos (u * Real.cos ψ)
  have hsq : √(v ^ 2 + u ^ 2 * Real.sin ψ ^ 2) ^ 2 = v ^ 2 + u ^ 2 * Real.sin ψ ^ 2 :=
    Real.sq_sqrt hσ.le
  have ha : a₁ ^ 2 + a₃ ^ 2 = 1 := by
    simp only [a₁, a₃, div_pow, hsq]
    field_simp
  have hv : 0 < v := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have ha₁ : 0 ≤ a₁ := div_nonneg hv.le (Real.sqrt_nonneg _)
  set A := axisXZ a₁ a₃
  have hA : A * A = 1 := axisXZ_mul_self ha
  -- the word `T (H T H) T` and its inverse
  have hw : rotAxis A α ∈ K := by
    have hmem := K.mul_mem (K.mul_mem hT (K.mul_mem (K.mul_mem hH hT) hH)) hT
    rw [hadamardFin2_mul_su2Diag_mul, show ψ = 2 * (Real.pi / 8) by rw [hψ]; ring,
      su2Diag_mul_su2Xrot_mul_su2Diag, show 2 * (Real.pi / 8) = ψ by rw [hψ]; ring,
      eq_rotAxis_axisXZ huv hσ] at hmem
    exact hmem
  have hw' : rotAxis A (-α) ∈ K := by
    have hmem := K.mul_mem (K.mul_mem hDm (K.mul_mem (K.mul_mem hH hDm) hH)) hDm
    have huv' : Real.cos (-(Real.pi / 8)) ^ 2 + Real.sin (-(Real.pi / 8)) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    have hσ' : 0 < Real.sin (-(Real.pi / 8)) ^ 2 +
        Real.cos (-(Real.pi / 8)) ^ 2 * Real.sin (2 * (-(Real.pi / 8))) ^ 2 := by
      rw [Real.cos_neg, Real.sin_neg, neg_sq, show 2 * (-(Real.pi / 8)) = -ψ by rw [hψ]; ring,
        Real.sin_neg, neg_sq]
      exact hσ
    rw [hadamardFin2_mul_su2Diag_mul, show -ψ = 2 * (-(Real.pi / 8)) by rw [hψ]; ring,
      su2Diag_mul_su2Xrot_mul_su2Diag, eq_rotAxis_axisXZ huv' hσ'] at hmem
    convert hmem using 1
    rw [← rotAxis_neg_axis]
    simp only [Real.cos_neg, Real.sin_neg, neg_sq, show 2 * (-(Real.pi / 8)) = -ψ by
      rw [hψ]; ring, ← hu, ← hvdef, mul_neg, neg_div, A, axisXZ, α]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [a₁, a₃]
  -- all rotations about `A` and `B`
  have hirr : Irrational (α / (2 * Real.pi)) :=
    irrational_div_two_pi_of_cos_eq (Real.cos_arccos
      (by nlinarith [Real.cos_sq_add_sin_sq ψ, sq_nonneg (u * Real.cos ψ + 1)])
      (by nlinarith [Real.cos_sq_add_sin_sq ψ, sq_nonneg (u * Real.cos ψ - 1)]))
  have hRA : ∀ θ, rotAxis A θ ∈ K := rotAxis_mem_of_irrational K hK hA hirr hw hw'
  have hRB : ∀ θ, rotAxis (axisXZPerp a₁ a₃) θ ∈ K := by
    intro θ
    rw [← clifford_conj_axisXZ, ← mul_rotAxis_mul clifford_mul_inv]
    exact K.mul_mem (K.mul_mem (K.mul_mem hH hDpi) (hRA θ)) (K.mul_mem hDmpi hH)
  -- special unitaries, then unitaries
  have hSU : ∀ V ∈ specialUnitaryGroup (Fin 2) ℂ, V ∈ K := by
    intro V hV
    obtain ⟨α, β, γ, rfl⟩ := exists_eq_rotAxis_mul ha ha₁ hV
    exact K.mul_mem (K.mul_mem (hRA α) (hRB β)) (hRA γ)
  obtain ⟨μ, hμn, V, hV, rfl⟩ := exists_eq_smul_of_mem_unitaryGroup hU
  rw [← smul_one_mul μ V]
  exact K.mul_mem (hph μ hμn) (hSU _ hV)

/-- The identification `Qubit.toFin2` preserves unitarity. -/
theorem toFin2_mem_unitaryGroup {U : Matrix F2 F2 ℂ} (hU : U ∈ unitaryGroup F2 ℂ) :
    toFin2 U ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, ← toFin2_conjTranspose, ← map_mul,
    ← star_eq_conjTranspose, mem_unitaryGroup_iff.mp hU, map_one]

/-- The identification `Qubit.toFin2` is continuous in the inverse direction. -/
theorem continuous_toFin2_symm : Continuous (toFin2.symm : Matrix (Fin 2) (Fin 2) ℂ → _) := by
  change Continuous fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M.submatrix equivFin2 equivFin2
  exact continuous_id.matrix_submatrix _ _

/-- **Universality of `H`, `T` and the phases on one qubit**, for the matrices `Qubit.hadamard`
and `T = Qubit.rot (π/8)` of the library: a closed submonoid of the one-qubit matrices that
contains them and every phase `μ · 1` contains every unitary (Nielsen and Chuang,
Section 4.5.2; Gottesman, Section 6.5; quoted in Trivedi, NAT3045 (2026), Part 3). -/
theorem unitary_mem_of_hadamard_of_tGate (K : Submonoid (Matrix F2 F2 ℂ))
    (hK : IsClosed (K : Set (Matrix F2 F2 ℂ))) (hH : hadamard ∈ K)
    (hT : rot (Real.pi / 8) ∈ K) (hph : ∀ μ : ℂ, ‖μ‖ = 1 → μ • (1 : Matrix F2 F2 ℂ) ∈ K)
    {U : Matrix F2 F2 ℂ} (hU : U ∈ unitaryGroup F2 ℂ) : U ∈ K := by
  let K' : Submonoid (Matrix (Fin 2) (Fin 2) ℂ) :=
    K.comap (toFin2.symm : Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℂ] Matrix F2 F2 ℂ).toMonoidHom
  have hK' : IsClosed (K' : Set (Matrix (Fin 2) (Fin 2) ℂ)) := hK.preimage continuous_toFin2_symm
  have hmem : ∀ M, M ∈ K' ↔ toFin2.symm M ∈ K := fun _ ↦ Iff.rfl
  have hU' : toFin2 U ∈ unitaryGroup (Fin 2) ℂ := toFin2_mem_unitaryGroup hU
  have key := unitary_mem_of_hadamardFin2 K' hK'
    (by rw [hmem, ← toFin2_hadamard, AlgEquiv.symm_apply_apply]; exact hH)
    (by rw [hmem, show Real.pi / 4 = 2 * (Real.pi / 8) by ring, ← toFin2_rot,
      AlgEquiv.symm_apply_apply]; exact hT)
    (fun μ hμ ↦ by rw [hmem, map_smul, map_one]; exact hph μ hμ) hU'
  rwa [hmem, AlgEquiv.symm_apply_apply] at key

end Qubit
