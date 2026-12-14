/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Distillation
import FTQCLean.Codes.Quantum.Small
import FTQCLean.FT.LogicalClifford

/-!
# Every transversal gate of the 7-qubit code is a Clifford gate

Gottesman shows (Section 11.3) that the 7-qubit code has a transversal implementation of every
logical Clifford gate, and states that "this is the full list of transversal gate gadgets for the
7-qubit code" (p. 185; also Section 11.5.3: "for the 7-qubit code, there are no more transversal
gates"). This file proves the single-block form of that statement for arbitrary product
unitaries: if `U = U₀ ⊗ U₁ ⊗ ⋯ ⊗ U₆` (each `Uⱼ` an arbitrary `2 × 2` unitary, not necessarily
all equal and not assumed Clifford) maps the code space of the 7-qubit code onto itself, then
every `Uⱼ` is a single-qubit Clifford unitary (it maps Pauli matrices to Pauli matrices up to a
phase), so `U` is a Clifford unitary whose action on the Pauli group preserves the stabilizer,
and it performs a logical Clifford gate on the encoded qubit.

## The argument

Let `Π` be the projector onto the code space and `g = Z^a` a weight-`4` stabilizer, `a` a row of
the Hamming check matrix with support `A`. Since `U` preserves the code space,
`V = U g U†` fixes every codeword, so `tr (V Π) = tr Π = 2`. Here `V = ⨂_{j ∈ A} ρⱼ ⊗ 1` with
`ρⱼ = Uⱼ Z Uⱼ†`, a traceless Hermitian involution, `ρⱼ = zⱼ Z + xⱼ X + yⱼ Y` with
`xⱼ² + yⱼ² + zⱼ² = 1`. Expanding `Π = 2⁻⁶ ∑_{s ∈ S} s`, only the stabilizer elements supported
exactly on `A`, namely `X^a`, `Z^a` and `X^a Z^a = Y^a`, contribute, and
`tr (V Π) = 2 (∏_{j ∈ A} xⱼ + ∏_{j ∈ A} yⱼ + ∏_{j ∈ A} zⱼ)`. Hence the three products add up to
`1`. By the inequality of arithmetic and geometric means,
`∏_{j ∈ A} tⱼ ≤ ¼ ∑_{j ∈ A} tⱼ⁴`, so
`1 ≤ ¼ ∑_{j ∈ A} (xⱼ⁴ + yⱼ⁴ + zⱼ⁴) ≤ ¼ ∑_{j ∈ A} (xⱼ² + yⱼ² + zⱼ²)² = 1`, and equality forces
each Bloch vector `(xⱼ, yⱼ, zⱼ)` to be a signed unit vector: `Uⱼ Z Uⱼ† ∈ {±X, ±Y, ±Z}`.
The same argument with `X^a` gives `Uⱼ X Uⱼ† ∈ {±X, ±Y, ±Z}`; the three rows of the check matrix
cover all seven qubits.

What is *not* covered: multi-block transversal gates (a gate `W` on the `j`-th qubits of several
blocks), and non-unitary gadgets.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Sections 11.3 (p. 185) and 11.5.3 (p. 190).

## Main definitions

* `SteaneTransversal.IsPhasedPauli M`: `M = i^k X^x Z^z` for some `k`, `x`, `z`.
* `SteaneTransversal.IsCliffordMat U`: `U (X^x Z^z) U†` is a phased Pauli matrix for all `x, z`.

## Main statements

* `SteaneTransversal.amgm_four`: the arithmetic-geometric mean step for four Bloch vectors.
* `SteaneTransversal.isPhasedPauli_conj_xzMat`: `Uⱼ X Uⱼ†` and `Uⱼ Z Uⱼ†` are phased Pauli
  matrices when `⨂ Uⱼ` preserves the code space.
* `SteaneTransversal.isCliffordMat_of_map_codeSpace`: each factor of a code-preserving product
  unitary is a single-qubit Clifford.
* `SteaneTransversal.piKron_mem_clifford`: the product unitary is a Clifford unitary.
* `SteaneTransversal.mapAut_code_eq`: its action on the Pauli group preserves the stabilizer.
* `SteaneTransversal.exists_logical_clifford`: it acts on the code space as a logical Clifford
  gate.
-/

open Matrix Finset MagicTwirl Pauli

namespace SteaneTransversal

attribute [local simp] F2_one_add_one F2_val_one F2_one_ne_zero F2_zero_ne_one

/-! ### Single-qubit facts -/

/-- A `2 × 2` matrix is a *phased Pauli matrix* if it is `i^k X^x Z^z`. -/
def IsPhasedPauli (M : Matrix F2 F2 ℂ) : Prop :=
  ∃ (k : ZMod 4) (x z : F2), M = phaseChar k • xzMat x z

/-- A `2 × 2` matrix `U` is a *single-qubit Clifford* if `U P U†` is a phased Pauli matrix for
every Pauli matrix `P = X^x Z^z`. -/
def IsCliffordMat (U : Matrix F2 F2 ℂ) : Prop :=
  ∀ x z : F2, IsPhasedPauli (U * xzMat x z * Uᴴ)

theorem xzMat_zero_zero : xzMat 0 0 = 1 := by
  ext t s
  rcases F2_cases t with rfl | rfl <;> rcases F2_cases s with rfl | rfl <;> simp [xzMat_apply]

theorem xzMat_mul (x z x' z' : F2) :
    xzMat x z * xzMat x' z' = phaseChar (2 * (z * x').val) • xzMat (x + x') (z + z') := by
  ext t s
  simp only [Matrix.mul_apply, sum_F2, xzMat_apply, Matrix.smul_apply, smul_eq_mul]
  rcases F2_cases x with rfl | rfl <;> rcases F2_cases z with rfl | rfl <;>
    rcases F2_cases x' with rfl | rfl <;> rcases F2_cases z' with rfl | rfl <;>
    rcases F2_cases t with rfl | rfl <;> rcases F2_cases s with rfl | rfl <;>
    simp [phaseChar_apply, show ZMod.val (2 : ZMod 4) = 2 from rfl, Complex.I_sq]

theorem xzMat_conjTranspose_of_mul_eq_zero {x z : F2} (h : x * z = 0) :
    (xzMat x z)ᴴ = xzMat x z := by
  ext t s
  rcases F2_cases x with rfl | rfl <;> rcases F2_cases z with rfl | rfl <;>
    rcases F2_cases t with rfl | rfl <;> rcases F2_cases s with rfl | rfl <;>
    simp_all [xzMat_apply]

theorem xzMat_mul_self_of_mul_eq_zero {x z : F2} (h : x * z = 0) :
    xzMat x z * xzMat x z = 1 := by
  rw [xzMat_mul, ← xzMat_zero_zero, mul_comm z x, h]
  simp [CharTwo.add_self_eq_zero]

theorem trace_xzMat (x z : F2) : (xzMat x z).trace = if x = 0 ∧ z = 0 then 2 else 0 := by
  simp only [Matrix.trace, Matrix.diag, sum_F2, xzMat_apply]
  rcases F2_cases x with rfl | rfl <;> rcases F2_cases z with rfl | rfl <;>
    simp
  norm_num

theorem isPhasedPauli_mul {M N : Matrix F2 F2 ℂ} (hM : IsPhasedPauli M) (hN : IsPhasedPauli N) :
    IsPhasedPauli (M * N) := by
  obtain ⟨k, x, z, rfl⟩ := hM
  obtain ⟨k', x', z', rfl⟩ := hN
  refine ⟨k + k' + 2 * (z * x').val, x + x', z + z', ?_⟩
  rw [Matrix.smul_mul, Matrix.mul_smul, xzMat_mul, smul_smul, smul_smul, AddChar.map_add_eq_mul,
    AddChar.map_add_eq_mul]

/-- Conjugation by a unitary of the matrices `X` and `Z` determines the conjugation of all Pauli
matrices: if `U X U†` and `U Z U†` are phased Pauli matrices, `U` is a single-qubit Clifford. -/
theorem isCliffordMat_of_X_Z {U : Matrix F2 F2 ℂ} (hU : Uᴴ * U = 1)
    (hX : IsPhasedPauli (U * xzMat 1 0 * Uᴴ)) (hZ : IsPhasedPauli (U * xzMat 0 1 * Uᴴ)) :
    IsCliffordMat U := by
  have h1 : IsPhasedPauli (U * xzMat 0 0 * Uᴴ) := ⟨0, 0, 0, by
    rw [xzMat_zero_zero, Matrix.mul_one, mul_eq_one_comm.1 hU, AddChar.map_zero_eq_one,
      one_smul]⟩
  have hsplit : ∀ x z : F2, U * xzMat x z * Uᴴ = (U * xzMat x 0 * Uᴴ) * (U * xzMat 0 z * Uᴴ) := by
    intro x z
    have : xzMat x z = xzMat x 0 * xzMat 0 z := by rw [xzMat_mul]; simp
    rw [this]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
  intro x z
  rw [hsplit]
  refine isPhasedPauli_mul ?_ ?_
  · rcases F2_cases x with rfl | rfl
    · exact h1
    · exact hX
  · rcases F2_cases z with rfl | rfl
    · exact h1
    · exact hZ

/-! ### Traceless Hermitian involutions: Bloch vectors -/

section Bloch

variable {ρ : Matrix F2 F2 ℂ}

/-- The `Z` component of the Bloch vector. -/
noncomputable def blochZ (ρ : Matrix F2 F2 ℂ) : ℝ := (ρ 0 0).re
/-- The `X` component of the Bloch vector. -/
noncomputable def blochX (ρ : Matrix F2 F2 ℂ) : ℝ := (ρ 0 1).re
/-- The `Y` component of the Bloch vector. -/
noncomputable def blochY (ρ : Matrix F2 F2 ℂ) : ℝ := (ρ 0 1).im

/-- The entries of a traceless Hermitian matrix. -/
theorem entries_of_hermitian (hH : ρᴴ = ρ) (htr : ρ.trace = 0) :
    ρ 0 0 = blochZ ρ ∧ ρ 1 1 = -blochZ ρ ∧ ρ 0 1 = blochX ρ + blochY ρ * Complex.I ∧
      ρ 1 0 = blochX ρ - blochY ρ * Complex.I := by
  have h00 : star (ρ 0 0) = ρ 0 0 := by
    have := congrFun (congrFun hH 0) 0
    simpa [Matrix.conjTranspose_apply] using this
  have h10 : star (ρ 0 1) = ρ 1 0 := by
    have := congrFun (congrFun hH 1) 0
    simpa [Matrix.conjTranspose_apply] using this
  have htr' : ρ 0 0 + ρ 1 1 = 0 := by
    simpa [Matrix.trace, sum_F2] using htr
  have hre : ρ 0 0 = blochZ ρ := by
    apply Complex.ext
    · simp [blochZ]
    · have := congrArg Complex.im h00
      simp at this
      simp [blochZ]
      linarith
  have h11 : ρ 1 1 = -(blochZ ρ : ℂ) := by rw [← hre]; linear_combination htr'
  refine ⟨hre, h11, Complex.ext (by simp [blochX]) (by simp [blochY]), ?_⟩
  rw [← h10]
  apply Complex.ext <;> simp [blochX, blochY]

theorem trace_mul_xzMat (hH : ρᴴ = ρ) (htr : ρ.trace = 0) :
    (ρ * xzMat 0 1).trace = 2 * blochZ ρ ∧ (ρ * xzMat 1 0).trace = 2 * blochX ρ ∧
      (ρ * xzMat 1 1).trace = 2 * blochY ρ * Complex.I := by
  obtain ⟨h00, h11, h01, h10⟩ := entries_of_hermitian hH htr
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, sum_F2, xzMat_apply]
    simp [h00, h11, h01, h10]
    ring

theorem bloch_norm (hH : ρᴴ = ρ) (htr : ρ.trace = 0) (hsq : ρ * ρ = 1) :
    blochX ρ ^ 2 + blochY ρ ^ 2 + blochZ ρ ^ 2 = 1 := by
  obtain ⟨h00, h11, h01, h10⟩ := entries_of_hermitian hH htr
  have h := congrFun (congrFun hsq 0) 0
  simp only [Matrix.mul_apply, sum_F2, Matrix.one_apply_eq] at h
  rw [h00, h01, h10] at h
  have hr := congrArg Complex.re h
  simp at hr
  nlinarith [hr]

theorem eq_bloch (hH : ρᴴ = ρ) (htr : ρ.trace = 0) :
    ρ = (blochZ ρ : ℂ) • xzMat 0 1 + (blochX ρ : ℂ) • xzMat 1 0 +
      (-(blochY ρ : ℂ) * Complex.I) • xzMat 1 1 := by
  obtain ⟨h00, h11, h01, h10⟩ := entries_of_hermitian hH htr
  ext t s
  rcases F2_cases t with rfl | rfl <;> rcases F2_cases s with rfl | rfl <;>
    simp [xzMat_apply, h00, h11, h01, h10]
  ring

/-- A traceless Hermitian matrix whose Bloch vector has at most one nonzero component of square
`1` is a phased Pauli matrix. -/
theorem isPhasedPauli_of_bloch (hH : ρᴴ = ρ) (htr : ρ.trace = 0) (hsq : ρ * ρ = 1)
    (hxy : blochX ρ ^ 2 * blochY ρ ^ 2 = 0) (hyz : blochY ρ ^ 2 * blochZ ρ ^ 2 = 0)
    (hxz : blochX ρ ^ 2 * blochZ ρ ^ 2 = 0) : IsPhasedPauli ρ := by
  have hn := bloch_norm hH htr hsq
  have he := eq_bloch hH htr
  set a := blochX ρ
  set b := blochY ρ
  set c := blochZ ρ
  have sign : ∀ r : ℝ, r ^ 2 = 1 → ∃ k : ZMod 4, (r : ℂ) = phaseChar (2 * k) := by
    intro r hr
    have h : (r - 1) * (r + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.1 h with h | h
    · exact ⟨0, by rw [show r = 1 by linarith]; simp⟩
    · exact ⟨1, by rw [show r = -1 by linarith]; simp⟩
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · have hc : c ^ 2 = 1 := by rw [ha, hb] at hn; linarith
      obtain ⟨k, hk⟩ := sign c hc
      exact ⟨2 * k, 0, 1, by rw [he, ha, hb]; simp [hk]⟩
    · have hc : c = 0 := by
        have : c ^ 2 = 0 := by
          have := mul_eq_zero.1 hyz
          rcases this with h | h
          · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) hb
          · exact h
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
      have hb1 : b ^ 2 = 1 := by rw [ha, hc] at hn; linarith
      obtain ⟨k, hk⟩ := sign b hb1
      refine ⟨2 * k + 3, 1, 1, ?_⟩
      rw [he, ha, hc, AddChar.map_add_eq_mul, ← hk, phaseChar_apply,
        show ZMod.val (3 : ZMod 4) = 3 from rfl, Complex.I_pow_three]
      simp
  · have hb : b = 0 := by
      rcases mul_eq_zero.1 hxy with h | h
      · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) ha
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
    have hc : c = 0 := by
      rcases mul_eq_zero.1 hxz with h | h
      · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) ha
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
    have ha1 : a ^ 2 = 1 := by rw [hb, hc] at hn; linarith
    obtain ⟨k, hk⟩ := sign a ha1
    exact ⟨2 * k, 1, 0, by rw [he, hb, hc]; simp [hk]⟩

end Bloch

/-! ### The arithmetic-geometric mean step -/

theorem amgm_four_le (x₁ x₂ x₃ x₄ : ℝ) :
    x₁ * x₂ * x₃ * x₄ ≤ (x₁ ^ 4 + x₂ ^ 4 + x₃ ^ 4 + x₄ ^ 4) / 4 := by
  nlinarith [sq_nonneg (x₁ * x₂ - x₃ * x₄), sq_nonneg (x₁ ^ 2 - x₂ ^ 2),
    sq_nonneg (x₃ ^ 2 - x₄ ^ 2)]

/-- **Four Bloch vectors whose coordinate products add up to `1`.** If `(uⱼ, vⱼ, wⱼ)` are unit
vectors for `j ∈ A`, `#A = 4`, and `∏ uⱼ + ∏ vⱼ + ∏ wⱼ = 1`, then each `(uⱼ, vⱼ, wⱼ)` has at
most one nonzero coordinate. -/
theorem amgm_four {ι : Type*} {A : Finset ι} (hA : #A = 4) (u v w : ι → ℝ)
    (hn : ∀ j ∈ A, u j ^ 2 + v j ^ 2 + w j ^ 2 = 1)
    (hs : ∏ j ∈ A, u j + ∏ j ∈ A, v j + ∏ j ∈ A, w j = 1) :
    ∀ j ∈ A, u j ^ 2 * v j ^ 2 = 0 ∧ v j ^ 2 * w j ^ 2 = 0 ∧ u j ^ 2 * w j ^ 2 = 0 := by
  classical
  -- the defect `m j = u²v² + v²w² + u²w² ≥ 0` satisfies `u⁴ + v⁴ + w⁴ = 1 - 2 m j`
  set m : ι → ℝ := fun j => u j ^ 2 * v j ^ 2 + v j ^ 2 * w j ^ 2 + u j ^ 2 * w j ^ 2
  have hm0 : ∀ j, 0 ≤ m j := fun j => by positivity
  have hfour : ∀ j ∈ A, u j ^ 4 + v j ^ 4 + w j ^ 4 = 1 - 2 * m j := by
    intro j hj
    have := hn j hj
    have h2 : (u j ^ 2 + v j ^ 2 + w j ^ 2) ^ 2 = 1 := by rw [this]; norm_num
    simp only [m]
    nlinarith [h2]
  obtain ⟨j₁, B, hj₁, rfl, hB⟩ := card_eq_succ.1 hA
  obtain ⟨j₂, j₃, j₄, h23, h24, h34, rfl⟩ := card_eq_three.1 hB
  simp only [mem_insert, mem_singleton, not_or] at hj₁
  obtain ⟨h12, h13, h14⟩ := hj₁
  have hprod : ∀ f : ι → ℝ, ∏ j ∈ (insert j₁ {j₂, j₃, j₄} : Finset ι), f j =
      f j₁ * f j₂ * f j₃ * f j₄ := by
    intro f
    rw [prod_insert (by simp [h12, h13, h14]), prod_insert (by simp [h23, h24]),
      prod_pair h34]
    ring
  rw [hprod, hprod, hprod] at hs
  have e₁ := hfour j₁ (by simp)
  have e₂ := hfour j₂ (by simp)
  have e₃ := hfour j₃ (by simp)
  have e₄ := hfour j₄ (by simp)
  have a1 := amgm_four_le (u j₁) (u j₂) (u j₃) (u j₄)
  have a2 := amgm_four_le (v j₁) (v j₂) (v j₃) (v j₄)
  have a3 := amgm_four_le (w j₁) (w j₂) (w j₃) (w j₄)
  have hsum : m j₁ + m j₂ + m j₃ + m j₄ ≤ 0 := by linarith
  have hz : ∀ j ∈ (insert j₁ {j₂, j₃, j₄} : Finset ι), m j = 0 := by
    have := hm0 j₁; have := hm0 j₂; have := hm0 j₃; have := hm0 j₄
    intro j hj
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> linarith
  intro j hj
  have hmj := hz j hj
  simp only [m] at hmj
  have p1 : 0 ≤ u j ^ 2 * v j ^ 2 := by positivity
  have p2 : 0 ≤ v j ^ 2 * w j ^ 2 := by positivity
  have p3 : 0 ≤ u j ^ 2 * w j ^ 2 := by positivity
  exact ⟨by linarith, by linarith, by linarith⟩

/-! ### Product operators and stabilizer projectors -/

section General

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A product of scalar multiples is the product of the scalars times the product. -/
theorem piKron_smul (c : ι → ℂ) (K : ι → Matrix F2 F2 ℂ) :
    piKronecker (fun j => c j • K j) = (∏ j, c j) • piKronecker K := by
  ext t s
  simp only [piKronecker_apply, Matrix.smul_apply, smul_eq_mul, prod_mul_distrib]

/-- Conjugating a Pauli matrix by a product operator. -/
theorem piKron_mul_toMatrix_mul (U : ι → Matrix F2 F2 ℂ) (P : Pauli ι) :
    piKronecker U * toMatrix P * (piKronecker U)ᴴ =
      phaseChar P.phase • piKronecker fun j => U j * xzMat (P.x j) (P.z j) * (U j)ᴴ := by
  rw [FaceDistillation.toMatrix_eq_smul_piKronecker, Matrix.mul_smul, Matrix.smul_mul,
    conjTranspose_piKronecker, piKronecker_mul, piKronecker_mul]

/-- If `W` maps the code space onto itself, then for every stabilizer element `g` the operator
`W g W†` fixes the code space pointwise: `W g W† Π = Π`. -/
theorem conj_mul_projMatrix {S : StabCode ι} {W : Matrix (ι → F2) (ι → F2) ℂ} (hW : Wᴴ * W = 1)
    (hmap : S.codeSpace.map W.mulVecLin = S.codeSpace) {g : Pauli ι} (hg : g ∈ S) :
    W * toMatrix g * Wᴴ * S.codeSpace.projMatrix = S.codeSpace.projMatrix := by
  refine Matrix.mulVecLin_injective (LinearMap.ext fun ψ => ?_)
  simp only [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
  have hφ : S.codeSpace.projMatrix *ᵥ ψ ∈ S.codeSpace.map W.mulVecLin := by
    rw [hmap]
    exact S.codeSpace.projMatrix_mulVec_mem ψ
  obtain ⟨χ, hχ, hχeq⟩ := Submodule.mem_map.1 hφ
  rw [Matrix.mulVecLin_apply] at hχeq
  have hback : Wᴴ *ᵥ (W *ᵥ χ) = χ := by rw [Matrix.mulVec_mulVec, hW, Matrix.one_mulVec]
  rw [← hχeq, hback, StabCode.mem_codeSpace.1 hχ g hg]

open Classical in
/-- The elements of a stabilizer, as a finite set (irreducible, so that membership is never
evaluated by unfolding). -/
@[irreducible] noncomputable def stabFinset (S : StabCode ι) : Finset (Pauli ι) :=
  univ.filter (· ∈ S)

open Classical in
theorem stabFinset_def (S : StabCode ι) : stabFinset S = univ.filter (· ∈ S) := by
  rw [stabFinset]

theorem mem_stabFinset {S : StabCode ι} {P : Pauli ι} : P ∈ stabFinset S ↔ P ∈ S := by
  classical
  simp [stabFinset_def]

/-- The trace against the code-space projector is the average over the stabilizer. -/
theorem trace_mul_projMatrix (S : StabCode ι) (M : Matrix (ι → F2) (ι → F2) ℂ) :
    (M * S.codeSpace.projMatrix).trace =
      (Nat.card S : ℂ)⁻¹ * ∑ P ∈ stabFinset S, (M * toMatrix P).trace := by
  classical
  rw [stabFinset_def, ← StabCode.projector_eq_projMatrix, StabCode.projector, Matrix.mul_smul,
    Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]

end General

/-! ### The 7-qubit code -/

section Steane

open Hamming743

/-- The `i`-th row of the Hamming check matrix, a weight-`4` stabilizer vector. -/
abbrev row (i : Fin 3) : Fin 7 → F2 := checkMatrix i

theorem row_mem_dual (i : Fin 3) : row i ∈ code.dual := by
  rw [dual_code]
  exact LinearCode.row_mem_ofGenerator checkMatrix i

theorem card_row_eq_one (i : Fin 3) : #{j | row i j = 1} = 4 := by
  revert i
  decide

theorem card_row_ne_one (i : Fin 3) : #{j | ¬ row i j = 1} = 3 := by
  revert i
  decide

theorem exists_row_eq_one (j : Fin 7) : ∃ i, row i j = 1 := by
  revert j
  decide

theorem exists_row_eq_one' (i : Fin 3) : ∃ j, row i j = 1 := by
  revert i
  decide

/-- A codeword of the `[7, 3, 4]` code supported in the support of a row is `0` or that row. -/
theorem eq_zero_or_eq_row {i : Fin 3} {x : Fin 7 → F2} (hx : x ∈ code.dual)
    (hsupp : ∀ j, row i j = 0 → x j = 0) : x = 0 ∨ x = row i := by
  rw [dual_code, LinearCode.mem_ofGenerator] at hx
  obtain ⟨c, rfl⟩ := hx
  revert i c
  decide

theorem mem_code_iff {P : Pauli (Fin 7)} :
    P ∈ Steane713.code ↔ P.x ∈ code.dual ∧ P.z ∈ code.dual ∧ P.phase = 0 :=
  Iff.rfl

/-- The stabilizer elements `X^{x₀ a} Z^{z₀ a}` built on a row `a`. -/
def rowPauli (i : Fin 3) (x₀ z₀ : F2) : Pauli (Fin 7) :=
  ⟨fun j => x₀ * row i j, fun j => z₀ * row i j, 0⟩

theorem rowPauli_mem (i : Fin 3) (x₀ z₀ : F2) : rowPauli i x₀ z₀ ∈ Steane713.code := by
  refine mem_code_iff.2 ⟨?_, ?_, rfl⟩
  · exact (code.dual.smul_mem x₀ (row_mem_dual i) : _)
  · exact (code.dual.smul_mem z₀ (row_mem_dual i) : _)

variable {U : Fin 7 → Matrix F2 F2 ℂ}

/-- The factors of `U g U†` for `g = rowPauli i sx sz`. -/
theorem factor_eq (hU : ∀ j, U j * (U j)ᴴ = 1) (i : Fin 3) (sx sz : F2) (j : Fin 7) :
    U j * xzMat (sx * row i j) (sz * row i j) * (U j)ᴴ =
      if row i j = 1 then U j * xzMat sx sz * (U j)ᴴ else 1 := by
  rcases F2_cases (row i j) with h | h <;> rw [h]
  · simp [xzMat_zero_zero, hU j]
  · simp

/-- The trace of a factor against a Pauli matrix built on the same row. -/
theorem trace_factor_mul (hU : ∀ j, U j * (U j)ᴴ = 1) (i : Fin 3) (sx sz x₀ z₀ : F2)
    (j : Fin 7) :
    ((U j * xzMat (sx * row i j) (sz * row i j) * (U j)ᴴ) *
        xzMat (x₀ * row i j) (z₀ * row i j)).trace =
      if row i j = 1 then ((U j * xzMat sx sz * (U j)ᴴ) * xzMat x₀ z₀).trace else 2 := by
  rw [factor_eq hU]
  rcases F2_cases (row i j) with h | h <;> rw [h]
  · simp [xzMat_zero_zero, Matrix.trace_one]
  · simp

/-- The only stabilizer elements `P` for which `tr (⨂ ρⱼ · P)` can be nonzero, with
`ρⱼ = Uⱼ X^{sx aⱼ} Z^{sz aⱼ} Uⱼ†` for a row `a`, are `X^a`, `Z^a` and `X^a Z^a`. -/
theorem eq_rowPauli_of_prod_ne_zero (hU : ∀ j, (U j)ᴴ * U j = 1) (hU' : ∀ j, U j * (U j)ᴴ = 1)
    (i : Fin 3) {sx sz : F2} (hs : ¬ (sx = 0 ∧ sz = 0)) {P : Pauli (Fin 7)}
    (hP : P ∈ Steane713.code)
    (hne : ∀ j, ((U j * xzMat (sx * row i j) (sz * row i j) * (U j)ᴴ) *
      xzMat (P.x j) (P.z j)).trace ≠ 0) :
    P = rowPauli i 1 0 ∨ P = rowPauli i 0 1 ∨ P = rowPauli i 1 1 := by
  obtain ⟨hx, hz, hph⟩ := mem_code_iff.1 hP
  -- off the support of the row, the factors are `1`, forcing `P` to vanish there
  have hoff : ∀ j, row i j = 0 → P.x j = 0 ∧ P.z j = 0 := by
    intro j hj
    have h1 := hne j
    rw [hj, mul_zero, mul_zero, xzMat_zero_zero, Matrix.mul_one, hU', Matrix.one_mul,
      trace_xzMat] at h1
    by_contra h2
    exact h1 (ite_eq_right_iff.2 fun h => absurd h h2)
  have hPeq : ∀ x₀ z₀ : F2, P.x = (fun j => x₀ * row i j) → P.z = (fun j => z₀ * row i j) →
      P = rowPauli i x₀ z₀ := fun x₀ z₀ h1 h2 => by
    cases P
    simp only at h1 h2 hph
    subst h1 h2 hph
    rfl
  have hz' : ∀ v : Fin 7 → F2, v = 0 → v = fun j => 0 * row i j := fun v hv => by
    rw [hv]; funext j; simp
  have ho' : ∀ v : Fin 7 → F2, v = row i → v = fun j => 1 * row i j := fun v hv => by
    rw [hv]; funext j; simp
  rcases eq_zero_or_eq_row hx (fun j hj => (hoff j hj).1) with hx0 | hxa <;>
    rcases eq_zero_or_eq_row hz (fun j hj => (hoff j hj).2) with hz0 | hza
  · -- `P = 1`: the factors on the support are traceless
    obtain ⟨j, hj⟩ := exists_row_eq_one' i
    have h1 := hne j
    rw [hx0, hz0, hj, mul_one, mul_one] at h1
    simp only [Pi.zero_apply, xzMat_zero_zero, Matrix.mul_one] at h1
    rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, trace_xzMat,
      ite_eq_right_iff.2 fun h => absurd h hs] at h1
    exact absurd rfl h1
  · exact Or.inr (Or.inl (hPeq 0 1 (hz' _ hx0) (ho' _ hza)))
  · exact Or.inl (hPeq 1 0 (ho' _ hxa) (hz' _ hz0))
  · exact Or.inr (Or.inr (hPeq 1 1 (ho' _ hxa) (ho' _ hza)))

theorem rowPauli_ne (i : Fin 3) {x₀ z₀ x₁ z₁ : F2} (h : x₀ ≠ x₁ ∨ z₀ ≠ z₁) :
    rowPauli i x₀ z₀ ≠ rowPauli i x₁ z₁ := by
  intro heq
  obtain ⟨j, hj⟩ := exists_row_eq_one' i
  have h1 := congrFun (congrArg GenPauli.x heq) j
  have h2 := congrFun (congrArg GenPauli.z heq) j
  simp only [rowPauli, hj, mul_one] at h1 h2
  rcases h with h | h
  · exact h h1
  · exact h h2

/-- The trace of `⨂ ρⱼ` against `X^{x₀ a} Z^{z₀ a}`: `8 ∏_{j ∈ A} tr (ρ'ⱼ X^{x₀} Z^{z₀})`. -/
theorem trace_piKron_mul_rowPauli (hU' : ∀ j, U j * (U j)ᴴ = 1) (i : Fin 3) (sx sz x₀ z₀ : F2) :
    (piKronecker (fun j => U j * xzMat (sx * row i j) (sz * row i j) * (U j)ᴴ) *
        toMatrix (rowPauli i x₀ z₀)).trace =
      (∏ j ∈ {j | row i j = 1}, ((U j * xzMat sx sz * (U j)ᴴ) * xzMat x₀ z₀).trace) * 8 := by
  rw [FaceDistillation.trace_piKronecker_mul_toMatrix]
  simp only [rowPauli, AddChar.map_zero_eq_one, one_mul]
  rw [prod_congr rfl fun j _ => trace_factor_mul hU' i sx sz x₀ z₀ j, prod_ite, prod_const,
    card_row_ne_one]
  norm_num

/-- **The key trace identity.** If `⨂ Uⱼ` maps the code space of the 7-qubit code onto itself,
then for every row `a` of the check matrix (support `A`) and `σ = X^{sx} Z^{sz} ≠ 1`, writing
`ρⱼ = Uⱼ σ Uⱼ†`:
`∏_{j ∈ A} tr (ρⱼ X) + ∏_{j ∈ A} tr (ρⱼ Z) + ∏_{j ∈ A} tr (ρⱼ X Z) = 16`. -/
theorem sum_prod_trace_eq (hU : ∀ j, (U j)ᴴ * U j = 1)
    (hmap : Steane713.code.codeSpace.map (piKronecker U).mulVecLin = Steane713.code.codeSpace)
    (i : Fin 3) {sx sz : F2} (hs : ¬ (sx = 0 ∧ sz = 0)) :
    ∏ j ∈ {j | row i j = 1}, ((U j * xzMat sx sz * (U j)ᴴ) * xzMat 1 0).trace +
        ∏ j ∈ {j | row i j = 1}, ((U j * xzMat sx sz * (U j)ᴴ) * xzMat 0 1).trace +
        ∏ j ∈ {j | row i j = 1}, ((U j * xzMat sx sz * (U j)ᴴ) * xzMat 1 1).trace = 16 := by
  have hU' : ∀ j, U j * (U j)ᴴ = 1 := fun j => mul_eq_one_comm.1 (hU j)
  have hW : (piKronecker U)ᴴ * piKronecker U = 1 := by
    rw [conjTranspose_piKronecker, piKronecker_mul]
    simp only [hU]
    exact piKronecker_one
  -- `U g U† = ⨂ ρⱼ` fixes the code space
  have hV : piKronecker U * toMatrix (rowPauli i sx sz) * (piKronecker U)ᴴ =
      piKronecker (fun j => U j * xzMat (sx * row i j) (sz * row i j) * (U j)ᴴ) := by
    rw [piKron_mul_toMatrix_mul]
    simp [rowPauli]
  have hfix := conj_mul_projMatrix hW hmap (rowPauli_mem i sx sz)
  rw [hV] at hfix
  have htr : (piKronecker (fun j => U j * xzMat (sx * row i j) (sz * row i j) * (U j)ᴴ) *
      Steane713.code.codeSpace.projMatrix).trace = 2 := by
    rw [hfix, Submodule.trace_projMatrix, StabCode.finrank_codeSpace, Steane713.numLogical_code]
    norm_num
  rw [trace_mul_projMatrix, StabCode.card_eq, Steane713.rank_code] at htr
  -- only the three stabilizer elements supported exactly on the row contribute
  have hT : ({rowPauli i 1 0, rowPauli i 0 1, rowPauli i 1 1} : Finset (Pauli (Fin 7))) ⊆
      stabFinset Steane713.code := by
    intro P hP
    simp only [mem_insert, mem_singleton] at hP
    rcases hP with h | h | h <;> rw [h] <;> exact mem_stabFinset.2 (rowPauli_mem _ _ _)
  have hzero : ∀ P ∈ stabFinset Steane713.code,
      P ∉ ({rowPauli i 1 0, rowPauli i 0 1, rowPauli i 1 1} : Finset _) →
        (piKronecker (fun j => U j * xzMat (sx * row i j) (sz * row i j) * (U j)ᴴ) *
          toMatrix P).trace = 0 := by
    intro P hP hPT
    have hP' := mem_stabFinset.1 hP
    by_contra hne
    rw [FaceDistillation.trace_piKronecker_mul_toMatrix, (mem_code_iff.1 hP').2.2,
      AddChar.map_zero_eq_one, one_mul] at hne
    have h := eq_rowPauli_of_prod_ne_zero hU hU' i hs hP' fun j =>
      prod_ne_zero_iff.1 hne j (mem_univ j)
    simp only [mem_insert, mem_singleton] at hPT
    exact hPT h
  rw [← sum_subset hT hzero] at htr
  rw [sum_insert (by simp only [mem_insert, mem_singleton, not_or]; exact
      ⟨rowPauli_ne i (Or.inr (by decide)), rowPauli_ne i (Or.inr (by decide))⟩),
    sum_pair (rowPauli_ne i (Or.inl (by decide))), trace_piKron_mul_rowPauli hU',
    trace_piKron_mul_rowPauli hU', trace_piKron_mul_rowPauli hU'] at htr
  have h64 : ((2 ^ 6 : ℕ) : ℂ) = 64 := by norm_num
  rw [h64] at htr
  linear_combination 8 * htr

/-! ### Conclusions -/

/-- **Every factor of a code-preserving product unitary conjugates `X` and `Z` to Pauli
matrices.** If `⨂ Uⱼ` maps the code space of the 7-qubit code onto itself, then for each qubit
`j` and `σ ∈ {X, Z}`, `Uⱼ σ Uⱼ†` is `±X`, `±Y` or `±Z`. -/
theorem isPhasedPauli_conj (hU : ∀ j, (U j)ᴴ * U j = 1)
    (hmap : Steane713.code.codeSpace.map (piKronecker U).mulVecLin = Steane713.code.codeSpace)
    {sx sz : F2} (hs1 : sx * sz = 0) (hs : ¬ (sx = 0 ∧ sz = 0)) (j : Fin 7) :
    IsPhasedPauli (U j * xzMat sx sz * (U j)ᴴ) := by
  have hU' : ∀ j, U j * (U j)ᴴ = 1 := fun j => mul_eq_one_comm.1 (hU j)
  obtain ⟨i, hi⟩ := exists_row_eq_one j
  set ρ : Fin 7 → Matrix F2 F2 ℂ := fun k => U k * xzMat sx sz * (U k)ᴴ with hρ
  have hH : ∀ k, (ρ k)ᴴ = ρ k := fun k => by
    simp only [hρ, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      xzMat_conjTranspose_of_mul_eq_zero hs1, Matrix.mul_assoc]
  have htr : ∀ k, (ρ k).trace = 0 := fun k => by
    simp only [hρ]
    rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, trace_xzMat, ite_eq_right_iff.2 fun h =>
      absurd h hs]
  have hsq : ∀ k, ρ k * ρ k = 1 := fun k => by
    calc ρ k * ρ k = U k * (xzMat sx sz * ((U k)ᴴ * U k) * xzMat sx sz) * (U k)ᴴ := by
          simp only [hρ, Matrix.mul_assoc]
      _ = 1 := by
          rw [hU, Matrix.mul_one, xzMat_mul_self_of_mul_eq_zero hs1, Matrix.mul_one, hU']
  have hkey := sum_prod_trace_eq hU hmap i hs
  have hA := card_row_eq_one i
  set A : Finset (Fin 7) := {j | row i j = 1} with hAdef
  have e1 : ∏ k ∈ A, ((U k * xzMat sx sz * (U k)ᴴ) * xzMat 1 0).trace =
      16 * ((∏ k ∈ A, blochX (ρ k) : ℝ) : ℂ) := by
    rw [prod_congr rfl fun k _ => (trace_mul_xzMat (hH k) (htr k)).2.1, prod_mul_distrib,
      prod_const, hA, Complex.ofReal_prod]
    norm_num
  have e2 : ∏ k ∈ A, ((U k * xzMat sx sz * (U k)ᴴ) * xzMat 0 1).trace =
      16 * ((∏ k ∈ A, blochZ (ρ k) : ℝ) : ℂ) := by
    rw [prod_congr rfl fun k _ => (trace_mul_xzMat (hH k) (htr k)).1, prod_mul_distrib,
      prod_const, hA, Complex.ofReal_prod]
    norm_num
  have e3 : ∏ k ∈ A, ((U k * xzMat sx sz * (U k)ᴴ) * xzMat 1 1).trace =
      16 * ((∏ k ∈ A, blochY (ρ k) : ℝ) : ℂ) := by
    rw [prod_congr rfl fun k _ => (trace_mul_xzMat (hH k) (htr k)).2.2,
      prod_congr rfl fun k _ => mul_right_comm (2 : ℂ) _ Complex.I, prod_mul_distrib,
      prod_mul_distrib, prod_const, prod_const, hA, Complex.ofReal_prod]
    rw [show Complex.I ^ 4 = 1 from Complex.I_pow_four]
    norm_num
  rw [e1, e2, e3] at hkey
  have hsum : ∏ k ∈ A, blochX (ρ k) + ∏ k ∈ A, blochY (ρ k) + ∏ k ∈ A, blochZ (ρ k) = 1 := by
    have h : ((∏ k ∈ A, blochX (ρ k) + ∏ k ∈ A, blochY (ρ k) + ∏ k ∈ A, blochZ (ρ k) : ℝ) :
        ℂ) = 1 := by
      push_cast at hkey ⊢
      linear_combination hkey / 16
    exact_mod_cast h
  have hj : j ∈ A := by simp [hAdef, hi]
  obtain ⟨hxy, hyz, hxz⟩ := amgm_four hA (fun k => blochX (ρ k)) (fun k => blochY (ρ k))
    (fun k => blochZ (ρ k)) (fun k _ => bloch_norm (hH k) (htr k) (hsq k)) hsum j hj
  exact isPhasedPauli_of_bloch (hH j) (htr j) (hsq j) hxy hyz hxz

/-- **Each factor of a transversal gate of the 7-qubit code is a single-qubit Clifford.** -/
theorem isCliffordMat_of_map_codeSpace (hU : ∀ j, (U j)ᴴ * U j = 1)
    (hmap : Steane713.code.codeSpace.map (piKronecker U).mulVecLin = Steane713.code.codeSpace)
    (j : Fin 7) : IsCliffordMat (U j) :=
  isCliffordMat_of_X_Z (hU j) (isPhasedPauli_conj hU hmap (by simp) (by simp) j)
    (isPhasedPauli_conj hU hmap (by simp) (by simp) j)

end Steane

section Clifford

variable {ι : Type} [Fintype ι] [DecidableEq ι] {U : ι → Matrix F2 F2 ℂ}

omit [Fintype ι] [DecidableEq ι] in
theorem phaseChar_sum (s : Finset ι) (k : ι → ZMod 4) :
    phaseChar (∑ j ∈ s, k j) = ∏ j ∈ s, phaseChar (k j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [sum_insert hj, prod_insert hj, AddChar.map_add_eq_mul, ih]

/-- A product of single-qubit Clifford unitaries is a Clifford unitary. -/
theorem piKron_mem_clifford (hU : ∀ j, U j ∈ Matrix.unitaryGroup F2 ℂ)
    (hC : ∀ j, IsCliffordMat (U j)) :
    (⟨piKronecker U, FT.transversal1_mem_unitaryGroup hU⟩ : Matrix.unitaryGroup (ι → F2) ℂ) ∈
      Clifford ι := by
  rw [Clifford.mem_iff]
  intro P
  have h := fun j => hC j (P.x j) (P.z j)
  choose k x' z' hk using h
  refine ⟨⟨x', z', P.phase + ∑ j, k j⟩, ?_⟩
  change piKronecker U * toMatrix P * (piKronecker U)ᴴ = _
  rw [piKron_mul_toMatrix_mul, FaceDistillation.toMatrix_eq_smul_piKronecker]
  simp only [hk]
  rw [piKron_smul, smul_smul, ← phaseChar_sum, ← AddChar.map_add_eq_mul]

end Clifford

section Main

variable {U : Fin 7 → Matrix F2 F2 ℂ}

/-- **Every single-block transversal gate of the 7-qubit code is a Clifford gate** (Gottesman,
Section 11.3, p. 185: "this is the full list of transversal gate gadgets for the 7-qubit code").
If a product `⨂ Uⱼ` of arbitrary single-qubit unitaries maps the code space of the 7-qubit code
onto itself, then it is a Clifford unitary. -/
theorem piKron_mem_clifford_of_map_codeSpace (hU : ∀ j, U j ∈ Matrix.unitaryGroup F2 ℂ)
    (hmap : Steane713.code.codeSpace.map (piKronecker U).mulVecLin = Steane713.code.codeSpace) :
    (⟨piKronecker U, FT.transversal1_mem_unitaryGroup hU⟩ : Matrix.unitaryGroup (Fin 7 → F2) ℂ) ∈
      Clifford (Fin 7) :=
  piKron_mem_clifford hU fun j => isCliffordMat_of_map_codeSpace
    (fun j => Unitary.star_mul_self_of_mem (hU j)) hmap j

/-- The Clifford action on the Pauli group of a code-preserving product unitary preserves the
stabilizer of the 7-qubit code (Theorem 11.3). -/
theorem mapAut_code_eq (hU : ∀ j, U j ∈ Matrix.unitaryGroup F2 ℂ)
    (hmap : Steane713.code.codeSpace.map (piKronecker U).mulVecLin = Steane713.code.codeSpace) :
    Steane713.code.mapAut
        (Clifford.conjAut ⟨_, piKron_mem_clifford_of_map_codeSpace hU hmap⟩) =
      Steane713.code :=
  (Clifford.map_codeSpace_eq_iff ⟨_, piKron_mem_clifford_of_map_codeSpace hU hmap⟩
    Steane713.code).1 hmap

/-- **Every single-block transversal gate of the 7-qubit code performs a logical Clifford
gate.** For any logical frame of the 7-qubit code with encoder `E`, a product unitary
`U = ⨂ Uⱼ` mapping the code space onto itself satisfies `U E = E V` for a Clifford unitary `V`
of the encoded qubit, whose action on the logical Pauli group is the induced logical operation
`L.autLogical`. -/
theorem exists_logical_clifford {lam : Type} [Fintype lam] [DecidableEq lam]
    (L : Steane713.code.LogicalFrame lam) (z : L.ZeroState)
    (hU : ∀ j, U j ∈ Matrix.unitaryGroup F2 ℂ)
    (hmap : Steane713.code.codeSpace.map (piKronecker U).mulVecLin = Steane713.code.codeSpace) :
    ∃ V : Clifford lam, Clifford.conjAut V = L.autLogical (mapAut_code_eq hU hmap) ∧
      piKronecker U * L.encoderMatrix z =
        L.encoderMatrix z * ((V : Matrix.unitaryGroup (lam → F2) ℂ) :
          Matrix (lam → F2) (lam → F2) ℂ) :=
  L.exists_clifford_mul_encoderMatrix z _ (mapAut_code_eq hU hmap)

/-- **Transversal `U^⊗7`.** If `U^⊗7` maps the code space of the 7-qubit code onto itself, then
`U` is a single-qubit Clifford unitary: it conjugates every Pauli matrix to a Pauli matrix up to
a phase. -/
theorem isCliffordMat_of_tensorPow {V : Matrix F2 F2 ℂ} (hV : V ∈ Matrix.unitaryGroup F2 ℂ)
    (hmap : Steane713.code.codeSpace.map (piKronecker fun _ : Fin 7 => V).mulVecLin =
      Steane713.code.codeSpace) : IsCliffordMat V :=
  isCliffordMat_of_map_codeSpace (U := fun _ => V)
    (fun _ => Unitary.star_mul_self_of_mem hV) hmap 0

end Main

end SteaneTransversal
