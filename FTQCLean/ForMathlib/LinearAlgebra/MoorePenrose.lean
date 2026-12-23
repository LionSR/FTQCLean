/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The Moore–Penrose pseudoinverse

A matrix `X : n × m` is a **Moore–Penrose inverse** of `A : m × n` if
`A X A = A`, `X A X = X`, and `A X`, `X A` are Hermitian (`MoorePenrose.IsMP`).

* `MoorePenrose.IsMP.unique` (Penrose 1955) : the Moore–Penrose inverse is unique; the proof uses
  only the four equations, so it holds over any star ring.
* `MoorePenrose.isMP_left` and `MoorePenrose.isMP_right` : if `A` has full column rank then
  `(Aᴴ A)⁻¹ Aᴴ` is its Moore–Penrose inverse, and dually `Aᴴ (A Aᴴ)⁻¹` for full row
  rank.
* `MoorePenrose.exists_rank_factorization` : over `ℝ` or `ℂ`, every `A` factors as `A = B C`
  with `B` of full column rank and `C` of full row rank, where the columns of `B` are a basis of
  the column space of `A`.
* `MoorePenrose.exists_isMP` : hence every matrix has a Moore–Penrose inverse, namely
  `C⁺ B⁺`.
* `MoorePenrose.pinv` : the pseudoinverse `A⁺`; `(A⁺)⁺ = A` (`MoorePenrose.pinv_pinv`),
  `(Aᴴ)⁺ = (A⁺)ᴴ` (`MoorePenrose.pinv_conjTranspose`), and `A⁺ = A⁻¹` for invertible
  `A` (`MoorePenrose.pinv_eq_inv`).
-/

open Matrix
open scoped ComplexOrder

namespace MoorePenrose

variable {R : Type*} {m n : Type*} [Fintype m] [Fintype n]

section StarRing

variable [CommRing R] [StarRing R]

/-- The four Penrose equations: `X` is a Moore–Penrose inverse of `A`. -/
structure IsMP (A : Matrix m n R) (X : Matrix n m R) : Prop where
  mul_mul_self : A * X * A = A
  self_mul_mul : X * A * X = X
  herm_left : (A * X)ᴴ = A * X
  herm_right : (X * A)ᴴ = X * A

/-- The Penrose equations are symmetric in `A` and `X`. -/
theorem IsMP.symm {A : Matrix m n R} {X : Matrix n m R} (h : IsMP A X) : IsMP X A :=
  ⟨h.self_mul_mul, h.mul_mul_self, h.herm_right, h.herm_left⟩

/-- The Penrose equations are preserved by `ᴴ`. -/
theorem IsMP.conjTranspose {A : Matrix m n R} {X : Matrix n m R} (h : IsMP A X) :
    IsMP Aᴴ Xᴴ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← conjTranspose_mul, ← conjTranspose_mul, ← Matrix.mul_assoc, h.mul_mul_self]
  · rw [← conjTranspose_mul, ← conjTranspose_mul, ← Matrix.mul_assoc, h.self_mul_mul]
  · rw [← conjTranspose_mul, h.herm_right]; exact h.herm_right
  · rw [← conjTranspose_mul, h.herm_left]; exact h.herm_left

/-- **Uniqueness of the Moore–Penrose inverse.** -/
theorem IsMP.unique {A : Matrix m n R} {X Y : Matrix n m R} (hX : IsMP A X) (hY : IsMP A Y) :
    X = Y := by
  have L1 : Aᴴ = Aᴴ * (A * Y) := by
    conv_lhs => rw [← hY.mul_mul_self]
    rw [conjTranspose_mul, hY.herm_left]
  have L2 : Aᴴ = X * A * Aᴴ := by
    conv_lhs => rw [← hX.mul_mul_self]
    rw [Matrix.mul_assoc, conjTranspose_mul, hX.herm_right]
  have h1 : X = X * A * Y := by
    calc X = X * (A * X) := by rw [← Matrix.mul_assoc, hX.self_mul_mul]
      _ = X * (Xᴴ * Aᴴ) := by rw [← conjTranspose_mul, hX.herm_left]
      _ = X * (Xᴴ * (Aᴴ * (A * Y))) := by conv_lhs => rw [L1]
      _ = X * (A * X) * (A * Y) := by
          rw [← Matrix.mul_assoc Xᴴ, ← conjTranspose_mul,
            hX.herm_left]; simp only [Matrix.mul_assoc]
      _ = X * A * Y := by rw [← Matrix.mul_assoc X A X, hX.self_mul_mul, Matrix.mul_assoc]
  have h2 : Y = X * A * Y := by
    calc Y = Y * A * Y := hY.self_mul_mul.symm
      _ = Aᴴ * Yᴴ * Y := by rw [← conjTranspose_mul, hY.herm_right]
      _ = X * A * Aᴴ * Yᴴ * Y := by conv_lhs => rw [L2]
      _ = X * A * (Y * A) * Y := by
          rw [Matrix.mul_assoc (X * A) Aᴴ, ← conjTranspose_mul, hY.herm_right]
      _ = X * A * Y := by rw [Matrix.mul_assoc (X * A) (Y * A) Y, hY.self_mul_mul]
  rw [h1, ← h2]

/-- If `B⁺ B = 1` and `C C⁺ = 1`, then `(B C)⁺ = C⁺ B⁺`. -/
theorem IsMP.mul {k : Type*} [Fintype k] [DecidableEq k] {B : Matrix m k R} {C : Matrix k n R}
    {Bp : Matrix k m R} {Cp : Matrix n k R} (hB : IsMP B Bp) (hC : IsMP C Cp)
    (hB1 : Bp * B = 1) (hC1 : C * Cp = 1) : IsMP (B * C) (Cp * Bp) := by
  have hl : B * C * (Cp * Bp) = B * Bp := by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc C Cp Bp, hC1, Matrix.one_mul]
  have hr : Cp * Bp * (B * C) = Cp * C := by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Bp B C, hB1, Matrix.one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hl, Matrix.mul_assoc, ← Matrix.mul_assoc Bp B C, hB1, Matrix.one_mul]
  · rw [hr, Matrix.mul_assoc, ← Matrix.mul_assoc C Cp Bp, hC1, Matrix.one_mul]
  · rw [hl, hB.herm_left]
  · rw [hr, hC.herm_right]

/-- `A A⁺` is a Hermitian idempotent (the orthogonal projection onto the column space). -/
theorem IsMP.isIdempotent_left {A : Matrix m n R} {X : Matrix n m R} (h : IsMP A X) :
    A * X * (A * X) = A * X := by
  rw [← Matrix.mul_assoc, h.mul_mul_self]

end StarRing

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Full column rank.** `(Aᴴ A)⁻¹ Aᴴ` is the Moore–Penrose inverse and a left inverse. -/
theorem isMP_left [DecidableEq n] {A : Matrix m n 𝕜} (hA : Function.Injective A.mulVec) :
    IsMP A ((Aᴴ * A)⁻¹ * Aᴴ) ∧ (Aᴴ * A)⁻¹ * Aᴴ * A = 1 := by
  have hu : IsUnit (Aᴴ * A).det :=
    (isUnit_iff_isUnit_det _).mp (PosDef.conjTranspose_mul_self A hA).isUnit
  have hXA : (Aᴴ * A)⁻¹ * Aᴴ * A = 1 := by rw [Matrix.mul_assoc, nonsing_inv_mul _ hu]
  have hH : ((Aᴴ * A)⁻¹)ᴴ = (Aᴴ * A)⁻¹ := by
    rw [conjTranspose_nonsing_inv, conjTranspose_mul, conjTranspose_conjTranspose]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hXA⟩
  · rw [Matrix.mul_assoc, hXA, Matrix.mul_one]
  · rw [hXA, Matrix.one_mul]
  · rw [conjTranspose_mul, conjTranspose_mul, hH, conjTranspose_conjTranspose, Matrix.mul_assoc]
  · rw [hXA, conjTranspose_one]

/-- **Full row rank.** `Aᴴ (A Aᴴ)⁻¹` is the Moore–Penrose inverse, and a right inverse. -/
theorem isMP_right [DecidableEq m] {A : Matrix m n 𝕜} (hA : Function.Injective A.vecMul) :
    IsMP A (Aᴴ * (A * Aᴴ)⁻¹) ∧ A * (Aᴴ * (A * Aᴴ)⁻¹) = 1 := by
  have hu : IsUnit (A * Aᴴ).det :=
    (isUnit_iff_isUnit_det _).mp (PosDef.mul_conjTranspose_self A hA).isUnit
  have hAX : A * (Aᴴ * (A * Aᴴ)⁻¹) = 1 := by rw [← Matrix.mul_assoc, mul_nonsing_inv _ hu]
  have hH : ((A * Aᴴ)⁻¹)ᴴ = (A * Aᴴ)⁻¹ := by
    rw [conjTranspose_nonsing_inv, conjTranspose_mul, conjTranspose_conjTranspose]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hAX⟩
  · rw [hAX, Matrix.one_mul]
  · rw [Matrix.mul_assoc, hAX, Matrix.mul_one]
  · rw [hAX, conjTranspose_one]
  · rw [conjTranspose_mul, conjTranspose_mul, hH, conjTranspose_conjTranspose, Matrix.mul_assoc]

omit [Fintype m] [Fintype n] in
/-- **Rank factorization.** `A = B C` with `B` of full column rank and `C` of full row rank. -/
theorem exists_rank_factorization [Finite n] (A : Matrix m n 𝕜) :
    ∃ (r : ℕ) (B : Matrix m (Fin r) 𝕜) (C : Matrix (Fin r) n 𝕜),
      Function.Injective B.mulVec ∧ Function.Injective C.vecMul ∧ A = B * C := by
  classical
  have := Fintype.ofFinite n
  set W := LinearMap.range A.mulVecLin
  let b := Module.finBasis 𝕜 W
  let B : Matrix m (Fin (Module.finrank 𝕜 W)) 𝕜 := Matrix.of fun i k => (b k : m → 𝕜) i
  have hBv : ∀ x, B *ᵥ x = ∑ k, x k • (b k : m → 𝕜) := by
    intro x; ext i
    simp only [B, mulVec, dotProduct, of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_comm]
  have hli : LinearIndependent 𝕜 (fun k => (b k : m → 𝕜)) :=
    b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hBinj : Function.Injective B.mulVec := by
    intro x y hxy
    have h0 : ∑ k, (x - y) k • (b k : m → 𝕜) = 0 := by
      rw [← hBv, mulVec_sub, hxy, sub_self]
    funext k
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ h0 k)
  have hmem : ∀ j, A *ᵥ Pi.single j 1 ∈ W := fun j => ⟨Pi.single j 1, rfl⟩
  let C : Matrix (Fin (Module.finrank 𝕜 W)) n 𝕜 :=
    Matrix.of fun k j => b.repr ⟨_, hmem j⟩ k
  have hBC : A = B * C := by
    ext i j
    have h := congrArg (fun w : W => (w : m → 𝕜) i) (b.sum_repr ⟨_, hmem j⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h
    rw [show A i j = (A *ᵥ Pi.single j 1) i by simp, ← h, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  refine ⟨_, B, C, hBinj, ?_, hBC⟩
  intro y z hyz
  have hyz' : y ᵥ* C = z ᵥ* C := hyz
  have hd : (y - z) ᵥ* C = 0 := by rw [sub_vecMul, hyz', sub_self]
  funext k
  obtain ⟨x, hx⟩ := (b k).property
  have hCx : C *ᵥ x = Pi.single k 1 := by
    apply hBinj
    rw [mulVec_mulVec, ← hBC, hBv]
    change A.mulVecLin x = _
    rw [hx]
    simp [Pi.single_apply]
  have := dotProduct_mulVec (y - z) C x
  rw [hd, zero_dotProduct, hCx, dotProduct_single_one] at this
  exact sub_eq_zero.mp this

/-- **Existence of the Moore–Penrose inverse.** -/
theorem exists_isMP (A : Matrix m n 𝕜) : ∃ X, IsMP A X := by
  classical
  obtain ⟨r, B, C, hB, hC, rfl⟩ := exists_rank_factorization A
  obtain ⟨hB', hB1⟩ := isMP_left hB
  obtain ⟨hC', hC1⟩ := isMP_right hC
  exact ⟨_, hB'.mul hC' hB1 hC1⟩

/-- The Moore–Penrose pseudoinverse `A⁺`. -/
noncomputable def pinv (A : Matrix m n 𝕜) : Matrix n m 𝕜 := (exists_isMP A).choose

theorem isMP_pinv (A : Matrix m n 𝕜) : IsMP A (pinv A) := (exists_isMP A).choose_spec

theorem eq_pinv {A : Matrix m n 𝕜} {X : Matrix n m 𝕜} (h : IsMP A X) : X = pinv A :=
  h.unique (isMP_pinv A)

theorem pinv_pinv (A : Matrix m n 𝕜) : pinv (pinv A) = A :=
  ((isMP_pinv A).symm.unique (isMP_pinv (pinv A))).symm

theorem pinv_conjTranspose (A : Matrix m n 𝕜) : pinv Aᴴ = (pinv A)ᴴ :=
  (eq_pinv (isMP_pinv A).conjTranspose).symm

theorem pinv_zero : pinv (0 : Matrix m n 𝕜) = 0 :=
  (eq_pinv ⟨by simp, by simp, by simp, by simp⟩).symm

theorem pinv_eq_inv [DecidableEq m] {A : Matrix m m 𝕜} (hA : IsUnit A.det) :
    pinv A = A⁻¹ := by
  refine (eq_pinv ⟨?_, ?_, ?_, ?_⟩).symm
  · rw [mul_nonsing_inv _ hA, Matrix.one_mul]
  · rw [nonsing_inv_mul _ hA, Matrix.one_mul]
  · rw [mul_nonsing_inv _ hA, conjTranspose_one]
  · rw [nonsing_inv_mul _ hA, conjTranspose_one]

end RCLike

end MoorePenrose
