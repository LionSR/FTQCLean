/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The spectrum of circulant matrices

For a finite abelian group `G` and `c : G → R`, the circulant (convolution) matrix
`circulant c i j = c (i - j)` is diagonalised by the characters of `G`.

* `circulant_mulVec_char`: every additive character `ψ` is an eigenvector,
  `circulant c *ᵥ ψ = λ ψ` with `λ = ∑_m c(m) ψ(-m)` (`eigenvalue`).
* For `G = ZMod (n + 1)` and a primitive `(n + 1)`-th root of unity `ζ` in a field:
  `chi` gives the Fourier characters `j ↦ ζ^{kj}`, and the Fourier matrix `fourier ζ n` is a
  Vandermonde matrix in distinct nodes, so it is invertible (`det_fourier_ne_zero`).
* `circulant_mul_fourier`: `circulant c · F = F · diag(λ_k)`.
* `det_circulant`: `det (circulant c) = ∏_k ∑_m c(m) ζ^{-km}`.

Cycle-graph spectra (`PathCycleSpectrum`) and the bivariate-bicycle codes are special cases.

## References

* P. J. Davis, *Circulant Matrices*, Wiley (1979), §3.2.
* R. M. Gray, *Toeplitz and circulant matrices: a review*, Found. Trends Commun. Inf. Theory
  2 (2006), §3.
-/

open Matrix Finset

namespace CirculantSpectrum

section General

variable {G R : Type*} [Fintype G] [AddCommGroup G] [CommRing R]

/-- The eigenvalue of `circulant c` on the character `ψ`: `λ = ∑_m c(m) ψ(-m)`. -/
def eigenvalue (c : G → R) (ψ : AddChar G R) : R := ∑ m, c m * ψ (-m)

/-- **Characters are eigenvectors of circulant matrices**: `circulant c *ᵥ ψ = λ ψ`. -/
theorem circulant_mulVec_char (c : G → R) (ψ : AddChar G R) :
    circulant c *ᵥ ⇑ψ = eigenvalue c ψ • ⇑ψ := by
  funext i
  simp only [mulVec, dotProduct, circulant_apply, Pi.smul_apply, smul_eq_mul, eigenvalue, sum_mul]
  rw [← (Equiv.subLeft i).sum_comp]
  refine sum_congr rfl fun m _ => ?_
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul]
  ring

end General

section Cyclic

variable {K : Type*} [Field K] {n : ℕ} {ζ : K}

/-- The `k`-th Fourier character `j ↦ ζ^{kj}` of `ZMod (n + 1)`. -/
def chi (hζ : IsPrimitiveRoot ζ (n + 1)) (k : ZMod (n + 1)) : AddChar (ZMod (n + 1)) K :=
  AddChar.zmodChar (n + 1) (ζ := ζ ^ k.val) (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one,
    one_pow])

/-- The Fourier matrix `F j k = ζ^{jk}`. -/
def fourier (ζ : K) (n : ℕ) : Matrix (ZMod (n + 1)) (ZMod (n + 1)) K :=
  fun j k => (ζ ^ j.val) ^ k.val

theorem fourier_apply (hζ : IsPrimitiveRoot ζ (n + 1)) (j k : ZMod (n + 1)) :
    fourier ζ n j k = chi hζ k j := by
  rw [fourier, chi, AddChar.zmodChar_apply, ← pow_mul, ← pow_mul, mul_comm]

theorem det_fourier_ne_zero (hζ : IsPrimitiveRoot ζ (n + 1)) : (fourier ζ n).det ≠ 0 := by
  change (vandermonde fun j : Fin (n + 1) => ζ ^ (j : ℕ)).det ≠ 0
  rw [det_vandermonde_ne_zero_iff]
  intro i j h
  exact Fin.ext (hζ.pow_inj i.isLt j.isLt h)

/-- `circulant c · F = F · diag(λ_k)`. -/
theorem circulant_mul_fourier (hζ : IsPrimitiveRoot ζ (n + 1)) (c : ZMod (n + 1) → K) :
    circulant c * fourier ζ n = fourier ζ n * diagonal fun k => eigenvalue c (chi hζ k) := by
  ext j k
  rw [mul_diagonal]
  have := congrFun (circulant_mulVec_char c (chi hζ k)) j
  simpa [mulVec, dotProduct, Matrix.mul_apply, fourier_apply hζ, mul_comm] using this

/-- **The determinant of a circulant matrix** is the product of its Fourier eigenvalues:
`det (circulant c) = ∏_k ∑_m c(m) ζ^{-km}`. -/
theorem det_circulant (hζ : IsPrimitiveRoot ζ (n + 1)) (c : ZMod (n + 1) → K) :
    (circulant c).det = ∏ k, eigenvalue c (chi hζ k) := by
  have h := congrArg det (circulant_mul_fourier hζ c)
  rw [det_mul, det_mul, det_diagonal, mul_comm] at h
  exact mul_left_cancel₀ (det_fourier_ne_zero hζ) h

end Cyclic

end CirculantSpectrum
