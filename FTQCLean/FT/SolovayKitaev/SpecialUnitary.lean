/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SolovayKitaev
import QICLean.Circuit.Gate.Givens

/-!
# The Solovay–Kitaev theorem for `SU(D)`, every `D`

`FTQCLean.FT.SolovayKitaev` proves the Solovay–Kitaev theorem (Gottesman, 2026 draft,
Section 15.1.2, Theorem 15.1) for `SU(n)` under the hypothesis `HasBalancedCommutators n C r`
that every element near `1` is a single balanced group commutator, and discharges it only for
`SU(2)`. This file removes the hypothesis for every dimension: it shows that every element of
`SU(n)` near `1` is a product of `n - 1` balanced commutators, and runs the Dawson–Nielsen
recursion with products of commutators. The resulting theorem holds for every finite `D` with
word length `O(log^{κ_D} (1/ε))`, `κ_D = log (4D - 3) / log (3/2)` (`κ_2 = log 5 / log (3/2)`,
the `SU(2)` exponent).

1. **Diagonalization near `1`** (`exists_unitary_diagonal_of_norm_sub_one_lt`). For a unitary
   `U` with `‖U - 1‖ < 2` the Cayley transform `H = i (1 - U)(1 + U)⁻¹` is Hermitian and
   `(H + i) U = i - H` (`cayley_isHermitian`). The spectral theorem for `H` gives
   `U = Q diag(d) Q⋆` with `Q` unitary; for `U ∈ SU(n)` one has `|d_j| = 1`, `∏ d_j = 1` and
   `|d_j - 1| ≤ ‖U - 1‖` (`exists_diagonal_specialUnitary`).

2. **Two-level `SU(2)` subgroups.** `pairSU a b : SU(2) →* SU(n)` lets `SU(2)` act on the
   coordinates `a, b` (`QuantumCircuit.twoLevel`). Removing the identity part gives a non-unital
   star homomorphism `M₂(ℂ) → Mₙ(ℂ)` (`pairHom`), so `‖twoLevel a b g - 1‖ ≤ ‖g - 1‖`
   (`norm_twoLevel_sub_one_le`) since star homomorphisms of C⋆-algebras are contractive.

3. **Products of balanced commutators** (`hasCommProducts_specialUnitary`). Fix a coordinate
   `i₀`. Then `diag(d) = ∏_{j ≠ i₀} diag_{j,i₀}(d_j, d̄_j)`, each factor is a two-level `SU(2)`
   element with `‖· - 1‖ ≤ ‖U - 1‖`, hence a balanced commutator in its `SU(2)` with constant `1`
   (`SolovayKitaev.su2_exists_balanced_groupComm`); conjugating by `Q` writes `U` as a product
   of `n - 1` commutators `[V_i, W_i]` with `‖V_i - 1‖, ‖W_i - 1‖ ≤ √‖U - 1‖`
   (`HasCommProducts n (n - 1) 1 1`).

4. **The algorithm with commutator products** (`skApproxM`). Level `k + 1` outputs
   `[Ṽ₁, W̃₁] ⋯ [Ṽ_m, W̃_m] U'`, where `U'` is the level-`k` approximation and `Ṽ_i, W̃_i`
   approximate the factors of `U U'⁻¹`. Its words have length `≤ (4m + 1)^k L₀`
   (`length_skApproxM_le`), and the accuracy obeys `ε ↦ c ε^{3/2}` with
   `c = max 1 (m (4C² + 4C + 2))` (`norm_prod_skCombineM_sub_le`, `norm_prod_skApproxM_sub_le`).

5. **Theorem 15.1 for `SU(D)`** (`solovayKitaev_specialUnitary`). The depth is chosen as in the
   `SU(2)` case (`exists_skDepth`, now for every branching factor `b`), giving word length
   `≤ K log^{κ_D} (1/ε)` for every inverse-closed gate set with dense words. No hypothesis on
   commutators remains.

The single-commutator property `HasBalancedCommutators n C r` itself is not proved for `n > 2`:
we do not know an exact construction of one balanced commutator in `SU(n)` from `SU(2)` pieces
(the rank of a family of commuting `SU(2)` subgroups of `SU(3)` is too small), and the
implicit-function argument needs analytic machinery that is not available. The product form
suffices for Theorem 15.1, which only asserts `O(polylog(1/δ))` length; the exponent then
depends on `D` (Dawson and Nielsen obtain `log 5 / log (3/2)` for every `D` with approximate
commutators). The classical running time is in `FTQCLean.FT.SolovayKitaev.RunningTime`.

Sources: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 15.1.2, Theorem 15.1; C. M. Dawson and M. A. Nielsen, *The Solovay–Kitaev algorithm*,
Quantum Inf. Comput. 6 (2006), 81–95, Sections 3–4.

## Main definitions

* `SolovayKitaev.pairHom`, `SolovayKitaev.pairSU`, `SolovayKitaev.conjSU`: two-level embeddings
  and conjugation.
* `SolovayKitaev.HasCommProducts`: products of `m` balanced commutators.
* `SolovayKitaev.commWord`, `SolovayKitaev.skCombineM`, `SolovayKitaev.skApproxM`: the algorithm
  with commutator products; `SolovayKitaev.skConstM`, `SolovayKitaev.skExponentM`: its constant
  and exponent.

## Main statements

* `SolovayKitaev.exists_unitary_diagonal_of_norm_sub_one_lt`,
  `SolovayKitaev.exists_diagonal_specialUnitary`: unitary diagonalization near `1`.
* `SolovayKitaev.norm_twoLevel_sub_one_le`: norm transfer through two-level embeddings.
* `SolovayKitaev.hasCommProducts_specialUnitary`: `n - 1` balanced commutators in `SU(n)`.
* `SolovayKitaev.norm_prod_skApproxM_sub_le`, `SolovayKitaev.IsNet.sk_iterateM`: correctness.
* `SolovayKitaev.IsNet.solovayKitaevM`, `SolovayKitaev.IsNet.solovayKitaevM_polylog`.
* `SolovayKitaev.solovayKitaev_specialUnitary`: **Theorem 15.1 for `SU(D)`, every `D`**.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace SolovayKitaev

local notation "SU[" n "]" => Matrix.specialUnitaryGroup n ℂ

/-! ### Unitary diagonalization near the identity (Cayley transform) -/

section Diagonalization

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If `‖U - 1‖ < 2`, then `1 + U` is invertible: `1 + U = 2 (1 - (1 - U)/2)` is a Neumann
series. -/
theorem isUnit_one_add_of_norm_sub_one_lt {U : Matrix n n ℂ} (h : ‖U - 1‖ < 2) :
    IsUnit (1 + U) := by
  set t : Matrix n n ℂ := (1 / 2 : ℂ) • (1 - U)
  have ht : ‖t‖ < 1 := by
    have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [norm_smul, h2, norm_sub_rev]
    linarith
  have h2 : IsUnit ((2 : ℂ) • (1 : Matrix n n ℂ)) :=
    (Units.mk ((2 : ℂ) • (1 : Matrix n n ℂ)) ((1 / 2 : ℂ) • (1 : Matrix n n ℂ))
      (by rw [smul_mul_smul_comm, mul_one]; norm_num)
      (by rw [smul_mul_smul_comm, mul_one]; norm_num)).isUnit
  have hc : (2 : ℂ) * (1 / 2) = 1 := by norm_num
  have heq : 1 + U = ((2 : ℂ) • (1 : Matrix n n ℂ)) * (1 - t) := by
    change 1 + U = ((2 : ℂ) • (1 : Matrix n n ℂ)) * (1 - (1 / 2 : ℂ) • (1 - U))
    rw [smul_mul_assoc, one_mul, smul_sub, smul_smul, hc, one_smul, two_smul]
    abel
  rw [heq]
  exact h2.mul (Units.oneSub t ht).isUnit

/-- **Cayley transform.** For a unitary `U` with `‖U - 1‖ < 2`, the matrix
`H = i (1 - U) (1 + U)⁻¹` is Hermitian and `(H + i) U = i - H`. -/
theorem cayley_isHermitian {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ))
    (h : ‖U - 1‖ < 2) :
    (Complex.I • ((1 - U) * (1 + U)⁻¹)).IsHermitian ∧
      (Complex.I • ((1 - U) * (1 + U)⁻¹) + Complex.I • 1) * U =
        Complex.I • 1 - Complex.I • ((1 - U) * (1 + U)⁻¹) := by
  have hBdet : IsUnit (1 + U).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_of_norm_sub_one_lt h)
  set B := 1 + U with hBdef
  have hBB : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hBdet
  have hBB' : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hBdet
  have hUU : star U * U = 1 := Unitary.star_mul_self_of_mem hU
  have hUU' : U * star U = 1 := Unitary.mul_star_self_of_mem hU
  have hcomm : B⁻¹ * (1 - U) = (1 - U) * B⁻¹ := by
    have h1 : (1 - U) * B = B * (1 - U) := by rw [hBdef]; noncomm_ring
    calc B⁻¹ * (1 - U) = B⁻¹ * (1 - U) * (B * B⁻¹) := by rw [hBB', mul_one]
      _ = B⁻¹ * ((1 - U) * B) * B⁻¹ := by simp only [mul_assoc]
      _ = B⁻¹ * (B * (1 - U)) * B⁻¹ := by rw [h1]
      _ = (1 - U) * B⁻¹ := by rw [← mul_assoc B⁻¹, hBB, one_mul]
  refine ⟨?_, ?_⟩
  · have hsB : Bᴴ = star U * B := by
      rw [hBdef, conjTranspose_add, conjTranspose_one, mul_add, mul_one, hUU,
        ← star_eq_conjTranspose, add_comm]
    have hsBinv : (Bᴴ)⁻¹ = B⁻¹ * U := by
      rw [hsB]
      apply Matrix.inv_eq_left_inv
      calc B⁻¹ * U * (star U * B) = B⁻¹ * (U * star U) * B := by simp only [mul_assoc]
        _ = 1 := by rw [hUU', mul_one, hBB]
    have hneg : U * (1 - Uᴴ) = -(1 - U) := by
      rw [mul_sub, mul_one, ← star_eq_conjTranspose, hUU']
      abel
    unfold IsHermitian
    rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_nonsing_inv, hsBinv,
      conjTranspose_sub, conjTranspose_one, mul_assoc, hneg, mul_neg, hcomm,
      Complex.star_def, Complex.conj_I, neg_smul, smul_neg, neg_neg]
  · have hHB : Complex.I • ((1 - U) * B⁻¹) * B = Complex.I • (1 - U) := by
      rw [smul_mul_assoc, mul_assoc, hBB, mul_one]
    have hsplit : Complex.I • ((1 - U) * B⁻¹) * B =
        Complex.I • ((1 - U) * B⁻¹) + Complex.I • ((1 - U) * B⁻¹) * U := by
      rw [hBdef, mul_add, mul_one]
    calc (Complex.I • ((1 - U) * B⁻¹) + Complex.I • 1) * U
        = Complex.I • ((1 - U) * B⁻¹) * U + Complex.I • U := by
          rw [add_mul, smul_mul_assoc Complex.I (1 : Matrix n n ℂ) U, one_mul]
      _ = Complex.I • ((1 - U) * B⁻¹) * B - Complex.I • ((1 - U) * B⁻¹) + Complex.I • U := by
          rw [hsplit]; abel
      _ = Complex.I • 1 - Complex.I • ((1 - U) * B⁻¹) := by
          rw [hHB, smul_sub]; abel

/-- **Unitary diagonalization near the identity.** Every unitary `U` with `‖U - 1‖ < 2` is
`Q D Q⋆` with `Q` unitary and `D` diagonal. The proof diagonalizes the Cayley transform
`H = i (1 - U)(1 + U)⁻¹` with the spectral theorem for Hermitian matrices; then
`U = (H + i)⁻¹ (i - H)` has the eigenvalues `(i - h)/(i + h)`. -/
theorem exists_unitary_diagonal_of_norm_sub_one_lt {U : Matrix n n ℂ}
    (hU : U ∈ unitary (Matrix n n ℂ)) (h : ‖U - 1‖ < 2) :
    ∃ (Q : Matrix n n ℂ) (d : n → ℂ), Q ∈ unitary (Matrix n n ℂ) ∧
      U = Q * diagonal d * star Q := by
  obtain ⟨hH, hkey⟩ := cayley_isHermitian hU h
  set H := Complex.I • ((1 - U) * (1 + U)⁻¹)
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  set Q : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  have hQ : Q ∈ unitary (Matrix n n ℂ) := hH.eigenvectorUnitary.property
  have hQQ : star Q * Q = 1 := Unitary.star_mul_self_of_mem hQ
  have hQQ' : Q * star Q = 1 := Unitary.mul_star_self_of_mem hQ
  set e : n → ℂ := RCLike.ofReal ∘ hH.eigenvalues
  have hne : ∀ j, e j + Complex.I ≠ 0 := by
    intro j hj
    have := congrArg Complex.im hj
    simp [e] at this
  set d : n → ℂ := fun j => (Complex.I - e j) / (e j + Complex.I)
  refine ⟨Q, d, hQ, ?_⟩
  have hI : (Complex.I • 1 : Matrix n n ℂ) = Q * diagonal (fun _ => Complex.I) * star Q := by
    rw [show diagonal (fun _ : n => Complex.I) = Complex.I • (1 : Matrix n n ℂ) by
      ext i j; simp [diagonal, Matrix.one_apply]]
    rw [mul_smul_comm, mul_one, smul_mul_assoc, hQQ']
  have hH' : H + Complex.I • 1 = Q * diagonal (fun j => e j + Complex.I) * star Q := by
    rw [hspec, hI, ← add_mul, ← mul_add, diagonal_add]
  have hrhs : Complex.I • 1 - H = Q * diagonal (fun j => Complex.I - e j) * star Q := by
    rw [hspec, hI, ← sub_mul, ← mul_sub, diagonal_sub]
  set L := Q * diagonal (fun j => (e j + Complex.I)⁻¹) * star Q
  have hL : L * (H + Complex.I • 1) = 1 := by
    rw [hH']
    calc L * (Q * diagonal (fun j => e j + Complex.I) * star Q)
        = Q * (diagonal (fun j => (e j + Complex.I)⁻¹) * (star Q * Q) *
            diagonal (fun j => e j + Complex.I)) * star Q := by simp only [L, mul_assoc]
      _ = 1 := by
          rw [hQQ, mul_one, diagonal_mul_diagonal,
            show (fun j => (e j + Complex.I)⁻¹ * (e j + Complex.I)) = fun _ => (1 : ℂ) from
              funext fun j => inv_mul_cancel₀ (hne j), ← hQQ']
          rw [show diagonal (fun _ : n => (1 : ℂ)) = 1 from diagonal_one, mul_one]
  have hD : (H + Complex.I • 1) * (Q * diagonal d * star Q) = Complex.I • 1 - H := by
    rw [hH', hrhs]
    calc Q * diagonal (fun j => e j + Complex.I) * star Q * (Q * diagonal d * star Q)
        = Q * (diagonal (fun j => e j + Complex.I) * (star Q * Q) * diagonal d) * star Q := by
          simp only [mul_assoc]
      _ = Q * diagonal (fun j => Complex.I - e j) * star Q := by
          rw [hQQ, mul_one, diagonal_mul_diagonal]
          congr 3
          funext j
          simp only [d]
          field_simp [hne j]
  calc U = L * ((H + Complex.I • 1) * U) := by rw [← mul_assoc, hL, one_mul]
    _ = L * ((H + Complex.I • 1) * (Q * diagonal d * star Q)) := by rw [hkey, hD]
    _ = Q * diagonal d * star Q := by rw [← mul_assoc, hL, one_mul]

/-- `‖Q⋆ A Q‖ = ‖A‖` for a unitary `Q`. -/
theorem norm_star_mul_mul_of_unitary {Q : Matrix n n ℂ} (hQ : Q ∈ unitary (Matrix n n ℂ))
    (A : Matrix n n ℂ) : ‖star Q * A * Q‖ = ‖A‖ := by
  rw [CStarRing.norm_mul_mem_unitary _ hQ,
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hQ)]

/-- `‖Q A Q⋆‖ = ‖A‖` for a unitary `Q`. -/
theorem norm_mul_mul_star_of_unitary {Q : Matrix n n ℂ} (hQ : Q ∈ unitary (Matrix n n ℂ))
    (A : Matrix n n ℂ) : ‖Q * A * star Q‖ = ‖A‖ := by
  rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hQ),
    CStarRing.norm_mem_unitary_mul _ hQ]

/-- **Diagonal form of a special unitary near `1`.** Every `U ∈ SU(n)` with `‖U - 1‖ < 2` is
`Q diag(d) Q⋆` with `Q` unitary, `|d_j| = 1`, `∏ d_j = 1` and `|d_j - 1| ≤ ‖U - 1‖`. -/
theorem exists_diagonal_specialUnitary (U : SU[n]) (h : ‖(U : Matrix n n ℂ) - 1‖ < 2) :
    ∃ (Q : Matrix n n ℂ) (d : n → ℂ), Q ∈ unitary (Matrix n n ℂ) ∧
      (U : Matrix n n ℂ) = Q * diagonal d * star Q ∧ ∏ j, d j = 1 ∧
      (∀ j, star (d j) * d j = 1) ∧ ∀ j, ‖d j - 1‖ ≤ ‖(U : Matrix n n ℂ) - 1‖ := by
  obtain ⟨Q, d, hQ, hUQ⟩ := exists_unitary_diagonal_of_norm_sub_one_lt U.property.1 h
  have hQQ : star Q * Q = 1 := Unitary.star_mul_self_of_mem hQ
  have hdiag : diagonal d = star Q * (U : Matrix n n ℂ) * Q := by
    rw [hUQ]
    calc diagonal d = (star Q * Q) * diagonal d * (star Q * Q) := by rw [hQQ, one_mul, mul_one]
      _ = star Q * (Q * diagonal d * star Q) * Q := by simp only [mul_assoc]
  refine ⟨Q, d, hQ, hUQ, ?_, ?_, ?_⟩
  · have hdet := (Matrix.mem_specialUnitaryGroup_iff.mp U.property).2
    rw [← det_diagonal, hdiag, det_mul, det_mul, mul_comm (star Q).det, mul_assoc, ← det_mul,
      hQQ, det_one, mul_one, hdet]
  · have hu : diagonal d ∈ unitary (Matrix n n ℂ) := by
      rw [hdiag]
      exact mul_mem (mul_mem (Unitary.star_mem hQ) U.property.1) hQ
    have h1 := Unitary.star_mul_self_of_mem hu
    rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      ← diagonal_one] at h1
    intro j
    exact congrFun (diagonal_injective h1) j
  · intro j
    have hsub : diagonal (fun j => d j - 1) = star Q * ((U : Matrix n n ℂ) - 1) * Q := by
      rw [mul_sub, sub_mul, mul_one, hQQ, ← hdiag, ← diagonal_one, diagonal_sub]
    calc ‖d j - 1‖ ≤ ‖fun j => d j - 1‖ := norm_le_pi_norm (fun j => d j - 1) j
      _ = ‖diagonal (fun j => d j - 1)‖ := (l2_opNorm_diagonal _).symm
      _ = ‖(U : Matrix n n ℂ) - 1‖ := by rw [hsub, norm_star_mul_mul_of_unitary hQ]

end Diagonalization

/-! ### `SU(2)` acting on two coordinates of `ℂ^n` -/

section PairEmbedding

variable {n : Type*} [Fintype n] [DecidableEq n]

open QuantumCircuit

/-- The two-level embedding with the identity part removed: `g ↦ twoLevel a b g - twoLevel a b 0`
is a non-unital star algebra homomorphism `M₂(ℂ) → Mₙ(ℂ)`. -/
def pairHom {a b : n} (hab : a ≠ b) : Matrix (Fin 2) (Fin 2) ℂ →⋆ₙₐ[ℂ] Matrix n n ℂ where
  toFun g := twoLevel a b g - twoLevel a b 0
  map_smul' c g := by
    ext x y
    simp only [twoLevel, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      MonoidHom.id_apply, Matrix.zero_apply]
    split_ifs <;> simp
  map_zero' := sub_self _
  map_add' g h := by
    ext x y
    simp only [twoLevel, Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply]
    split_ifs <;> ring
  map_mul' g h := by
    change twoLevel a b (g * h) - twoLevel a b 0 =
      (twoLevel a b g - twoLevel a b 0) * (twoLevel a b h - twoLevel a b 0)
    rw [mul_sub, sub_mul, sub_mul, twoLevel_mul hab, twoLevel_mul hab, twoLevel_mul hab,
      twoLevel_mul hab, mul_zero, zero_mul, zero_mul]
    abel
  map_star' g := by
    change twoLevel a b gᴴ - twoLevel a b 0 = (twoLevel a b g - twoLevel a b 0)ᴴ
    rw [conjTranspose_sub, twoLevel_conjTranspose, twoLevel_conjTranspose, conjTranspose_zero]

theorem pairHom_sub_one {a b : n} (hab : a ≠ b) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    pairHom hab (g - 1) = twoLevel a b g - 1 := by
  rw [map_sub]
  change (twoLevel a b g - twoLevel a b 0) - (twoLevel a b 1 - twoLevel a b 0) = _
  rw [twoLevel_one]
  abel

/-- **Norm transfer through a two-level embedding**: `‖twoLevel a b g - 1‖ ≤ ‖g - 1‖` (a
non-unital star homomorphism of C⋆-algebras is contractive). -/
theorem norm_twoLevel_sub_one_le {a b : n} (hab : a ≠ b) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖twoLevel a b g - 1‖ ≤ ‖g - 1‖ := by
  rw [← pairHom_sub_one hab]
  exact NonUnitalStarAlgHom.norm_apply_le (pairHom hab) (g - 1)

/-- `SU(2)` acting on the coordinates `a, b` of `ℂ^n`, as a group homomorphism
`SU(2) → SU(n)`. -/
def pairSU {a b : n} (hab : a ≠ b) : SU[F2] →* SU[n] where
  toFun g := ⟨twoLevel a b (g : Matrix F2 F2 ℂ), by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    exact ⟨twoLevel_mem_unitary hab g.property.1, (det_twoLevel hab _).trans g.property.2⟩⟩
  map_one' := Subtype.ext (twoLevel_one a b)
  map_mul' g h := Subtype.ext (twoLevel_mul hab _ _).symm

@[simp] theorem coe_pairSU {a b : n} (hab : a ≠ b) (g : SU[F2]) :
    ((pairSU hab g : SU[n]) : Matrix n n ℂ) = twoLevel a b (g : Matrix F2 F2 ℂ) := rfl

theorem norm_pairSU_sub_one_le {a b : n} (hab : a ≠ b) (g : SU[F2]) :
    ‖((pairSU hab g : SU[n]) : Matrix n n ℂ) - 1‖ ≤ ‖(g : Matrix F2 F2 ℂ) - 1‖ :=
  norm_twoLevel_sub_one_le hab _

omit [Fintype n] in
/-- A two-level diagonal matrix is diagonal. -/
theorem twoLevel_diagonal {a b : n} (hab : a ≠ b) (v : Fin 2 → ℂ) :
    twoLevel a b (diagonal v) =
      diagonal fun x => if x = a then v 0 else if x = b then v 1 else 1 := by
  ext x y
  simp only [twoLevel, of_apply, diagonal_apply, twoLevelIdx]
  by_cases hxy : x = y
  · subst hxy
    by_cases hxa : x = a
    · simp [hxa]
    · by_cases hxb : x = b
      · simp [hxb, Ne.symm hab]
      · simp [hxa, hxb]
  · by_cases hxa : x = a <;> by_cases hya : y = a <;> by_cases hxb : x = b <;>
      by_cases hyb : y = b <;> simp_all

/-- Conjugation by a unitary `Q` as an endomorphism of `SU(n)`. -/
def conjSU {Q : Matrix n n ℂ} (hQ : Q ∈ unitary (Matrix n n ℂ)) : SU[n] →* SU[n] where
  toFun A := ⟨Q * (A : Matrix n n ℂ) * star Q, by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨mul_mem (mul_mem hQ A.property.1) (Unitary.star_mem hQ), ?_⟩
    rw [det_mul, det_mul, mul_comm Q.det, mul_assoc, ← det_mul,
      Unitary.mul_star_self_of_mem hQ, det_one, mul_one]
    exact (Matrix.mem_specialUnitaryGroup_iff.mp A.property).2⟩
  map_one' := Subtype.ext (by simp [Unitary.mul_star_self_of_mem hQ])
  map_mul' A B := Subtype.ext (by
    change Q * ((A : Matrix n n ℂ) * B) * star Q =
      Q * (A : Matrix n n ℂ) * star Q * (Q * (B : Matrix n n ℂ) * star Q)
    calc Q * ((A : Matrix n n ℂ) * B) * star Q
        = Q * (A : Matrix n n ℂ) * 1 * (B : Matrix n n ℂ) * star Q := by
          simp only [mul_one, mul_assoc]
      _ = _ := by rw [← Unitary.star_mul_self_of_mem hQ]; simp only [mul_assoc])

@[simp] theorem coe_conjSU {Q : Matrix n n ℂ} (hQ : Q ∈ unitary (Matrix n n ℂ)) (A : SU[n]) :
    ((conjSU hQ A : SU[n]) : Matrix n n ℂ) = Q * (A : Matrix n n ℂ) * star Q := rfl

theorem norm_conjSU_sub_one {Q : Matrix n n ℂ} (hQ : Q ∈ unitary (Matrix n n ℂ)) (A : SU[n]) :
    ‖((conjSU hQ A : SU[n]) : Matrix n n ℂ) - 1‖ = ‖(A : Matrix n n ℂ) - 1‖ := by
  rw [coe_conjSU, ← norm_mul_mul_star_of_unitary hQ ((A : Matrix n n ℂ) - 1), mul_sub, sub_mul,
    mul_one, Unitary.mul_star_self_of_mem hQ]

omit [DecidableEq n] in
theorem coe_list_prod_specialUnitary [DecidableEq n] (l : List SU[n]) :
    ((l.prod : SU[n]) : Matrix n n ℂ) = (l.map Subtype.val).prod := by
  induction l with
  | nil => rfl
  | cons g l ih => rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih]; rfl

/-- A list product of diagonal matrices is diagonal. -/
theorem list_prod_ofFn_diagonal : ∀ {m : ℕ} (f : Fin m → n → ℂ),
    (List.ofFn fun k => diagonal (f k)).prod = diagonal fun x => ∏ k, f k x
  | 0, f => by simp
  | m + 1, f => by
    rw [List.ofFn_succ, List.prod_cons, list_prod_ofFn_diagonal, diagonal_mul_diagonal]
    congr 1
    funext x
    rw [Fin.prod_univ_succ]

end PairEmbedding

/-! ### Products of balanced commutators in `SU(n)` -/

section CommProducts

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Balanced commutator products**: every `U ∈ SU(n)` with `‖U - 1‖ ≤ r` is a product of `m`
group commutators `V_i W_i V_i⁻¹ W_i⁻¹` with `‖V_i - 1‖, ‖W_i - 1‖ ≤ C √‖U - 1‖`. For `m = 1`
this is `HasBalancedCommutators n C r`. -/
def HasCommProducts (n : Type*) [Fintype n] [DecidableEq n] (m : ℕ) (C r : ℝ) : Prop :=
  ∀ U : SU[n], ‖(U : Matrix n n ℂ) - 1‖ ≤ r →
    ∃ V W : Fin m → SU[n], U = (List.ofFn fun i => V i * W i * (V i)⁻¹ * (W i)⁻¹).prod ∧
      ∀ i, ‖(V i : Matrix n n ℂ) - 1‖ ≤ C * √‖(U : Matrix n n ℂ) - 1‖ ∧
        ‖(W i : Matrix n n ℂ) - 1‖ ≤ C * √‖(U : Matrix n n ℂ) - 1‖

/-- A single balanced commutator is a product of one. -/
theorem HasBalancedCommutators.hasCommProducts {C r : ℝ} (h : HasBalancedCommutators n C r) :
    HasCommProducts n 1 C r := by
  intro U hU
  obtain ⟨V, W, hVW, hV, hW⟩ := h U hU
  exact ⟨fun _ => V, fun _ => W, by simp [hVW], fun _ => ⟨hV, hW⟩⟩

/-- The diagonal `SU(2)` element `diag(z, z̄)` for `|z| = 1`. -/
def diagSU2 {z : ℂ} (hz : star z * z = 1) : SU[F2] :=
  ⟨diagonal fun x : F2 => if x = 0 then z else star z, by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
    refine ⟨?_, ?_⟩
    · rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext x
      by_cases hx : x = 0
      · simp only [Pi.star_apply, hx, ↓reduceIte]
        exact hz
      · simp only [Pi.star_apply, hx, ↓reduceIte, star_star]
        rw [mul_comm]
        exact hz
    · rw [det_diagonal]
      change (∏ i : Fin 2, (if (i : F2) = 0 then z else star z)) = 1
      rw [Fin.prod_univ_two]
      simp only [show ((1 : Fin 2) : F2) ≠ 0 by decide, ↓reduceIte]
      rw [mul_comm]
      exact hz⟩

theorem norm_diagSU2_sub_one {z : ℂ} (hz : star z * z = 1) :
    ‖((diagSU2 hz : SU[F2]) : Matrix F2 F2 ℂ) - 1‖ = ‖z - 1‖ := by
  change ‖diagonal (fun x : F2 => if x = 0 then z else star z) - 1‖ = _
  rw [← diagonal_one, diagonal_sub, l2_opNorm_diagonal]
  apply le_antisymm
  · refine pi_norm_le_iff_of_nonneg (norm_nonneg _) |>.mpr fun x => ?_
    by_cases hx : x = 0
    · simp only [hx, ↓reduceIte, le_refl]
    · simp only [hx, ↓reduceIte]
      rw [show star z - 1 = star (z - 1) by rw [star_sub, star_one], norm_star]
  · have := norm_le_pi_norm (fun x : F2 => (if x = 0 then z else star z) - (1 : F2 → ℂ) x) 0
    simpa using this

/-- **Every special unitary near `1` is a product of `n - 1` balanced commutators**
(the substitute, for `SU(n)`, of the balanced commutator of Dawson–Nielsen, Section 4.1).
Write `U = Q diag(d) Q⋆`, fix a coordinate `i₀`, and factor
`diag(d) = ∏_{j ≠ i₀} diag_{j, i₀}(d_j, d̄_j)` (the last coordinate collects
`∏_{j ≠ i₀} d̄_j = d_{i₀}` since `∏ d_j = 1`). Each factor is a two-level `SU(2)` element,
hence a balanced commutator in its `SU(2)` (`su2_exists_balanced_groupComm`), and two-level
embeddings and conjugation by `Q` do not increase `‖· - 1‖`. -/
theorem hasCommProducts_specialUnitary :
    HasCommProducts n (Fintype.card n - 1) 1 1 := by
  intro U hU
  rcases isEmpty_or_nonempty n with hn | ⟨⟨i₀⟩⟩
  · have hcard : Fintype.card n - 1 = 0 := by simp
    refine ⟨fun _ => 1, fun _ => 1, ?_, fun i => absurd i.isLt (by omega)⟩
    apply Subtype.ext
    exact Subsingleton.elim _ _
  obtain ⟨Q, d, hQ, hUQ, hprod, hunit, hd⟩ :=
    exists_diagonal_specialUnitary U (hU.trans_lt (by norm_num))
  have hcard : Fintype.card {j // j ≠ i₀} = Fintype.card n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  set e : Fin (Fintype.card n - 1) ≃ {j // j ≠ i₀} := (Fintype.equivFinOfCardEq hcard).symm
  -- the two-level diagonal factors and their balanced commutators
  set g : Fin (Fintype.card n - 1) → SU[F2] := fun k => diagSU2 (hunit (e k))
  have hdec := fun k => su2_exists_balanced_groupComm (g k)
  choose V' W' hVW' hV' hW' using hdec
  set φ : Fin (Fintype.card n - 1) → SU[F2] →* SU[n] := fun k =>
    (conjSU hQ).comp (pairSU (e k).property)
  refine ⟨fun k => φ k (V' k), fun k => φ k (W' k), ?_, fun k => ?_⟩
  · have hcomm : ∀ k, φ k (V' k) * φ k (W' k) * (φ k (V' k))⁻¹ * (φ k (W' k))⁻¹ =
        conjSU hQ (pairSU (e k).property (g k)) := by
      intro k
      rw [hVW' k]
      simp only [map_mul, map_inv, φ, MonoidHom.comp_apply]
    simp_rw [hcomm]
    have hmap : (List.ofFn fun k => conjSU hQ (pairSU (e k).property (g k))) =
        (List.ofFn fun k => pairSU (e k).property (g k)).map (conjSU hQ) := by
      rw [List.map_ofFn]; rfl
    rw [hmap, ← map_list_prod]
    apply Subtype.ext
    rw [coe_conjSU, hUQ]
    congr 2
    -- the product of the two-level diagonal factors is `diag(d)`
    rw [show ((List.ofFn fun k => pairSU (e k).property (g k)).prod : Matrix n n ℂ) =
        (List.ofFn fun k => ((pairSU (e k).property (g k) : SU[n]) : Matrix n n ℂ)).prod from by
      rw [coe_list_prod_specialUnitary, List.map_ofFn]; rfl]
    have hfac : ∀ k, ((pairSU (e k).property (g k) : SU[n]) : Matrix n n ℂ) =
        diagonal fun x => if x = (e k : n) then d (e k) else if x = i₀ then star (d (e k))
          else 1 := by
      intro k
      rw [coe_pairSU]
      exact twoLevel_diagonal (e k).property _
    simp_rw [hfac]
    rw [list_prod_ofFn_diagonal]
    congr 1
    funext x
    rw [Equiv.prod_comp e (fun j : {j // j ≠ i₀} =>
      if x = (j : n) then d j else if x = i₀ then star (d j) else 1)]
    by_cases hx : x = i₀
    · subst hx
      have hne : ∀ j : {j // j ≠ x}, x ≠ (j : n) := fun j h => j.property h.symm
      simp only [hne, ↓reduceIte]
      have hsplit : d x * ∏ j : {j // j ≠ x}, d j = 1 := by
        rw [← hprod, Fintype.prod_eq_mul_prod_compl x d]
        congr 1
        exact (Finset.prod_subtype _ (fun j => by simp) _).symm
      rw [← star_prod (s := Finset.univ) (f := fun j : {j // j ≠ x} => d j)]
      symm
      calc star (∏ j : {j // j ≠ x}, d j)
          = star (star (d x) * (d x * ∏ j : {j // j ≠ x}, d j)) := by
            rw [← mul_assoc, hunit x, one_mul]
        _ = d x := by rw [hsplit, mul_one, star_star]
    · have : (∏ j : {j // j ≠ i₀}, if x = (j : n) then d j else if x = i₀ then star (d j)
          else 1) = ∏ j : {j // j ≠ i₀}, if (⟨x, hx⟩ : {j // j ≠ i₀}) = j then d j else 1 := by
        refine Finset.prod_congr rfl fun j _ => ?_
        simp only [hx, ↓reduceIte, Subtype.ext_iff]
      rw [this, Finset.prod_ite_eq Finset.univ (⟨x, hx⟩ : {j // j ≠ i₀}) (fun j => d j)]
      simp
  · have hg : ‖((g k : SU[F2]) : Matrix F2 F2 ℂ) - 1‖ ≤ ‖(U : Matrix n n ℂ) - 1‖ := by
      rw [norm_diagSU2_sub_one]; exact hd _
    have hsq := Real.sqrt_le_sqrt hg
    refine ⟨?_, ?_⟩
    · simp only [φ, MonoidHom.comp_apply, one_mul]
      rw [norm_conjSU_sub_one]
      exact (norm_pairSU_sub_one_le _ _).trans ((hV' k).trans hsq)
    · simp only [φ, MonoidHom.comp_apply, one_mul]
      rw [norm_conjSU_sub_one]
      exact (norm_pairSU_sub_one_le _ _).trans ((hW' k).trans hsq)

end CommProducts

/-! ### The Solovay–Kitaev algorithm with products of commutators -/

section AlgorithmM

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The word `l_V l_W l_V⁻¹ l_W⁻¹` of a group commutator of two words. -/
def commWord (lV lW : List SU[n]) : List SU[n] :=
  lV ++ lW ++ wordInv lV ++ wordInv lW

theorem length_commWord (lV lW : List SU[n]) :
    (commWord lV lW).length = 2 * lV.length + 2 * lW.length := by
  simp only [commWord, List.length_append, length_wordInv]
  ring

theorem prod_commWord (lV lW : List SU[n]) :
    (commWord lV lW).prod = lV.prod * lW.prod * lV.prod⁻¹ * lW.prod⁻¹ := by
  simp only [commWord, List.prod_append, prod_wordInv]

theorem IsWord.commWord {S : Set SU[n]} (hS : IsInvClosed S) {lV lW : List SU[n]}
    (hV : IsWord S lV) (hW : IsWord S lW) : IsWord S (SolovayKitaev.commWord lV lW) :=
  ((hV.append hW).append (hV.wordInv hS)).append (hW.wordInv hS)

/-- One step of the generalized recursion: the commutator words of `m` pairs of words, followed
by the previous approximation `l₀`. -/
def skCombineM {m : ℕ} (lV lW : Fin m → List SU[n]) (l₀ : List SU[n]) : List SU[n] :=
  (List.ofFn fun i => commWord (lV i) (lW i)).flatten ++ l₀

theorem length_skCombineM {m : ℕ} (lV lW : Fin m → List SU[n]) (l₀ : List SU[n]) :
    (skCombineM lV lW l₀).length =
      ∑ i, (2 * (lV i).length + 2 * (lW i).length) + l₀.length := by
  simp only [skCombineM, List.length_append, List.length_flatten, List.map_ofFn,
    Function.comp_def, length_commWord, List.sum_ofFn]

theorem prod_skCombineM {m : ℕ} (lV lW : Fin m → List SU[n]) (l₀ : List SU[n]) :
    (skCombineM lV lW l₀).prod =
      (List.ofFn fun i => (lV i).prod * (lW i).prod * (lV i).prod⁻¹ * (lW i).prod⁻¹).prod *
        l₀.prod := by
  simp only [skCombineM, List.prod_append, List.prod_flatten, List.map_ofFn, Function.comp_def,
    prod_commWord]

theorem IsWord.skCombineM {S : Set SU[n]} (hS : IsInvClosed S) {m : ℕ}
    {lV lW : Fin m → List SU[n]} {l₀ : List SU[n]} (hV : ∀ i, IsWord S (lV i))
    (hW : ∀ i, IsWord S (lW i)) (h₀ : IsWord S l₀) :
    IsWord S (SolovayKitaev.skCombineM lV lW l₀) := by
  refine IsWord.append ?_ h₀
  intro g hg
  obtain ⟨l, hl, hgl⟩ := List.mem_flatten.mp hg
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
  exact (IsWord.commWord hS (hV i) (hW i)) g hgl

theorem coe_mul_sub_coe_mul (A B P : SU[n]) :
    ((A * P : SU[n]) : Matrix n n ℂ) - ((B * P : SU[n]) : Matrix n n ℂ) =
      ((A : Matrix n n ℂ) - B) * (P : Matrix n n ℂ) := by
  rw [sub_mul]; rfl

theorem coe_prod_ofFn_groupComm {m : ℕ} (A B : Fin m → SU[n]) :
    (((List.ofFn fun i => A i * B i * (A i)⁻¹ * (B i)⁻¹).prod : SU[n]) : Matrix n n ℂ) =
      (List.ofFn fun i => groupComm (A i : Matrix n n ℂ) (B i : Matrix n n ℂ)).prod := by
  rw [coe_list_prod_specialUnitary, List.map_ofFn]
  rfl

/-- The recursion constant `c = max 1 (m (4C² + 4C + 2))`: one step turns `ε` into
`c ε^{3/2}`. -/
noncomputable def skConstM (m : ℕ) (C : ℝ) : ℝ :=
  max 1 (m * skConst C)

theorem one_le_skConstM (m : ℕ) (C : ℝ) : 1 ≤ skConstM m C := le_max_left _ _

theorem le_skConstM (m : ℕ) (C : ℝ) : (m : ℝ) * skConst C ≤ skConstM m C := le_max_right _ _

/-- **Error analysis of one step with `m` commutators**: if `Δ = U (∏ l₀)⁻¹` is the product of
the `m` balanced commutators `[V_i, W_i]` (`‖V_i - 1‖, ‖W_i - 1‖ ≤ C √ε`, `ε ≤ 1`) and the words
`l_{V_i}, l_{W_i}` approximate `V_i, W_i` within `ε`, then `skCombineM` approximates `U` within
`m (4C² + 4C + 2) ε^{3/2}`. -/
theorem norm_prod_skCombineM_sub_le {m : ℕ} {U : SU[n]} {V W : Fin m → SU[n]}
    {l₀ : List SU[n]} {lV lW : Fin m → List SU[n]} {C ε : ℝ} (hC : 0 ≤ C) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1)
    (hVW : U * l₀.prod⁻¹ = (List.ofFn fun i => V i * W i * (V i)⁻¹ * (W i)⁻¹).prod)
    (hV : ∀ i, ‖(V i : Matrix n n ℂ) - 1‖ ≤ C * √ε)
    (hW : ∀ i, ‖(W i : Matrix n n ℂ) - 1‖ ≤ C * √ε)
    (hlV : ∀ i, ‖(((lV i).prod : SU[n]) : Matrix n n ℂ) - V i‖ ≤ ε)
    (hlW : ∀ i, ‖(((lW i).prod : SU[n]) : Matrix n n ℂ) - W i‖ ≤ ε) :
    ‖(((skCombineM lV lW l₀).prod : SU[n]) : Matrix n n ℂ) - U‖ ≤
      m * skConst C * ε * √ε := by
  have hU : U = (List.ofFn fun i => V i * W i * (V i)⁻¹ * (W i)⁻¹).prod * l₀.prod := by
    rw [← hVW, inv_mul_cancel_right]
  subst hU
  rw [prod_skCombineM]
  rw [coe_mul_sub_coe_mul]
  rw [CStarRing.norm_mul_mem_unitary _ (coe_mem_unitary _)]
  rw [coe_prod_ofFn_groupComm, coe_prod_ofFn_groupComm]
  refine (norm_prod_ofFn_sub_le
    (fun i => groupComm ((V i : SU[n]) : Matrix n n ℂ) ((W i : SU[n]) : Matrix n n ℂ))
    (fun i => groupComm ((((lV i).prod : SU[n])) : Matrix n n ℂ)
      (((lW i).prod : SU[n]) : Matrix n n ℂ))
    (fun i => groupComm_mem_unitary (coe_mem_unitary (V i)) (coe_mem_unitary (W i)))
    (fun i => groupComm_mem_unitary (coe_mem_unitary (lV i).prod)
      (coe_mem_unitary (lW i).prod))).trans ?_
  calc ∑ i, ‖groupComm ((((lV i).prod : SU[n])) : Matrix n n ℂ)
          (((lW i).prod : SU[n]) : Matrix n n ℂ) -
        groupComm ((V i : SU[n]) : Matrix n n ℂ) ((W i : SU[n]) : Matrix n n ℂ)‖
      ≤ ∑ _i : Fin m, skConst C * ε * √ε :=
        Finset.sum_le_sum fun i _ => norm_groupComm_sub_le_skConst (coe_mem_unitary (V i))
          (coe_mem_unitary (W i)) (coe_mem_unitary (lV i).prod) (coe_mem_unitary (lW i).prod)
          hC hε0 hε1 (hV i) (hW i) (hlV i) (hlW i)
    _ = m * skConst C * ε * √ε := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **The Solovay–Kitaev algorithm with `m` commutators per step.** Given a base
approximation routine and a routine `decomp` writing `Δ` near `1` as a product of `m`
commutators, the level-`k + 1` approximation of `U` is
`[Ṽ₁, W̃₁] ⋯ [Ṽ_m, W̃_m] U'`, where `U'` is the level-`k` approximation of `U`,
`(V_i, W_i) = decomp (U U'⁻¹) i`, and `Ṽ_i, W̃_i` are the level-`k` approximations of `V_i, W_i`.
For `m = 1` this is Dawson–Nielsen's `Solovay-Kitaev(U, n)` (`skApprox`). -/
def skApproxM {m : ℕ} (base : SU[n] → List SU[n]) (decomp : SU[n] → Fin m → SU[n] × SU[n]) :
    ℕ → SU[n] → List SU[n]
  | 0, U => base U
  | k + 1, U =>
    let l₀ := skApproxM base decomp k U
    let VW := decomp (U * l₀.prod⁻¹)
    skCombineM (fun i => skApproxM base decomp k (VW i).1)
      (fun i => skApproxM base decomp k (VW i).2) l₀

theorem skApproxM_zero {m : ℕ} (base : SU[n] → List SU[n])
    (decomp : SU[n] → Fin m → SU[n] × SU[n]) (U : SU[n]) :
    skApproxM base decomp 0 U = base U := rfl

theorem skApproxM_succ {m : ℕ} (base : SU[n] → List SU[n])
    (decomp : SU[n] → Fin m → SU[n] × SU[n]) (k : ℕ) (U : SU[n]) :
    skApproxM base decomp (k + 1) U =
      skCombineM
        (fun i => skApproxM base decomp k (decomp (U * (skApproxM base decomp k U).prod⁻¹) i).1)
        (fun i => skApproxM base decomp k (decomp (U * (skApproxM base decomp k U).prod⁻¹) i).2)
        (skApproxM base decomp k U) := rfl

/-- The level-`k` word has length at most `(4m + 1)^k L₀`. -/
theorem length_skApproxM_le {m : ℕ} {base : SU[n] → List SU[n]} {L₀ : ℕ}
    (hbase : ∀ U, (base U).length ≤ L₀) (decomp : SU[n] → Fin m → SU[n] × SU[n]) (k : ℕ)
    (U : SU[n]) : (skApproxM base decomp k U).length ≤ (4 * m + 1) ^ k * L₀ := by
  induction k generalizing U with
  | zero => rw [skApproxM_zero, pow_zero, one_mul]; exact hbase U
  | succ k ih =>
    rw [skApproxM_succ, length_skCombineM, pow_succ]
    set B := (4 * m + 1) ^ k * L₀
    have hsum : ∑ i : Fin m, (2 * (skApproxM base decomp k
        (decomp (U * (skApproxM base decomp k U).prod⁻¹) i).1).length +
        2 * (skApproxM base decomp k
        (decomp (U * (skApproxM base decomp k U).prod⁻¹) i).2).length) ≤ ∑ _i : Fin m, 4 * B :=
      Finset.sum_le_sum fun i _ => by
        have h1 := ih (decomp (U * (skApproxM base decomp k U).prod⁻¹) i).1
        have h2 := ih (decomp (U * (skApproxM base decomp k U).prod⁻¹) i).2
        omega
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    have h3 := ih U
    calc _ ≤ m * (4 * B) + B := Nat.add_le_add hsum h3
      _ = (4 * m + 1) ^ k * (4 * m + 1) * L₀ := by simp only [B]; ring

theorem isWord_skApproxM {S : Set SU[n]} (hS : IsInvClosed S) {m : ℕ}
    {base : SU[n] → List SU[n]} (hbase : ∀ U, IsWord S (base U))
    (decomp : SU[n] → Fin m → SU[n] × SU[n]) (k : ℕ) (U : SU[n]) :
    IsWord S (skApproxM base decomp k U) := by
  induction k generalizing U with
  | zero => exact hbase U
  | succ k ih => exact IsWord.skCombineM hS (fun _ => ih _) (fun _ => ih _) (ih U)

/-- A routine `decomp` returning `m` balanced commutators with constant `C` on the `r`-ball. -/
def IsCommProductsDecomp {m : ℕ} (decomp : SU[n] → Fin m → SU[n] × SU[n]) (C r : ℝ) : Prop :=
  ∀ Δ : SU[n], ‖(Δ : Matrix n n ℂ) - 1‖ ≤ r →
    Δ = (List.ofFn fun i => (decomp Δ i).1 * (decomp Δ i).2 * (decomp Δ i).1⁻¹ *
      (decomp Δ i).2⁻¹).prod ∧
    ∀ i, ‖((decomp Δ i).1 : Matrix n n ℂ) - 1‖ ≤ C * √‖(Δ : Matrix n n ℂ) - 1‖ ∧
      ‖((decomp Δ i).2 : Matrix n n ℂ) - 1‖ ≤ C * √‖(Δ : Matrix n n ℂ) - 1‖

theorem HasCommProducts.exists_decomp {m : ℕ} {C r : ℝ} (h : HasCommProducts n m C r) :
    ∃ decomp : SU[n] → Fin m → SU[n] × SU[n], IsCommProductsDecomp decomp C r := by
  classical
  refine ⟨fun Δ => if hΔ : ‖(Δ : Matrix n n ℂ) - 1‖ ≤ r then
      fun i => ((h Δ hΔ).choose i, (h Δ hΔ).choose_spec.choose i) else fun _ => (1, 1), ?_⟩
  intro Δ hΔ
  simp only [hΔ, dite_true]
  exact (h Δ hΔ).choose_spec.choose_spec

/-- **Correctness of the generalized algorithm**: if `base` has accuracy `ε₀ ≤ r`, `decomp`
returns `m` balanced commutators with constant `C` on the `r`-ball, and `c² ε₀ ≤ 1` for
`c = skConstM m C`, then the level-`k` word approximates `U` within `ε_k = skEps c ε₀ k`. -/
theorem norm_prod_skApproxM_sub_le {m : ℕ} {base : SU[n] → List SU[n]} {ε₀ : ℝ}
    (hbase : ∀ U : SU[n], ‖(((base U).prod : SU[n]) : Matrix n n ℂ) - U‖ ≤ ε₀)
    {decomp : SU[n] → Fin m → SU[n] × SU[n]} {C r : ℝ} (hC : 0 ≤ C)
    (hdecomp : IsCommProductsDecomp decomp C r) (hε₀ : 0 ≤ ε₀) (hε₀r : ε₀ ≤ r)
    (hsmall : skConstM m C ^ 2 * ε₀ ≤ 1) (k : ℕ) (U : SU[n]) :
    ‖(((skApproxM base decomp k U).prod : SU[n]) : Matrix n n ℂ) - U‖ ≤
      skEps (skConstM m C) ε₀ k := by
  have hc1 := one_le_skConstM m C
  have hc2 : 1 ≤ skConstM m C ^ 2 := by nlinarith
  have hε₀1 : ε₀ ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hc2 hε₀]
  induction k generalizing U with
  | zero => exact hbase U
  | succ k ih =>
    obtain ⟨h0, h1⟩ := skEps_nonneg_le (by linarith) hε₀ hsmall k
    set ε := skEps (skConstM m C) ε₀ k
    set l₀ := skApproxM base decomp k U
    set Δ : SU[n] := U * l₀.prod⁻¹
    have hΔ : ‖(Δ : Matrix n n ℂ) - 1‖ ≤ ε := by
      have h : (Δ : Matrix n n ℂ) - 1 =
          ((U : Matrix n n ℂ) - (l₀.prod : SU[n])) * star ((l₀.prod : SU[n]) : Matrix n n ℂ) := by
        change (U : Matrix n n ℂ) * star ((l₀.prod : SU[n]) : Matrix n n ℂ) - 1 = _
        rw [sub_mul, Unitary.mul_star_self_of_mem (coe_mem_unitary _)]
      rw [h, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem (coe_mem_unitary _)),
        norm_sub_rev]
      exact ih U
    obtain ⟨hVW, hVWn⟩ := hdecomp Δ (hΔ.trans (h1.trans hε₀r))
    have hsq : √‖(Δ : Matrix n n ℂ) - 1‖ ≤ √ε := Real.sqrt_le_sqrt hΔ
    rw [skApproxM_succ, skEps_succ]
    refine (norm_prod_skCombineM_sub_le hC h0 (h1.trans hε₀1) hVW
      (fun i => (hVWn i).1.trans (mul_le_mul_of_nonneg_left hsq hC))
      (fun i => (hVWn i).2.trans (mul_le_mul_of_nonneg_left hsq hC))
      (fun i => ih _) (fun i => ih _)).trans ?_
    have : 0 ≤ ε * √ε := by positivity
    calc (m : ℝ) * skConst C * ε * √ε = ((m : ℝ) * skConst C) * (ε * √ε) := by ring
      _ ≤ skConstM m C * (ε * √ε) := mul_le_mul_of_nonneg_right (le_skConstM m C) this
      _ = skConstM m C * ε * √ε := by ring

/-- **Level-`k` approximation with commutator products**: an `(L₀, ε₀)`-net gives a
`((4m + 1)^k L₀, ε_k)`-net. -/
theorem IsNet.sk_iterateM {S : Set SU[n]} (hS : IsInvClosed S) {m : ℕ} {C r : ℝ} (hC : 0 ≤ C)
    (hdec : HasCommProducts n m C r) {L₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (hε₀r : ε₀ ≤ r)
    (hsmall : skConstM m C ^ 2 * ε₀ ≤ 1) (hnet : IsNet S L₀ ε₀) (k : ℕ) :
    IsNet S ((4 * m + 1) ^ k * L₀) (skEps (skConstM m C) ε₀ k) := by
  choose base hbaseS hbaseL hbaseε using hnet
  obtain ⟨decomp, hdecomp⟩ := hdec.exists_decomp
  intro U
  exact ⟨skApproxM base decomp k U, isWord_skApproxM hS hbaseS decomp k U,
    length_skApproxM_le hbaseL decomp k U,
    norm_prod_skApproxM_sub_le hbaseε hC hdecomp hε₀ hε₀r hsmall k U⟩

end AlgorithmM

/-! ### Choosing the recursion depth -/

section Depth

/-- `b^m = ((3/2)^m)^{log b / log (3/2)}` for `b > 0`. -/
theorem pow_eq_rpow_log_div {b : ℝ} (hb : 0 < b) (m : ℕ) :
    b ^ m = ((3 / 2 : ℝ) ^ m) ^ (Real.log b / Real.log (3 / 2)) := by
  have hlog : Real.log (3 / 2) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.rpow_def_of_pos (by positivity), Real.log_pow,
    show (m : ℝ) * Real.log (3 / 2) * (Real.log b / Real.log (3 / 2)) = (m : ℝ) * Real.log b by
      field_simp,
    ← Real.log_pow, Real.exp_log (by positivity)]

/-- **Choice of the recursion depth.** If `c ≥ 1` and `x₀ = c² ε₀ < 1`, then for every
`0 < ε ≤ 1` there is a depth `k` with `ε_k = skEps c ε₀ k < ε` and, for every branching factor
`b ≥ 1`, `b^k ≤ 1 + b (log (1/ε) / log (1/x₀))^{log b / log (3/2)}`. -/
theorem exists_skDepth {c ε₀ ε : ℝ} (hc : 1 ≤ c) (hε₀ : 0 < ε₀) (hsmall : c ^ 2 * ε₀ < 1)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ k : ℕ, skEps c ε₀ k < ε ∧ ∀ b : ℝ, 1 ≤ b →
      b ^ k ≤ 1 + b * (Real.log (1 / ε) / Real.log (1 / (c ^ 2 * ε₀))) ^
        (Real.log b / Real.log (3 / 2)) := by
  have hc2 : 1 ≤ c ^ 2 := by nlinarith
  set x₀ := c ^ 2 * ε₀
  have hx₀ : 0 < x₀ := by positivity
  set a := Real.log (1 / x₀)
  have ha : 0 < a := Real.log_pos (by rw [lt_one_div (by norm_num) hx₀]; simpa using hsmall)
  set ℓ := Real.log (1 / ε)
  have hℓ : 0 ≤ ℓ := Real.log_nonneg (by rw [le_one_div (by norm_num) hε]; simpa using hε1)
  rcases lt_or_ge ε₀ ε with hlt | hle
  · refine ⟨0, hlt, fun b hb => ?_⟩
    have : 0 ≤ b * (ℓ / a) ^ (Real.log b / Real.log (3 / 2)) :=
      mul_nonneg (by linarith) (Real.rpow_nonneg (div_nonneg hℓ ha.le) _)
    rw [pow_zero]
    linarith
  · set y := c ^ 2 * ε
    have hy : 0 < y := by positivity
    have hyx : y ≤ x₀ := mul_le_mul_of_nonneg_left hle (by positivity)
    set R := Real.log (1 / y) / a
    have hR1 : 1 ≤ R := by
      rw [le_div_iff₀ ha, one_mul]
      exact Real.log_le_log (by positivity) (one_div_le_one_div_of_le hy hyx)
    have hRℓ : R ≤ ℓ / a := by
      apply div_le_div_of_nonneg_right _ ha.le
      apply Real.log_le_log (by positivity)
      apply one_div_le_one_div_of_le hε
      nlinarith
    have hex : ∃ k : ℕ, R < (3 / 2 : ℝ) ^ k := pow_unbounded_of_one_lt R (by norm_num)
    classical
    set k := Nat.find hex
    have hk : R < (3 / 2 : ℝ) ^ k := Nat.find_spec hex
    have hk0 : k ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hk
      linarith
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hmR : (3 / 2 : ℝ) ^ m ≤ R := by
      have := Nat.find_min hex (show m < k by omega)
      exact not_lt.mp this
    refine ⟨k, ?_, fun b hb => ?_⟩
    · have hcf := skEps_closed_form (by linarith : (0 : ℝ) ≤ c) hε₀.le k
      have hlt : x₀ ^ ((3 / 2 : ℝ) ^ k) < y := by
        rw [Real.rpow_def_of_pos hx₀, ← Real.exp_log hy]
        apply Real.exp_lt_exp.mpr
        have hlogx : Real.log x₀ = -a := by simp [a, Real.log_inv]
        have hlogy : Real.log y = -(R * a) := by
          simp [R, div_mul_cancel₀ _ ha.ne', Real.log_inv]
        rw [hlogx, hlogy]
        nlinarith
      have hc2pos : 0 < c ^ 2 := by positivity
      have : c ^ 2 * skEps c ε₀ k < c ^ 2 * ε := by rw [hcf]; exact hlt
      exact lt_of_mul_lt_mul_left this hc2pos.le
    · have hbm : b ^ m ≤ (ℓ / a) ^ (Real.log b / Real.log (3 / 2)) := by
        rw [pow_eq_rpow_log_div (by linarith) m]
        exact Real.rpow_le_rpow (by positivity) (hmR.trans hRℓ)
          (div_nonneg (Real.log_nonneg hb) (Real.log_pos (by norm_num)).le)
      rw [hm, pow_succ]
      have : 0 ≤ (ℓ / a) ^ (Real.log b / Real.log (3 / 2)) :=
        Real.rpow_nonneg (div_nonneg hℓ ha.le) _
      nlinarith

/-- `1 + b (ℓ / a)^κ ≤ (1 / (log 2)^κ + b / a^κ) ℓ^κ` whenever `ℓ ≥ log 2`. -/
theorem one_add_mul_div_rpow_le {a b ℓ κ : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hκ : 0 ≤ κ)
    (hℓ2 : Real.log 2 ≤ ℓ) :
    1 + b * (ℓ / a) ^ κ ≤ (1 / Real.log 2 ^ κ + b / a ^ κ) * ℓ ^ κ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hℓ : 0 < ℓ := hlog2.trans_le hℓ2
  have h1 : 1 ≤ ℓ ^ κ / Real.log 2 ^ κ := by
    rw [← Real.div_rpow hℓ.le hlog2.le]
    exact Real.one_le_rpow ((one_le_div hlog2).mpr hℓ2) hκ
  have h2 : (ℓ / a) ^ κ = ℓ ^ κ / a ^ κ := Real.div_rpow hℓ.le ha.le _
  have hpow : 0 < a ^ κ := Real.rpow_pos_of_pos ha _
  have hpow2 : 0 < Real.log 2 ^ κ := Real.rpow_pos_of_pos hlog2 _
  rw [h2]
  calc 1 + b * (ℓ ^ κ / a ^ κ) ≤ ℓ ^ κ / Real.log 2 ^ κ + b * (ℓ ^ κ / a ^ κ) := by linarith
    _ = (1 / Real.log 2 ^ κ + b / a ^ κ) * ℓ ^ κ := by field_simp

end Depth

/-! ### Theorem 15.1 for `SU(D)` -/

section Theorem

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The exponent `κ_m = log (4m + 1) / log (3/2)` of the generalized recursion
(`κ_1 = skExponent ≈ 3.97`). -/
noncomputable def skExponentM (m : ℕ) : ℝ :=
  Real.log (4 * m + 1) / Real.log (3 / 2)

theorem skExponentM_nonneg (m : ℕ) : 0 ≤ skExponentM m :=
  div_nonneg (Real.log_nonneg (by have := m.cast_nonneg (α := ℝ); linarith))
    (Real.log_pos (by norm_num)).le

theorem skExponentM_one : skExponentM 1 = skExponent := by
  simp only [skExponentM, skExponent]
  norm_num

/-- **The Solovay–Kitaev theorem with commutator products.** Let `S ⊆ SU(n)` be inverse-closed
with an `(L₀, ε₀)`-net, and suppose every `U` with `‖U - 1‖ ≤ r` is a product of `m` balanced
commutators with constant `C`, where `0 < ε₀ ≤ r` and `c² ε₀ < 1` for `c = skConstM m C`. Then
every `U ∈ SU(n)` is `ε`-approximated (`0 < ε ≤ 1`) by a word over `S` of length at most
`L₀ (1 + (4m + 1) (log (1/ε) / log (1/(c² ε₀)))^{κ_m})`. -/
theorem IsNet.solovayKitaevM {S : Set SU[n]} (hS : IsInvClosed S) {m : ℕ} {C r : ℝ}
    (hC : 0 ≤ C) (hdec : HasCommProducts n m C r) {L₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hε₀r : ε₀ ≤ r) (hsmall : skConstM m C ^ 2 * ε₀ < 1) (hnet : IsNet S L₀ ε₀) (U : SU[n])
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ l : List SU[n], IsWord S l ∧ ‖((l.prod : SU[n]) : Matrix n n ℂ) - U‖ < ε ∧
      (l.length : ℝ) ≤ L₀ * (1 + (4 * m + 1) * (Real.log (1 / ε) /
        Real.log (1 / (skConstM m C ^ 2 * ε₀))) ^ skExponentM m) := by
  obtain ⟨k, hkε, hkb⟩ := exists_skDepth (one_le_skConstM m C) hε₀ hsmall hε hε1
  obtain ⟨l, hl, hlen, hdist⟩ := hnet.sk_iterateM hS hC hdec hε₀.le hε₀r hsmall.le k U
  refine ⟨l, hl, hdist.trans_lt hkε, ?_⟩
  have hb : (1 : ℝ) ≤ 4 * m + 1 := by have := m.cast_nonneg (α := ℝ); linarith
  have hlen' : (l.length : ℝ) ≤ (4 * m + 1 : ℝ) ^ k * L₀ := by exact_mod_cast hlen
  have := hkb _ hb
  rw [mul_comm (L₀ : ℝ)]
  calc (l.length : ℝ) ≤ (4 * m + 1 : ℝ) ^ k * L₀ := hlen'
    _ ≤ _ := mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)

/-- `O(log^{κ_m} (1/ε))` form of `IsNet.solovayKitaevM`. -/
theorem IsNet.solovayKitaevM_polylog {S : Set SU[n]} (hS : IsInvClosed S) {m : ℕ} {C r : ℝ}
    (hC : 0 ≤ C) (hdec : HasCommProducts n m C r) {L₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hε₀r : ε₀ ≤ r) (hsmall : skConstM m C ^ 2 * ε₀ < 1) (hnet : IsNet S L₀ ε₀) :
    ∃ K : ℝ, ∀ (U : SU[n]) (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
      ∃ l : List SU[n], IsWord S l ∧ ‖((l.prod : SU[n]) : Matrix n n ℂ) - U‖ < ε ∧
        (l.length : ℝ) ≤ K * Real.log (1 / ε) ^ skExponentM m := by
  have hx₀ : 0 < skConstM m C ^ 2 * ε₀ := by
    have := one_le_skConstM m C; positivity
  set a := Real.log (1 / (skConstM m C ^ 2 * ε₀))
  have ha : 0 < a := Real.log_pos (by rw [lt_one_div (by norm_num) hx₀]; simpa using hsmall)
  refine ⟨L₀ * (1 / Real.log 2 ^ skExponentM m + (4 * m + 1) / a ^ skExponentM m), ?_⟩
  intro U ε hε hε2
  obtain ⟨l, hl, hdist, hlen⟩ := hnet.solovayKitaevM hS hC hdec hε₀ hε₀r hsmall U hε
    (by linarith)
  refine ⟨l, hl, hdist, hlen.trans ?_⟩
  have hℓ2 : Real.log 2 ≤ Real.log (1 / ε) :=
    Real.log_le_log (by norm_num) (by rw [le_one_div (by norm_num) hε]; linarith)
  have hb : (0 : ℝ) ≤ 4 * m + 1 := by positivity
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (one_add_mul_div_rpow_le ha hb (skExponentM_nonneg m) hℓ2)
    (Nat.cast_nonneg _)

/-- **Theorem 15.1 (Solovay–Kitaev) for `SU(D)`, every `D`.** Let `S ⊆ SU(n)` be a gate set
closed under inverses whose words are dense in `SU(n)`. Then there is a constant `K` such that
every `U ∈ SU(n)` is approximated within `ε ∈ (0, 1/2]` in the operator norm by a word over `S`
of length at most `K log^κ (1/ε)`, `κ = log (4D - 3) / log (3/2)` with `D = card n`. No
hypothesis on commutators is needed: `hasCommProducts_specialUnitary` supplies `D - 1`
balanced commutators. -/
theorem solovayKitaev_specialUnitary {S : Set SU[n]} (hS : IsInvClosed S)
    (hdense : Dense (Subgroup.closure S : Set SU[n])) :
    ∃ K : ℝ, ∀ (U : SU[n]) (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
      ∃ l : List SU[n], IsWord S l ∧ ‖((l.prod : SU[n]) : Matrix n n ℂ) - U‖ < ε ∧
        (l.length : ℝ) ≤ K * Real.log (1 / ε) ^ skExponentM (Fintype.card n - 1) := by
  set c := skConstM (Fintype.card n - 1) 1
  have hc1 : 1 ≤ c := one_le_skConstM _ _
  have hc2 : 0 < c ^ 2 := by positivity
  set ε₀ : ℝ := 1 / (2 * c ^ 2)
  have hε₀ : 0 < ε₀ := by positivity
  have hε₀r : ε₀ ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have hsmall : c ^ 2 * ε₀ < 1 := by
    simp only [ε₀]; field_simp; norm_num
  obtain ⟨L₀, hnet⟩ := exists_isNet_of_dense hS hdense hε₀
  exact hnet.solovayKitaevM_polylog hS zero_le_one hasCommProducts_specialUnitary hε₀ hε₀r
    hsmall

end Theorem

end SolovayKitaev
