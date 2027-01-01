/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Instances.Matrix

/-!
# Finitely many coherent vectors, realized in a finite dimension

The vacuum of a bosonic bath with Weyl operators `W(g) W(x) = e^{-i Im⟨g,x⟩/2} W(g + x)` and
`⟨Ω, W(x) Ω⟩ = e^{-‖x‖²/4}` gives the coherent vectors `c(x) = W(x) Ω` with the inner products

  `⟨c(x'), c(x)⟩ = exp(⟨x', x⟩/2 − ‖x'‖²/4 − ‖x‖²/4)`  (`coherentKernel`).

The Weyl relations with a nonzero symplectic form have no finite-dimensional representation. A
circuit, however, uses only finitely many vectors `x`. This file realizes those coherent vectors in
a finite-dimensional space, with the action of the Weyl operators on them, without assuming a
representation (`docs/research/baths/noncommuting_bath_proof.md`, Lemma 5).

* `posSemidef_exp_entrywise`: the entrywise exponential of a positive semidefinite matrix is
  positive semidefinite (Schur product theorem and the exponential series).
* `posSemidef_coherentKernel`: the kernel of finitely many coherent vectors is positive
  semidefinite.
* `exists_gram_realization`: a positive semidefinite matrix is the Gram matrix of vectors in
  `EuclideanSpace ℂ (Fin d)`.
* `exists_isometry_of_gram_eq`: two families with the same Gram matrix in a finite-dimensional
  space are related by a linear isometry of the space.
* `exists_weyl_step`: **the Weyl operator `W(g)` on finitely many coherent vectors** is a linear
  isometry `U` of the space with `U c(x_j) = e^{-i Im⟨g, x_j⟩/2} c(g + x_j)`.
-/

open Finset Matrix
open scoped Nat InnerProductSpace ComplexOrder

namespace CoherentRealization

variable {ι : Type*}

/-- The entrywise power of a matrix. -/
def hadamardPow (A : Matrix ι ι ℂ) (n : ℕ) : Matrix ι ι ℂ := of fun i j => A i j ^ n

theorem posSemidef_hadamardPow {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (n : ℕ) :
    (hadamardPow A n).PosSemidef := by
  induction n with
  | zero =>
    have e : hadamardPow A 0 = vecMulVec (fun _ => (1 : ℂ)) (star fun _ => (1 : ℂ)) := by
      ext i j; simp [hadamardPow, vecMulVec_apply]
    rw [e]
    exact posSemidef_vecMulVec_self_star _
  | succ n ih =>
    have e : hadamardPow A (n + 1) = hadamardPow A n ⊙ A := by
      ext i j; simp [hadamardPow, hadamard, pow_succ]
    rw [e]
    exact ih.hadamard hA

/-- **The entrywise exponential of a positive semidefinite matrix is positive semidefinite.** -/
theorem posSemidef_exp_entrywise {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    (of fun i j => Complex.exp (A i j)).PosSemidef := by
  have h : HasSum (fun n => ((n ! : ℂ)⁻¹) • hadamardPow A n) (of fun i j => Complex.exp (A i j)) :=
    by
    refine Pi.hasSum.2 fun i => Pi.hasSum.2 fun j => ?_
    have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (A i j)
    rw [← Complex.exp_eq_exp_ℂ] at h
    simpa [hadamardPow] using h
  refine PosSemidef.of_hasSum h fun n => (posSemidef_hadamardPow hA n).smul ?_
  exact inv_nonneg.2 (by exact_mod_cast Nat.zero_le _)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **The inner products of coherent vectors**: `exp(⟨x', x⟩/2 − ‖x'‖²/4 − ‖x‖²/4)`. -/
noncomputable def coherentKernel (x' x : H) : ℂ :=
  Complex.exp (⟪x', x⟫_ℂ / 2 - ((‖x'‖ ^ 2 / 4 : ℝ) : ℂ) - ((‖x‖ ^ 2 / 4 : ℝ) : ℂ))

/-- **The kernel of finitely many coherent vectors is positive semidefinite.** -/
theorem posSemidef_coherentKernel (x : ι → H) :
    (of fun i j => coherentKernel (x i) (x j)).PosSemidef := by
  set a : ι → ℂ := fun i => ((Real.exp (-(‖x i‖ ^ 2 / 4)) : ℝ) : ℂ)
  have hg : ((1 / 2 : ℂ) • gram ℂ x).PosSemidef :=
    (posSemidef_gram ℂ x).smul (Complex.nonneg_iff.2 ⟨by norm_num, by norm_num⟩)
  have h1 := (posSemidef_exp_entrywise hg).hadamard (posSemidef_vecMulVec_self_star a)
  convert h1 using 1
  ext i j
  simp only [of_apply, hadamard, vecMulVec_apply, a, Pi.star_apply,
    Complex.star_def, Complex.conj_ofReal, coherentKernel]
  rw [Matrix.smul_apply, gram_apply, smul_eq_mul]
  rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **A positive semidefinite matrix is a Gram matrix** of vectors in a finite dimension. -/
theorem exists_gram_realization [Finite ι] {M : Matrix ι ι ℂ} (hM : M.PosSemidef) :
    ∃ (d : ℕ) (c : ι → EuclideanSpace ℂ (Fin d)), ∀ j k, ⟪c j, c k⟫_ℂ = M j k := by
  obtain ⟨d, v, hv⟩ := posSemidef_iff_eq_sum_vecMulVec.1 hM
  refine ⟨d, fun j => WithLp.toLp 2 fun i => star (v i j), fun j k => ?_⟩
  rw [hv, EuclideanSpace.inner_eq_star_dotProduct, Matrix.sum_apply]
  simp only [dotProduct, Pi.star_apply, star_star, vecMulVec_apply]
  exact sum_congr rfl fun i _ => mul_comm _ _

section Isometry

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {κ : Type*} [Finite κ]

/-- **Two families with the same Gram matrix are related by a linear isometry of the space.** -/
theorem exists_isometry_of_gram_eq (c d : κ → V) (h : ∀ j k, ⟪c j, c k⟫_ℂ = ⟪d j, d k⟫_ℂ) :
    ∃ U : V →ₗᵢ[ℂ] V, ∀ j, U (c j) = d j := by
  classical
  have := Fintype.ofFinite κ
  set T : (κ → ℂ) →ₗ[ℂ] V := Fintype.linearCombination ℂ c
  set T' : (κ → ℂ) →ₗ[ℂ] V := Fintype.linearCombination ℂ d
  have hinner : ∀ a, ⟪T' a, T' a⟫_ℂ = ⟪T a, T a⟫_ℂ := by
    intro a
    simp only [T, T', Fintype.linearCombination_apply, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right, h]
  have hnorm : ∀ a, ‖T' a‖ = ‖T a‖ := by
    intro a
    have h1 := hinner a
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    have h2 : ‖T' a‖ ^ 2 = ‖T a‖ ^ 2 := by exact_mod_cast h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2
  have hker : LinearMap.ker T ≤ LinearMap.ker T' := fun a ha => by
    rw [LinearMap.mem_ker] at ha ⊢
    rw [← norm_eq_zero, hnorm, ha, norm_zero]
  set g : LinearMap.range T →ₗ[ℂ] V :=
    (LinearMap.ker T).liftQ T' hker ∘ₗ T.quotKerEquivRange.symm.toLinearMap
  have hg : ∀ a, g ⟨T a, LinearMap.mem_range_self T a⟩ = T' a := by
    intro a
    simp only [g, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
      LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  let L : LinearMap.range T →ₗᵢ[ℂ] V :=
    { g with
      norm_map' := fun s => by
        obtain ⟨a, ha⟩ := LinearMap.mem_range.1 s.property
        have e : s = ⟨T a, LinearMap.mem_range_self T a⟩ := Subtype.ext ha.symm
        rw [e]
        change ‖g _‖ = ‖T a‖
        rw [hg, hnorm] }
  refine ⟨L.extend, fun j => ?_⟩
  have hj : T (Pi.single j 1) = c j := by
    simp [T, Fintype.linearCombination_apply, Pi.single_apply]
  have hj' : T' (Pi.single j 1) = d j := by
    simp [T', Fintype.linearCombination_apply, Pi.single_apply]
  have e := L.extend_apply ⟨T (Pi.single j 1), LinearMap.mem_range_self T _⟩
  calc L.extend (c j) = L.extend (T (Pi.single j 1)) := by rw [hj]
    _ = T' (Pi.single j 1) := e.trans (hg _)
    _ = d j := hj'

end Isometry

/-- The phase of the Weyl relation `W(g) W(x) = e^{-i Im⟨g,x⟩/2} W(g + x)`. -/
noncomputable def weylPhase (g x : H) : ℂ :=
  Complex.exp (-(((⟪g, x⟫_ℂ).im / 2 : ℝ) : ℂ) * Complex.I)

/-- **The Weyl operators preserve the inner products of coherent vectors**: with the phases of the
Weyl relation, `⟨c(g + x'), c(g + x)⟩ = ⟨c(x'), c(x)⟩`. -/
theorem coherentKernel_shift (g x' x : H) :
    star (weylPhase g x') * weylPhase g x * coherentKernel (g + x') (g + x) =
      coherentKernel x' x := by
  simp only [weylPhase, coherentKernel, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  have h1 := norm_add_sq (𝕜 := ℂ) g x'
  have h2 := norm_add_sq (𝕜 := ℂ) g x
  have h3 : ⟪x', g⟫_ℂ = (starRingEnd ℂ) ⟪g, x'⟫_ℂ := (inner_conj_symm _ _).symm
  rw [inner_add_left, inner_add_right, inner_add_right, h3, inner_self_eq_norm_sq_to_K, h1, h2]
  generalize ⟪g, x'⟫_ℂ = b
  generalize ⟪g, x⟫_ℂ = a
  generalize ⟪x', x⟫_ℂ = w
  apply Complex.ext <;> simp [map_ofNat, ← Complex.ofReal_pow] <;> ring

/-- **The coherent vectors of finitely many points**, realized in a finite dimension. -/
theorem exists_coherent [Finite ι] (x : ι → H) :
    ∃ (d : ℕ) (c : ι → EuclideanSpace ℂ (Fin d)),
      ∀ j k, ⟪c j, c k⟫_ℂ = coherentKernel (x j) (x k) := by
  obtain ⟨d, c, hc⟩ := exists_gram_realization (posSemidef_coherentKernel x)
  exact ⟨d, c, fun j k => by rw [hc, of_apply]⟩

/-- A coherent vector has norm `1`. -/
theorem coherentKernel_self (x : H) : coherentKernel x x = 1 := by
  rw [coherentKernel, ← Complex.exp_zero]
  congr 1
  apply Complex.ext
  · simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
    ring
  · simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]

/-- **The Weyl operator `W(g)` on finitely many coherent vectors.** Let `c` realize the coherent
vectors of the points `x`, and let `x (tgt k) = g + x (src k)` for every `k`. Then a linear isometry
`U` of the space maps `c (src k)` to `e^{-i Im⟨g, x (src k)⟩/2} c (tgt k)`, as `W(g)` maps the
coherent vector of `x (src k)`. -/
theorem exists_weyl_step {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] {κ : Type*} [Finite κ] (x : ι → H) (c : ι → V)
    (hc : ∀ j k, ⟪c j, c k⟫_ℂ = coherentKernel (x j) (x k)) (src tgt : κ → ι) (g : H)
    (hshift : ∀ k, x (tgt k) = g + x (src k)) :
    ∃ U : V →ₗᵢ[ℂ] V, ∀ k, U (c (src k)) = weylPhase g (x (src k)) • c (tgt k) := by
  refine exists_isometry_of_gram_eq _ _ fun j k => ?_
  rw [inner_smul_left, inner_smul_right, hc, hc, hshift, hshift, ← mul_assoc,
    ← Complex.star_def, coherentKernel_shift]

end CoherentRealization
