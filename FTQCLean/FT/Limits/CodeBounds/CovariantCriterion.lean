/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Limits.CodeBounds.CovariantHKS
import Mathlib.Analysis.Matrix.Order

/-!
# A criterion for perfect covariant codes

Zhou, Liu and Jiang (*New perspectives on covariant quantum error correction*, Quantum 5, 521
(2021), arXiv:2005.11918, Theorem 1) show that no perfectly correctable covariant code exists when
the physical Hamiltonian lies in the span of the `K_aᴴ K_b` (the HKS condition), and ask in their
Conclusion whether this condition is also necessary. `FTQCLean.FT.Limits.CodeBounds.CovariantHKS`
shows it is not. This file gives a condition that is necessary and sufficient, for one physical
system with a noiseless ancilla of any finite dimension.

## Main results

* `CovariantHKS.hasPerfectCovariantCode_iff`: a perfect covariant code exists if and only if there
  are states `ρ`, `σ` supported in eigenspaces of `H` for different eigenvalues `l ≠ m` with
  `Tr(K_aᴴ K_b ρ) = Tr(K_aᴴ K_b σ)` for all `a`, `b`.
* `CovariantHKS.not_hasPerfectCovariantCode_of_mem_span`: the HKS theorem, recovered from the
  criterion.

## Proof

(⇒) Two eigenvectors of `H_L` with different eigenvalues encode to eigenvectors of `H ⊗ I`; their
reduced states on `S` are the required `ρ`, `σ` (`CovariantHKS.indistinguishable_of_code`).

(⇐) Write `ρ = C Cᴴ`, `σ = D Dᴴ` with `H C = l C`, `H D = m D`, and purify into the ancilla
`S ⊕ S`, with `C` and `D` on different summands, so that the two code words are orthogonal and
`Vᴴ (M ⊗ I) V` is diagonal for every `M`. The code is a logical qubit with `H_L = diag(l, m)`
(`CovariantHKS.code_of_indistinguishable`).

## Scope

The ancilla is noiseless and of arbitrary finite dimension, as in the setting of the HKS theorem.
The criterion concerns finite-dimensional `S` and exact (perfect) correction; no statement on
approximate codes is made. The hypotheses do not require `H` to be Hermitian.
-/

open Matrix
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace CovariantHKS

variable {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]

/-- A matrix `C : S × A` read as a vector on `S × A`. -/
def vec (C : Matrix S A ℂ) : S × A → ℂ := fun p => C p.1 p.2

omit [DecidableEq S] in
theorem kronecker_one_mulVec_vec (M : Matrix S S ℂ) (C : Matrix S A ℂ) :
    (M ⊗ₖ (1 : Matrix A A ℂ)) *ᵥ vec C = vec (M * C) := by
  funext ⟨s, a⟩
  simp only [vec, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

omit [DecidableEq S] [DecidableEq A] in
theorem star_vec_dotProduct_vec (C D : Matrix S A ℂ) :
    star (vec C) ⬝ᵥ vec D = (Cᴴ * D).trace := by
  simp only [dotProduct, vec, Pi.star_apply, Fintype.sum_prod_type, trace, diag_apply,
    Matrix.mul_apply, conjTranspose_apply]
  exact Finset.sum_comm

/-! ## The two properties -/

variable {ι : Type}

/-- **A perfect covariant code exists** for the physical Hamiltonian `H` and the noise with Kraus
operators `K`, with some noiseless ancilla `A'`: an isometry `V` from a logical system `L` into
`S ⊗ A'` with `(H ⊗ I) V = V H_L` for a Hermitian `H_L` that is not a multiple of the identity, and
the Knill–Laflamme conditions `Vᴴ (K_aᴴ K_b ⊗ I) V ∝ I`. -/
def HasPerfectCovariantCode (H : Matrix S S ℂ) (K : ι → Matrix S S ℂ) : Prop :=
  ∃ (A' L : Type) (_ : Fintype A') (_ : DecidableEq A') (_ : Fintype L) (_ : DecidableEq L)
    (V : Matrix (S × A') L ℂ) (HL : Matrix L L ℂ), Vᴴ * V = 1 ∧ HL.IsHermitian ∧
    (¬ ∃ c : ℂ, HL = c • 1) ∧ (H ⊗ₖ (1 : Matrix A' A' ℂ)) * V = V * HL ∧
    ∀ a b, ∃ α : ℂ, Vᴴ * (((K a)ᴴ * K b) ⊗ₖ (1 : Matrix A' A' ℂ)) * V = α • (1 : Matrix L L ℂ)

/-- **Two eigenspaces that the noise cannot tell apart**: states `ρ` and `σ` supported in
eigenspaces of `H` for different eigenvalues, on which every `K_aᴴ K_b` has the same expectation. -/
def IndistinguishableEigenspaces (H : Matrix S S ℂ) (K : ι → Matrix S S ℂ) : Prop :=
  ∃ (l m : ℝ) (ρ σ : Matrix S S ℂ), l ≠ m ∧ ρ.PosSemidef ∧ σ.PosSemidef ∧ ρ.trace = 1 ∧
    σ.trace = 1 ∧ H * ρ = (l : ℂ) • ρ ∧ H * σ = (m : ℂ) • σ ∧
    ∀ a b, ((K a)ᴴ * K b * ρ).trace = ((K a)ᴴ * K b * σ).trace

/-! ## A code gives two indistinguishable eigenspaces -/

omit [DecidableEq S] in
/-- An encoded unit eigenvector, read as a matrix `C`, gives the state `C Cᴴ`. -/
theorem state_of_encoded {A' L : Type} [Fintype A'] [DecidableEq A'] [Fintype L] [DecidableEq L]
    {H : Matrix S S ℂ} {V : Matrix (S × A') L ℂ} {HL : Matrix L L ℂ} (hV : Vᴴ * V = 1)
    (hcov : (H ⊗ₖ (1 : Matrix A' A' ℂ)) * V = V * HL) {u : L → ℂ} {l : ℂ} (hu : HL *ᵥ u = l • u)
    (hn : star u ⬝ᵥ u = 1) :
    ∃ ρ : Matrix S S ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧ H * ρ = l • ρ ∧
      ∀ M : Matrix S S ℂ, (M * ρ).trace =
        star u ⬝ᵥ ((Vᴴ * (M ⊗ₖ (1 : Matrix A' A' ℂ)) * V) *ᵥ u) := by
  classical
  set c : S × A' → ℂ := V *ᵥ u
  set C : Matrix S A' ℂ := Matrix.of fun s a => c (s, a)
  have hvec : vec C = c := rfl
  have hHC : H * C = l • C := by
    have h1 : vec (H * C) = vec (l • C) := by
      rw [← kronecker_one_mulVec_vec, hvec, mulVec_mulVec, hcov, ← mulVec_mulVec, hu, mulVec_smul]
      rfl
    ext s a
    exact congrFun h1 (s, a)
  have hexp (N : Matrix (S × A') (S × A') ℂ) :
      star c ⬝ᵥ (N *ᵥ c) = star u ⬝ᵥ ((Vᴴ * N * V) *ᵥ u) := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  refine ⟨C * Cᴴ, posSemidef_self_mul_conjTranspose C, ?_, ?_, fun M => ?_⟩
  · rw [trace_mul_comm, ← star_vec_dotProduct_vec, hvec]
    have := hexp 1
    rw [one_mulVec, Matrix.mul_one, hV, one_mulVec, hn] at this
    exact this
  · rw [← Matrix.mul_assoc, hHC, Matrix.smul_mul]
  · rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_assoc,
      ← star_vec_dotProduct_vec, ← kronecker_one_mulVec_vec, hvec]
    exact hexp _

omit [DecidableEq S] in
/-- **A perfect covariant code gives two indistinguishable eigenspaces.** -/
theorem indistinguishable_of_code {H : Matrix S S ℂ} {K : ι → Matrix S S ℂ}
    (h : HasPerfectCovariantCode H K) : IndistinguishableEigenspaces H K := by
  classical
  obtain ⟨A', L, _, _, _, _, V, HL, hV, hHL, hnt, hcov, hKL⟩ := h
  obtain ⟨i, j, hij⟩ := exists_eigenvalues_ne hHL hnt
  have hu (m : L) : HL *ᵥ ⇑(hHL.eigenvectorBasis m) =
      (hHL.eigenvalues m : ℂ) • ⇑(hHL.eigenvectorBasis m) := by
    rw [hHL.mulVec_eigenvectorBasis, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  have hn (m : L) : star ⇑(hHL.eigenvectorBasis m) ⬝ᵥ ⇑(hHL.eigenvectorBasis m) = 1 := by
    have h1 := orthonormal_iff_ite.1 hHL.eigenvectorBasis.orthonormal m m
    rw [ite_eq_left rfl, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
    exact h1
  obtain ⟨ρ, hρ, hρ1, hHρ, hρM⟩ := state_of_encoded hV hcov (hu i) (hn i)
  obtain ⟨σ, hσ, hσ1, hHσ, hσM⟩ := state_of_encoded hV hcov (hu j) (hn j)
  refine ⟨hHL.eigenvalues i, hHL.eigenvalues j, ρ, σ, hij, hρ, hσ, hρ1, hσ1, hHρ, hHσ,
    fun a b => ?_⟩
  obtain ⟨α, hα⟩ := hKL a b
  rw [hρM, hσM, hα]
  simp only [smul_mulVec, one_mulVec, dotProduct_smul, hn]

/-! ## Two indistinguishable eigenspaces give a code -/

omit [DecidableEq S] [DecidableEq A] in
theorem trace_fromCols {B : Type} [Fintype B] (P Q : Matrix S A ℂ) (R T : Matrix S B ℂ) :
    ((fromCols P R)ᴴ * fromCols Q T).trace = (Pᴴ * Q).trace + (Rᴴ * T).trace := by
  simp [trace, Matrix.mul_apply, Fintype.sum_sum_type, conjTranspose_apply, fromCols]

omit [DecidableEq S] [Fintype A] [DecidableEq A] in
/-- The entries of `Vᴴ N V`. -/
theorem conjTranspose_mul_mul_apply {L P : Type} [Fintype P] (V : Matrix P L ℂ)
    (N : Matrix P P ℂ) (k k' : L) :
    (Vᴴ * N * V) k k' = star (fun p => V p k) ⬝ᵥ (N *ᵥ fun p => V p k') := by
  simp only [Matrix.mul_apply, conjTranspose_apply, dotProduct, mulVec, Pi.star_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq S] in
/-- A positive semidefinite matrix with `H ρ = l ρ` is `C Cᴴ` with `H C = l C`. -/
theorem exists_factor_eigen {H ρ : Matrix S S ℂ} {l : ℂ} (hρ : ρ.PosSemidef) (hH : H * ρ = l • ρ) :
    ∃ C : Matrix S S ℂ, ρ = C * Cᴴ ∧ H * C = l • C := by
  classical
  obtain ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  refine ⟨bᴴ, by rw [hb, star_eq_conjTranspose, conjTranspose_conjTranspose], ?_⟩
  set C := bᴴ
  have hρC : ρ = C * Cᴴ := by rw [hb, star_eq_conjTranspose, conjTranspose_conjTranspose]
  set N := H - l • (1 : Matrix S S ℂ)
  have hN : N * ρ = 0 := by rw [sub_mul, hH, smul_mul, Matrix.one_mul, sub_self]
  have h0 : (N * C) * (N * C)ᴴ = 0 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc C, ← hρC, ← Matrix.mul_assoc, hN,
      Matrix.zero_mul]
  have h1 := self_mul_conjTranspose_eq_zero.1 h0
  rw [sub_mul, smul_mul, Matrix.one_mul, sub_eq_zero] at h1
  exact h1

omit [DecidableEq S] in
/-- **Two indistinguishable eigenspaces give a perfect covariant code**, with the ancilla `S ⊕ S`
and a logical qubit. -/
theorem code_of_indistinguishable {H : Matrix S S ℂ} {K : ι → Matrix S S ℂ}
    (h : IndistinguishableEigenspaces H K) : HasPerfectCovariantCode H K := by
  classical
  obtain ⟨l, m, ρ, σ, hlm, hρ, hσ, hρ1, hσ1, hHρ, hHσ, hKρσ⟩ := h
  obtain ⟨C, rfl, hC⟩ := exists_factor_eigen hρ hHρ
  obtain ⟨D, rfl, hD⟩ := exists_factor_eigen hσ hHσ
  set Cs : Fin 2 → Matrix S (S ⊕ S) ℂ := ![fromCols C 0, fromCols 0 D]
  set V : Matrix (S × (S ⊕ S)) (Fin 2) ℂ := Matrix.of fun p k => vec (Cs k) p
  set HL : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(l : ℂ), (m : ℂ)]
  have hcol (k : Fin 2) : (fun p => V p k) = vec (Cs k) := rfl
  -- the compressions `Vᴴ (M ⊗ I) V`
  have hcomp (M : Matrix S S ℂ) (k k' : Fin 2) :
      (Vᴴ * (M ⊗ₖ (1 : Matrix (S ⊕ S) (S ⊕ S) ℂ)) * V) k k' =
        ((Cs k)ᴴ * (M * Cs k')).trace := by
    rw [conjTranspose_mul_mul_apply, hcol, hcol, kronecker_one_mulVec_vec, star_vec_dotProduct_vec]
  have hKL (M : Matrix S S ℂ) (hM : (M * (C * Cᴴ)).trace = (M * (D * Dᴴ)).trace) :
      Vᴴ * (M ⊗ₖ (1 : Matrix (S ⊕ S) (S ⊕ S) ℂ)) * V =
        (M * (C * Cᴴ)).trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext k k'
    rw [hcomp]
    have hcyc (P : Matrix S S ℂ) : (Pᴴ * (M * P)).trace = (M * (P * Pᴴ)).trace := by
      rw [trace_mul_comm, Matrix.mul_assoc]
    fin_cases k <;> fin_cases k' <;>
      simp only [Cs, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      rw [mul_fromCols, trace_fromCols] <;>
      simp [hcyc, hM]
  have hV : Vᴴ * V = 1 := by
    have h1 := hKL 1 (by rw [Matrix.one_mul, Matrix.one_mul, hρ1, hσ1])
    rw [one_kronecker_one, Matrix.mul_one, Matrix.one_mul, hρ1, one_smul] at h1
    exact h1
  have hcolH (k : Fin 2) (p : S × (S ⊕ S)) :
      ((H ⊗ₖ (1 : Matrix (S ⊕ S) (S ⊕ S) ℂ)) * V) p k = vec (H * Cs k) p := by
    rw [← kronecker_one_mulVec_vec, ← hcol]
    rfl
  refine ⟨S ⊕ S, Fin 2, inferInstance, inferInstance, inferInstance, inferInstance, V, HL, hV,
    ?_, ?_, ?_, fun a b => ⟨_, hKL _ (hKρσ a b)⟩⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [HL, conjTranspose_apply, diagonal]
  · rintro ⟨c, hc⟩
    have h0 := congrFun (congrFun hc 0) 0
    have h1 := congrFun (congrFun hc 1) 1
    simp [HL] at h0 h1
    exact hlm (by exact_mod_cast h0.trans h1.symm)
  · ext ⟨s, x | x⟩ k <;> rw [hcolH] <;> fin_cases k <;>
      simp only [vec, Fin.zero_eta, Fin.mk_one, Fin.isValue, cons_val_zero, cons_val_one,
        cons_val_fin_one, Matrix.mul_apply, fromCols_apply_inl, fromCols_apply_inr,
        Matrix.zero_apply, mul_zero, Finset.sum_const_zero, diagonal, of_apply, mul_comm, ite_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Cs, V, HL] <;>
      first
        | simpa [Matrix.mul_apply, mul_comm] using congrFun (congrFun hC s) x
        | simpa [Matrix.mul_apply, mul_comm] using congrFun (congrFun hD s) x

/-! ## The criterion -/

omit [DecidableEq S] in
/-- **Criterion for perfect covariant codes.** For a physical system `S` with Hamiltonian `H` and
noise with Kraus operators `K_a`, a perfectly correctable covariant code with a noiseless ancilla
exists if and only if there are two states supported in eigenspaces of `H` for different eigenvalues
on which every `K_aᴴ K_b` has the same expectation. -/
theorem hasPerfectCovariantCode_iff {H : Matrix S S ℂ} {K : ι → Matrix S S ℂ} :
    HasPerfectCovariantCode H K ↔ IndistinguishableEigenspaces H K :=
  ⟨indistinguishable_of_code, code_of_indistinguishable⟩

omit [DecidableEq S] in
/-- **The HKS theorem as a corollary of the criterion.** If `H` lies in the complex span of the
`K_aᴴ K_b`, no perfect covariant code exists (Zhou, Liu and Jiang, arXiv:2005.11918, Theorem 1 in
the setting of this file): the expectation of `H` separates any two of its eigenspaces with
different eigenvalues. -/
theorem not_hasPerfectCovariantCode_of_mem_span {H : Matrix S S ℂ} {K : ι → Matrix S S ℂ}
    (hH : H ∈ Submodule.span ℂ (Set.range fun q : ι × ι => (K q.1)ᴴ * K q.2)) :
    ¬ HasPerfectCovariantCode H K := by
  classical
  rw [hasPerfectCovariantCode_iff]
  rintro ⟨l, m, ρ, σ, hlm, -, -, hρ1, hσ1, hHρ, hHσ, hK⟩
  have key : ∀ M ∈ Submodule.span ℂ (Set.range fun q : ι × ι => (K q.1)ᴴ * K q.2),
      (M * ρ).trace = (M * σ).trace := by
    intro M hM
    induction hM using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨a, b⟩, rfl⟩ := hx
      exact hK a b
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.add_mul, Matrix.add_mul, trace_add, trace_add, hx, hy]
    | smul c x _ hx => rw [Matrix.smul_mul, Matrix.smul_mul, trace_smul, trace_smul, hx]
  have h := key H hH
  rw [hHρ, hHσ, trace_smul, trace_smul, hρ1, hσ1, smul_eq_mul, smul_eq_mul, mul_one,
    mul_one] at h
  exact hlm (by exact_mod_cast h)

end CovariantHKS
