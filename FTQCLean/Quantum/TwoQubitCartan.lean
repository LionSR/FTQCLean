/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.HarrowNielsenThm5
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Cartan (KAK) decomposition of `U(4)` and the full Harrow–Nielsen Theorem 5

This file proves the Cartan (Kraus–Cirac / Khaneja–Glaser) decomposition for every two-qubit
unitary `U ∈ U(4)` via the magic basis, and combines it with
`HarrowNielsen.pauliDiag2_localUnitary_robustness_eq` to obtain the full, unconditional
two-qubit Theorem 5 of A. W. Harrow and M. A. Nielsen, *Robustness of quantum gates in the
presence of noise* (arXiv:quant-ph/0301108, Phys. Rev. A 68, 012308 (2003), §V.B, Theorem 5):

1. **Simultaneous orthogonal diagonalization of commuting real symmetric matrices**
   (`HarrowNielsen.exists_orth_diag_comm_symm`):
   for any finite type `n` and commuting real symmetric matrices `R, S : Matrix n n ℝ`, there
   exists a real orthogonal matrix `O` simultaneously diagonalizing `R` and `S`.

2. **Real-orthogonal Takagi factorization of `U(4)`**
   (`HarrowNielsen.exists_so4_mul_diag_mul_so4_transpose`):
   for every `M ∈ U(4)`, applying (1) to the commuting real symmetric real and imaginary parts of
   `Mᵀ M` yields `O₁, O₂ ∈ SO(4)` and a diagonal unitary `Λ` with `M = O₁ Λ O₂ᵀ`.

3. **Surjectivity of `S³ × S³ → SO(4)`** (`HarrowNielsen.exists_quatMat_eq_of_so4`):
   every `O ∈ SO(4)` acts on `ℝ⁴ ≅ ℍ` as `x ↦ p x q̄` for unit quaternions `p, q ∈ S³`.

4. **Full Cartan decomposition of every two-qubit unitary `U ∈ U(4)`**
   (`HarrowNielsen.exists_cartan_decomp`):
   conjugating (2) and (3) by the magic basis `magicQ` expresses every `U ∈ U(4)` as
   `U = (LA ⊗ LB) * (∑ μ : Fin 4, c μ • (σ_μ ⊗ σ_μ)) * (RA ⊗ RB)` with `LA, LB, RA, RB ∈ SU(2)`
   and unitary Pauli-diagonal core `D = ∑ μ, c μ • (σ_μ ⊗ σ_μ)`.

5. **Full unconditional Harrow–Nielsen Theorem 5 for all `U ∈ U(4)`**
   (`HarrowNielsen.twoQubit_robustness_eq`, `HarrowNielsen.twoQubit_robustness_le_three`):
   for every `U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ`,
   `R(ρ(U)) = R_g(U) = R_s(U) ≤ 3`, with equality `3` attained by `SWAP` (`swap2_robustness_eq`).

Sources:
- A. W. Harrow and M. A. Nielsen, arXiv:quant-ph/0301108, §V.B, Theorem 5.
- B. Kraus and J. I. Cirac, *Optimal creation of entanglement using a two-qubit gate*,
  Phys. Rev. A 63, 062309 (2001), arXiv:quant-ph/0011050.
- F. Vatan and C. Williams, *Optimal quantum circuits for general two-qubit gates*,
  Phys. Rev. A 69, 032315 (2004), arXiv:quant-ph/0308006.
-/

open Matrix Finset VidalTarrach
open scoped Kronecker RealInnerProductSpace

namespace HarrowNielsen

/-! ### Simultaneous orthogonal diagonalization of commuting real symmetric matrices -/

section CommutingSymmetric

/-- A real symmetric matrix induces a symmetric linear operator on `EuclideanSpace ℝ n`. -/
private theorem isSymmetric_toEuclideanLin {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : Aᵀ = A) :
    (Matrix.toEuclideanLin A).IsSymmetric := by
  intro x y
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin]
  change y.ofLp ⬝ᵥ (A *ᵥ x.ofLp) = (A *ᵥ y.ofLp) ⬝ᵥ x.ofLp
  rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hA]

/-- Simultaneous orthonormal eigenbasis on an invariant subspace for two commuting symmetric
real operators. -/
private theorem exists_orthonormal_common_eigenvectors {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {T₁ T₂ : E →ₗ[ℝ] E} (hT₁ : T₁.IsSymmetric) (hT₂ : T₂.IsSymmetric)
    (hcomm : T₁ ∘ₗ T₂ = T₂ ∘ₗ T₁) :
    ∀ (m : ℕ) (V : Submodule ℝ E),
      Module.finrank ℝ V = m →
      (∀ v ∈ V, T₁ v ∈ V) →
      (∀ v ∈ V, T₂ v ∈ V) →
      ∃ (u : Fin m → E) (μ₁ μ₂ : Fin m → ℝ),
        (∀ i, u i ∈ V) ∧ Orthonormal ℝ u ∧
        (∀ i, T₁ (u i) = μ₁ i • u i) ∧ (∀ i, T₂ (u i) = μ₂ i • u i)
  | 0, _, _, _, _ =>
      ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0,
        ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0, fun i => i.elim0⟩
  | m + 1, V, hdim, hV₁, hV₂ => by
      have hsym₁ : (T₁.restrict hV₁).IsSymmetric := hT₁.restrict_invariant hV₁
      let b₁ := hsym₁.eigenvectorBasis hdim
      let a : ℝ := hsym₁.eigenvalues hdim 0
      let v₀ : V := b₁ 0
      have hv₀_eig : T₁ (v₀ : E) = a • (v₀ : E) :=
        congrArg Subtype.val (hsym₁.apply_eigenvectorBasis hdim 0)
      have hv₀_norm : ‖(v₀ : E)‖ = 1 := b₁.orthonormal.1 0
      have hv₀_ne : (v₀ : E) ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hv₀_norm; norm_num at hv₀_norm
      let W : Submodule ℝ E := V ⊓ LinearMap.ker (T₁ - a • LinearMap.id)
      have hv₀_W : (v₀ : E) ∈ W := by
        refine ⟨v₀.property, ?_⟩
        simp [LinearMap.mem_ker, hv₀_eig]
      have hW_pos : 0 < Module.finrank ℝ W :=
        Module.finrank_pos_iff.2 ⟨⟨⟨(v₀ : E), hv₀_W⟩, 0, fun h =>
          hv₀_ne (congrArg Subtype.val h)⟩⟩
      have hW₂ : ∀ w ∈ W, T₂ w ∈ W := by
        rintro w ⟨hwV, hwK⟩
        have hT₁w : T₁ w = a • w := sub_eq_zero.1 (LinearMap.mem_ker.1 hwK)
        refine ⟨hV₂ w hwV, ?_⟩
        have hcomm_w : T₁ (T₂ w) = T₂ (T₁ w) :=
          congrArg (fun f : E →ₗ[ℝ] E => f w) hcomm
        simp [LinearMap.mem_ker, hcomm_w, hT₁w]
      have hsym₂ : (T₂.restrict hW₂).IsSymmetric := hT₂.restrict_invariant hW₂
      let b₂ := hsym₂.eigenvectorBasis rfl
      let i₀ : Fin (Module.finrank ℝ W) := ⟨0, hW_pos⟩
      let b : ℝ := hsym₂.eigenvalues rfl i₀
      let vW : W := b₂ i₀
      let v : E := vW.val
      have hv_V : v ∈ V := vW.property.1
      have hv_eig₁ : T₁ v = a • v := sub_eq_zero.1 (LinearMap.mem_ker.1 vW.property.2)
      have hv_eig₂ : T₂ v = b • v :=
        congrArg Subtype.val (hsym₂.apply_eigenvectorBasis rfl i₀)
      have hv_norm : ‖v‖ = 1 := b₂.orthonormal.1 i₀
      let V' : Submodule ℝ E := V ⊓ (Submodule.span ℝ ({v} : Set E))ᗮ
      have hV'₁ : ∀ w ∈ V', T₁ w ∈ V' := by
        rintro w ⟨hwV, hwO⟩
        refine ⟨hV₁ w hwV, (Submodule.mem_orthogonal _ _).2 fun x hx => ?_⟩
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
        have hvw : ⟪v, w⟫ = 0 :=
          (Submodule.mem_orthogonal _ _).1 hwO v (Submodule.subset_span (Set.mem_singleton v))
        rw [inner_smul_left, ← hT₁ v w, hv_eig₁, inner_smul_left, hvw]
        simp
      have hV'₂ : ∀ w ∈ V', T₂ w ∈ V' := by
        rintro w ⟨hwV, hwO⟩
        refine ⟨hV₂ w hwV, (Submodule.mem_orthogonal _ _).2 fun x hx => ?_⟩
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
        have hvw : ⟪v, w⟫ = 0 :=
          (Submodule.mem_orthogonal _ _).1 hwO v (Submodule.subset_span (Set.mem_singleton v))
        rw [inner_smul_left, ← hT₂ v w, hv_eig₂, inner_smul_left, hvw]
        simp
      have hV'_dim : Module.finrank ℝ V' = m := by
        let φ : V →ₗ[ℝ] ℝ := (innerSL ℝ v).toLinearMap.comp V.subtype
        have hφv : φ ⟨v, hv_V⟩ = 1 := by
          change ⟪v, v⟫ = 1
          rw [real_inner_self_eq_norm_sq, hv_norm]
          norm_num
        have hφ_surj : LinearMap.range φ = ⊤ := by
          rw [eq_top_iff]
          intro r _
          refine ⟨r • ⟨v, hv_V⟩, ?_⟩
          rw [map_smul, hφv, smul_eq_mul, mul_one]
        have hrk := LinearMap.finrank_range_add_finrank_ker φ
        rw [hφ_surj, finrank_top, Module.finrank_self, hdim] at hrk
        let eKer : V' ≃ₗ[ℝ] LinearMap.ker φ :=
          { toFun := fun x =>
              ⟨⟨x.val, x.property.1⟩, by
                change ⟪v, x.val⟫ = 0
                exact (Submodule.mem_orthogonal _ _).1 x.property.2 v
                  (Submodule.subset_span (Set.mem_singleton v))⟩
            invFun := fun y =>
              ⟨y.val.val, ⟨y.val.property, (Submodule.mem_orthogonal _ _).2 fun z hz => by
                obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
                have hy0 : ⟪v, y.val.val⟫ = 0 := y.property
                rw [inner_smul_left, hy0, mul_zero]⟩⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [eKer.finrank_eq]
        omega
      obtain ⟨u', μ₁', μ₂', hu'V', hu'orth, hu'₁, hu'₂⟩ :=
        exists_orthonormal_common_eigenvectors hT₁ hT₂ hcomm m V' hV'_dim hV'₁ hV'₂
      refine ⟨Fin.cons v u', Fin.cons a μ₁', Fin.cons b μ₂', ?_, ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases hv_V (fun j => (hu'V' j).1) i
      · refine ⟨fun i => ?_, fun i j hij => ?_⟩
        · refine Fin.cases hv_norm (fun j => hu'orth.1 j) i
        · cases i using Fin.cases with
          | zero =>
            cases j using Fin.cases with
            | zero => exact (hij rfl).elim
            | succ j' =>
              exact (Submodule.mem_orthogonal _ _).1 (hu'V' j').2 v
                (Submodule.subset_span (Set.mem_singleton v))
          | succ i' =>
            cases j using Fin.cases with
            | zero =>
              rw [real_inner_comm]
              exact (Submodule.mem_orthogonal _ _).1 (hu'V' i').2 v
                (Submodule.subset_span (Set.mem_singleton v))
            | succ j' =>
              exact hu'orth.2 (fun heq => hij (congrArg Fin.succ heq))
      · intro i
        refine Fin.cases hv_eig₁ (fun j => hu'₁ j) i
      · intro i
        refine Fin.cases hv_eig₂ (fun j => hu'₂ j) i

/-- **Simultaneous orthogonal diagonalization of commuting real symmetric matrices**:
for any finite type `n` and `R, S : Matrix n n ℝ` with `Rᵀ = R`, `Sᵀ = S`, and `R * S = S * R`,
there exist a real orthogonal matrix `O` (`Oᵀ * O = 1`) and `r, s : n → ℝ` such that
`Oᵀ * R * O = diagonal r` and `Oᵀ * S * O = diagonal s`. -/
theorem exists_orth_diag_comm_symm {n : Type*} [Fintype n] [DecidableEq n]
    {R S : Matrix n n ℝ} (hR : Rᵀ = R) (hS : Sᵀ = S) (hRS : R * S = S * R) :
    ∃ (O : Matrix n n ℝ) (r s : n → ℝ),
      Oᵀ * O = 1 ∧ Oᵀ * R * O = diagonal r ∧ Oᵀ * S * O = diagonal s := by
  have hcomm : Matrix.toEuclideanLin R ∘ₗ Matrix.toEuclideanLin S =
      Matrix.toEuclideanLin S ∘ₗ Matrix.toEuclideanLin R := by
    ext x i
    simp only [LinearMap.comp_apply, Matrix.toEuclideanLin]
    change (R *ᵥ (S *ᵥ x.ofLp)) i = (S *ᵥ (R *ᵥ x.ofLp)) i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hRS]
  have htop : Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ n)) = Fintype.card n := by
    rw [finrank_top, finrank_euclideanSpace]
  obtain ⟨u, μ₁, μ₂, _, horth, h₁, h₂⟩ :=
    exists_orthonormal_common_eigenvectors (isSymmetric_toEuclideanLin hR)
      (isSymmetric_toEuclideanLin hS) hcomm (Fintype.card n) ⊤ htop
      (fun _ _ => trivial) (fun _ _ => trivial)
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let O : Matrix n n ℝ := Matrix.of fun i j => (u (e j)).ofLp i
  have hdot : ∀ j k : n, (fun i => O i j) ⬝ᵥ (fun i => O i k) = if j = k then 1 else 0 := by
    intro j k
    have hinner : ⟪u (e j), u (e k)⟫ = (fun i => O i j) ⬝ᵥ (fun i => O i k) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, O, Matrix.of_apply]
      exact dotProduct_comm _ _
    rw [← hinner, orthonormal_iff_ite.1 horth]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, e.injective.ne hjk]
  have hO : Oᵀ * O = 1 := by
    ext j k
    simp only [Matrix.mul_apply, transpose_apply, Matrix.one_apply]
    exact hdot j k
  have hRO : ∀ k : n, R *ᵥ (fun i => O i k) = μ₁ (e k) • (fun i => O i k) := by
    intro k
    have h := congrArg WithLp.ofLp (h₁ (e k))
    simpa [Matrix.toEuclideanLin, O] using h
  have hSO : ∀ k : n, S *ᵥ (fun i => O i k) = μ₂ (e k) • (fun i => O i k) := by
    intro k
    have h := congrArg WithLp.ofLp (h₂ (e k))
    simpa [Matrix.toEuclideanLin, O] using h
  refine ⟨O, fun k => μ₁ (e k), fun k => μ₂ (e k), hO, ?_, ?_⟩
  · ext j k
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    have hcol : (fun i => (R * O) i k) = μ₁ (e k) • (fun i => O i k) := by
      ext i; exact congrFun (hRO k) i
    change (fun i => O i j) ⬝ᵥ (fun i => (R * O) i k) = diagonal (fun k => μ₁ (e k)) j k
    rw [hcol, dotProduct_smul, hdot j k, smul_eq_mul, Matrix.diagonal_apply]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk]
  · ext j k
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    have hcol : (fun i => (S * O) i k) = μ₂ (e k) • (fun i => O i k) := by
      ext i; exact congrFun (hSO k) i
    change (fun i => O i j) ⬝ᵥ (fun i => (S * O) i k) = diagonal (fun k => μ₂ (e k)) j k
    rw [hcol, dotProduct_smul, hdot j k, smul_eq_mul, Matrix.diagonal_apply]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk]

end CommutingSymmetric

/-! ### Real-orthogonal Takagi factorization of `U(4)` -/

section RealTakagi

private theorem det_orth_eq_one_or_neg_one {n : Type*} [Fintype n] [DecidableEq n]
    {O : Matrix n n ℝ} (hO : Oᵀ * O = 1) : O.det = 1 ∨ O.det = -1 := by
  have hsq : O.det * O.det = 1 := by
    calc O.det * O.det = Oᵀ.det * O.det := by rw [Matrix.det_transpose]
      _ = (Oᵀ * O).det := (Matrix.det_mul Oᵀ O).symm
      _ = 1 := by rw [hO, Matrix.det_one]
  have h0 : (O.det - 1) * (O.det + 1) = 0 := by linarith
  rcases mul_eq_zero.1 h0 with h1 | h2
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- Sign-flip matrix `diag(-1, 1, 1, 1)` on `Fin 4`. -/
private def flipSign0 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal fun i => if i = 0 then (-1 : ℝ) else 1

private theorem flipSign0_transpose : flipSign0ᵀ = flipSign0 := by
  simp [flipSign0]

private theorem flipSign0_mul_self : flipSign0 * flipSign0 = 1 := by
  rw [flipSign0, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i; fin_cases i <;> norm_num

private theorem flipSign0_det : flipSign0.det = -1 := by
  rw [flipSign0, Matrix.det_diagonal, Fin.prod_univ_four]
  norm_num

private theorem ofReal_map_mul {n : Type*} [Fintype n] (A B : Matrix n n ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

private theorem ofReal_map_one {n : Type*} [DecidableEq n] :
    (1 : Matrix n n ℝ).map Complex.ofReal = (1 : Matrix n n ℂ) := by
  ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]

private theorem ofReal_map_diagonal {n : Type*} [DecidableEq n] (d : n → ℝ) :
    (Matrix.diagonal d).map Complex.ofReal = Matrix.diagonal (fun i => (d i : ℂ)) := by
  ext i j; by_cases h : i = j <;> simp [h]

private theorem ofReal_map_conjTranspose {n : Type*} (A : Matrix n n ℝ) :
    (A.map Complex.ofReal)ᴴ = Aᵀ.map Complex.ofReal := by
  ext i j; simp [conjTranspose_apply]

private theorem ofReal_map_mem_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {O : Matrix n n ℝ} (hO : Oᵀ * O = 1) :
    O.map Complex.ofReal ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    ofReal_map_conjTranspose, ← ofReal_map_mul, hO, ofReal_map_one]

private theorem exists_so4_diag_comm_symm {R S : Matrix (Fin 4) (Fin 4) ℝ}
    (hR : Rᵀ = R) (hS : Sᵀ = S) (hcomm : R * S = S * R) :
    ∃ (O : Matrix (Fin 4) (Fin 4) ℝ) (r s : Fin 4 → ℝ),
      Oᵀ * O = 1 ∧ O.det = 1 ∧ Oᵀ * R * O = diagonal r ∧ Oᵀ * S * O = diagonal s := by
  obtain ⟨O₀, r, s, hO₀, hRdiag, hSdiag⟩ := exists_orth_diag_comm_symm hR hS hcomm
  rcases det_orth_eq_one_or_neg_one hO₀ with h1 | hneg
  · exact ⟨O₀, r, s, hO₀, h1, hRdiag, hSdiag⟩
  · refine ⟨O₀ * flipSign0, r, s, ?_, ?_, ?_, ?_⟩
    · rw [Matrix.transpose_mul, flipSign0_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc O₀ᵀ,
        hO₀, Matrix.one_mul, flipSign0_mul_self]
    · rw [Matrix.det_mul, hneg, flipSign0_det]; norm_num
    · calc (O₀ * flipSign0)ᵀ * R * (O₀ * flipSign0)
          = flipSign0 * (O₀ᵀ * R * O₀) * flipSign0 := by
              rw [Matrix.transpose_mul, flipSign0_transpose]; simp only [Matrix.mul_assoc]
        _ = flipSign0 * diagonal r * flipSign0 := by rw [hRdiag]
        _ = diagonal r := by
              simp only [flipSign0, Matrix.diagonal_mul_diagonal]
              congr 1; ext i; fin_cases i <;> simp
    · calc (O₀ * flipSign0)ᵀ * S * (O₀ * flipSign0)
          = flipSign0 * (O₀ᵀ * S * O₀) * flipSign0 := by
              rw [Matrix.transpose_mul, flipSign0_transpose]; simp only [Matrix.mul_assoc]
        _ = flipSign0 * diagonal s * flipSign0 := by rw [hSdiag]
        _ = diagonal s := by
              simp only [flipSign0, Matrix.diagonal_mul_diagonal]
              congr 1; ext i; fin_cases i <;> simp

/-- **Takagi-type `SO(4) × Diag × SO(4)` factorization of every `M ∈ U(4)`**:
every `M ∈ Matrix.unitaryGroup (Fin 4) ℂ` factors as
`M = O₁.map ofReal * diagonal d * O₂ᵀ.map ofReal` where `O₁, O₂ ∈ SO(4)` and `∀ k, ‖d k‖ = 1`. -/
theorem exists_so4_mul_diag_mul_so4_transpose {M : Matrix (Fin 4) (Fin 4) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin 4) ℂ) :
    ∃ (O₁ O₂ : Matrix (Fin 4) (Fin 4) ℝ) (d : Fin 4 → ℂ),
      O₁ᵀ * O₁ = 1 ∧ O₁.det = 1 ∧
      O₂ᵀ * O₂ = 1 ∧ O₂.det = 1 ∧
      (∀ k, ‖d k‖ = 1) ∧
      M = O₁.map Complex.ofReal * Matrix.diagonal d * O₂ᵀ.map Complex.ofReal := by
  let A : Matrix (Fin 4) (Fin 4) ℂ := Mᵀ * M
  have hA_symm : Aᵀ = A := by simp [A, Matrix.transpose_mul]
  have hA_unit : A ∈ Matrix.unitaryGroup (Fin 4) ℂ :=
    Submonoid.mul_mem _ (transpose_mem_unitaryGroup hM) hM
  have hAA : A * Aᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA_unit
  let R : Matrix (Fin 4) (Fin 4) ℝ := A.map Complex.re
  let S : Matrix (Fin 4) (Fin 4) ℝ := A.map Complex.im
  have hR_symm : Rᵀ = R := by
    ext i j
    have h := congrFun (congrFun hA_symm i) j
    simpa [R, transpose_apply] using congrArg Complex.re h
  have hS_symm : Sᵀ = S := by
    ext i j
    have h := congrFun (congrFun hA_symm i) j
    simpa [S, transpose_apply] using congrArg Complex.im h
  have hA_eq : A = R.map Complex.ofReal + Complex.I • S.map Complex.ofReal := by
    ext i j
    simp [R, S, Complex.ext_iff]
  have hAh_eq : Aᴴ = R.map Complex.ofReal - Complex.I • S.map Complex.ofReal := by
    ext i j
    have h := congrFun (congrFun hA_symm i) j
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [conjTranspose_apply, Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, R, S,
      smul_eq_mul, Complex.star_def, Complex.ext_iff, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, sub_zero, zero_sub]
    exact ⟨hre, by simpa using congrArg Neg.neg him⟩
  have hprod :
      (R * R + S * S).map Complex.ofReal + Complex.I • (S * R - R * S).map Complex.ofReal = 1 := by
    rw [← hAA, hAh_eq, hA_eq]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.mul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_sum,
      Complex.ofReal_mul]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring_nf
    simp [Complex.I_sq]
  have hRS_sq : R * R + S * S = 1 := by
    ext i j
    have h := congrArg Complex.re (congrFun (congrFun hprod i) j)
    by_cases hij : i = j
    · subst hij; simpa using h
    · simpa [hij] using h
  have hRS_comm : R * S = S * R := by
    have hsub : S * R - R * S = 0 := by
      ext i j
      have h := congrArg Complex.im (congrFun (congrFun hprod i) j)
      by_cases hij : i = j
      · subst hij; simpa using h
      · simpa [hij] using h
    exact (sub_eq_zero.1 hsub).symm
  obtain ⟨O₂, r, s, hO₂, hO₂_det, hRdiag₂, hSdiag₂⟩ :=
    exists_so4_diag_comm_symm hR_symm hS_symm hRS_comm
  have hO₂_right : O₂ * O₂ᵀ = 1 := mul_eq_one_comm.1 hO₂
  have hrs_sq : ∀ k : Fin 4, r k ^ 2 + s k ^ 2 = 1 := by
    intro k
    have hdiag_sq : diagonal r * diagonal r + diagonal s * diagonal s = 1 := by
      calc diagonal r * diagonal r + diagonal s * diagonal s
          = O₂ᵀ * R * (O₂ * O₂ᵀ) * R * O₂ + O₂ᵀ * S * (O₂ * O₂ᵀ) * S * O₂ := by
              rw [← hRdiag₂, ← hSdiag₂]; simp only [Matrix.mul_assoc]
        _ = O₂ᵀ * (R * R + S * S) * O₂ := by
              rw [hO₂_right, Matrix.mul_one, Matrix.mul_one]
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hRS_sq, Matrix.mul_one, hO₂]
    have hk := congrFun (congrFun hdiag_sq k) k
    simpa [Matrix.diagonal_mul_diagonal, sq] using hk
  let w : Fin 4 → ℂ := fun k => (r k : ℂ) + Complex.I * (s k : ℂ)
  have hw_norm : ∀ k, ‖w k‖ = 1 := by
    intro k
    have hnsq : ‖w k‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : (w k).re = r k := by simp [w]
      have him : (w k).im = s k := by simp [w]
      rw [hre, him]
      linarith [hrs_sq k]
    nlinarith [norm_nonneg (w k)]
  let z : Fin 4 → ℂ := fun k => Complex.exp ((((w k).arg / 2 : ℝ) : ℂ) * Complex.I)
  have hz_norm : ∀ k, ‖z k‖ = 1 := fun k => Complex.norm_exp_ofReal_mul_I _
  have hz_sq : ∀ k, z k * z k = w k := by
    intro k
    simp only [z, ← Complex.exp_add]
    have harg : ((((w k).arg / 2 : ℝ) : ℂ) * Complex.I +
        (((w k).arg / 2 : ℝ) : ℂ) * Complex.I) = ((w k).arg : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg]
    have hpolar := Complex.norm_mul_exp_arg_mul_I (w k)
    rw [hw_norm k, Complex.ofReal_one, one_mul] at hpolar
    exact hpolar
  have hz_unit : ∀ k, star (z k) * z k = 1 := by
    intro k
    rw [Complex.star_def, Complex.conj_mul', hz_norm k, Complex.ofReal_one, one_pow]
  let Λ : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal z
  have hΛ_unit : Λ ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    simp only [Λ, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1; ext k; exact hz_unit k
  have hA_diag : (O₂.map Complex.ofReal)ᵀ * A * (O₂.map Complex.ofReal) = Λ * Λ := by
    have htrans : (O₂.map Complex.ofReal)ᵀ = O₂ᵀ.map Complex.ofReal := by ext i j; rfl
    rw [htrans, hA_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← ofReal_map_mul, ← ofReal_map_mul, ← ofReal_map_mul, ← ofReal_map_mul,
      hRdiag₂, hSdiag₂, ofReal_map_diagonal, ofReal_map_diagonal]
    ext i j
    simp only [Λ, Matrix.diagonal_mul_diagonal, Matrix.add_apply, Matrix.smul_apply,
      Matrix.diagonal_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, hz_sq i, w]
    · simp [hij]
  let W : Matrix (Fin 4) (Fin 4) ℂ := M * (O₂.map Complex.ofReal) * Λᴴ
  have hW_unit : W ∈ Matrix.unitaryGroup (Fin 4) ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hM (ofReal_map_mem_unitary hO₂))
      (conjTranspose_mem_unitaryGroup hΛ_unit)
  have hW_orth : Wᵀ * W = 1 := by
    have hΛh_trans : (Λᴴ)ᵀ = Λᴴ := by simp [Λ]
    have hΛh_mul : Λᴴ * (Λ * Λ) * Λᴴ = 1 := by
      have h1 : Λᴴ * Λ = 1 := Matrix.mem_unitaryGroup_iff'.mp hΛ_unit
      have h2 : Λ * Λᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hΛ_unit
      calc Λᴴ * (Λ * Λ) * Λᴴ = (Λᴴ * Λ) * (Λ * Λᴴ) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [h1, h2, Matrix.one_mul]
    calc Wᵀ * W = Λᴴ * ((O₂.map Complex.ofReal)ᵀ * A * (O₂.map Complex.ofReal)) * Λᴴ := by
            simp only [W, A, Matrix.transpose_mul, hΛh_trans, Matrix.mul_assoc]
      _ = Λᴴ * (Λ * Λ) * Λᴴ := by rw [hA_diag]
      _ = 1 := hΛh_mul
  have hW_real : ∀ i j, (W i j).im = 0 := by
    have hW_eq : Wᵀ = Wᴴ := by
      have hWW : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hW_unit
      calc Wᵀ = Wᵀ * (W * Wᴴ) := by rw [hWW, Matrix.mul_one]
        _ = (Wᵀ * W) * Wᴴ := by rw [← Matrix.mul_assoc]
        _ = Wᴴ := by rw [hW_orth, Matrix.one_mul]
    intro i j
    have hij := congrFun (congrFun hW_eq j) i
    simp only [transpose_apply, conjTranspose_apply, Complex.star_def, Complex.ext_iff,
      Complex.conj_im] at hij
    linarith [hij.2]
  let O₁₀ : Matrix (Fin 4) (Fin 4) ℝ := W.map Complex.re
  have hW_map : O₁₀.map Complex.ofReal = W := by
    ext i j
    simp [O₁₀, Complex.ext_iff, hW_real i j]
  have hO₁₀ : O₁₀ᵀ * O₁₀ = 1 := by
    have hmap :
        (O₁₀ᵀ * O₁₀).map Complex.ofReal = (1 : Matrix (Fin 4) (Fin 4) ℝ).map Complex.ofReal := by
      rw [ofReal_map_mul, ofReal_map_one]
      have htr : O₁₀ᵀ.map Complex.ofReal = (O₁₀.map Complex.ofReal)ᵀ := by ext i j; rfl
      rw [htr, hW_map, hW_orth]
    ext i j
    exact Complex.ofReal_injective (congrFun (congrFun hmap i) j)
  have hM_eq₀ : M = O₁₀.map Complex.ofReal * Λ * O₂ᵀ.map Complex.ofReal := by
    have hΛΛ : Λᴴ * Λ = 1 := Matrix.mem_unitaryGroup_iff'.mp hΛ_unit
    have hO₂c : O₂.map Complex.ofReal * O₂ᵀ.map Complex.ofReal = 1 := by
      rw [← ofReal_map_mul, hO₂_right, ofReal_map_one]
    rw [hW_map]
    calc M = M * (O₂.map Complex.ofReal * O₂ᵀ.map Complex.ofReal) := by rw [hO₂c, Matrix.mul_one]
      _ = M * O₂.map Complex.ofReal * (Λᴴ * Λ) * O₂ᵀ.map Complex.ofReal := by
            rw [hΛΛ, Matrix.mul_one, Matrix.mul_assoc]
      _ = W * Λ * O₂ᵀ.map Complex.ofReal := by simp only [W, Matrix.mul_assoc]
  rcases det_orth_eq_one_or_neg_one hO₁₀ with h1 | hneg
  · exact ⟨O₁₀, O₂, z, hO₁₀, h1, hO₂, hO₂_det, hz_norm, hM_eq₀⟩
  · let d' : Fin 4 → ℂ := fun k => if k = 0 then -(z 0) else z k
    refine ⟨O₁₀ * flipSign0, O₂, d', ?_, ?_, hO₂, hO₂_det, ?_, ?_⟩
    · rw [Matrix.transpose_mul, flipSign0_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc O₁₀ᵀ,
        hO₁₀, Matrix.one_mul, flipSign0_mul_self]
    · rw [Matrix.det_mul, hneg, flipSign0_det]; norm_num
    · intro k
      by_cases hk : k = 0
      · subst hk; simp [d', hz_norm 0]
      · simp [d', hk, hz_norm k]
    · rw [ofReal_map_mul, Matrix.mul_assoc (O₁₀.map Complex.ofReal)]
      have hflip_diag : flipSign0.map Complex.ofReal * Matrix.diagonal d' = Λ := by
        rw [flipSign0, ofReal_map_diagonal, Matrix.diagonal_mul_diagonal]
        congr 1; ext k
        fin_cases k <;> simp [d']
      rw [hflip_diag]
      exact hM_eq₀

end RealTakagi

/-! ### Quaternion representation of `SO(4)` -/

section QuaternionSO4

/-- Quaternion product on `ℝ⁴` (`Fin 4 → ℝ`). -/
def qmul (p q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![p 0 * q 0 - p 1 * q 1 - p 2 * q 2 - p 3 * q 3,
    p 0 * q 1 + p 1 * q 0 + p 2 * q 3 - p 3 * q 2,
    p 0 * q 2 - p 1 * q 3 + p 2 * q 0 + p 3 * q 1,
    p 0 * q 3 + p 1 * q 2 - p 2 * q 1 + p 3 * q 0]

/-- Quaternion conjugate on `ℝ⁴`. -/
def qconj (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![p 0, -p 1, -p 2, -p 3]

/-- Squared Euclidean norm on `ℝ⁴`. -/
def qnormSq (p : Fin 4 → ℝ) : ℝ :=
  p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2

/-- Identity quaternion `(1, 0, 0, 0)`. -/
def qone : Fin 4 → ℝ := ![1, 0, 0, 0]

private theorem qmul_assoc (p q r : Fin 4 → ℝ) : qmul (qmul p q) r = qmul p (qmul q r) := by
  ext i; fin_cases i <;> simp [qmul] <;> ring

private theorem qmul_qone (p : Fin 4 → ℝ) : qmul p qone = p := by
  ext i; fin_cases i <;> simp [qmul, qone]

private theorem qone_qmul (p : Fin 4 → ℝ) : qmul qone p = p := by
  ext i; fin_cases i <;> simp [qmul, qone]

private theorem qconj_qmul_self (p : Fin 4 → ℝ) : qmul (qconj p) p = qnormSq p • qone := by
  ext i; fin_cases i <;> simp [qmul, qconj, qnormSq, qone] <;> ring

private theorem qmul_qconj_self (p : Fin 4 → ℝ) : qmul p (qconj p) = qnormSq p • qone := by
  ext i; fin_cases i <;> simp [qmul, qconj, qnormSq, qone] <;> ring

private theorem qconj_qmul (p q : Fin 4 → ℝ) : qconj (qmul p q) = qmul (qconj q) (qconj p) := by
  ext i; fin_cases i <;> simp [qmul, qconj] <;> ring

private theorem qnormSq_qconj (p : Fin 4 → ℝ) : qnormSq (qconj p) = qnormSq p := by
  simp [qnormSq, qconj]

private theorem qnormSq_qmul (p q : Fin 4 → ℝ) : qnormSq (qmul p q) = qnormSq p * qnormSq q := by
  simp [qnormSq, qmul]; ring

/-- Left quaternion multiplication matrix `x ↦ p * x` on `ℝ⁴`. -/
def quatLeftMat (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![p 0, -p 1, -p 2, -p 3;
     p 1,  p 0, -p 3,  p 2;
     p 2,  p 3,  p 0, -p 1;
     p 3, -p 2,  p 1,  p 0]

/-- Right conjugate quaternion multiplication matrix `x ↦ x * conj(q)` on `ℝ⁴`. -/
def quatRightMat (q : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![ q 0,  q 1,  q 2,  q 3;
     -q 1,  q 0, -q 3,  q 2;
     -q 2,  q 3,  q 0, -q 1;
     -q 3, -q 2,  q 1,  q 0]

/-- The `4 × 4` real matrix representing `x ↦ p * x * conj(q)` on `ℝ⁴`. -/
def quatMat (p q : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  quatLeftMat p * quatRightMat q

private theorem quatLeftMat_mulVec (p x : Fin 4 → ℝ) : quatLeftMat p *ᵥ x = qmul p x := by
  ext i; fin_cases i <;> simp [quatLeftMat, qmul, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
    ring

private theorem quatRightMat_mulVec (q x : Fin 4 → ℝ) :
    quatRightMat q *ᵥ x = qmul x (qconj q) := by
  ext i
  fin_cases i <;>
    simp [quatRightMat, qmul, qconj, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

private theorem quatMat_mulVec (p q x : Fin 4 → ℝ) :
    quatMat p q *ᵥ x = qmul p (qmul x (qconj q)) := by
  rw [quatMat, ← Matrix.mulVec_mulVec, quatRightMat_mulVec, quatLeftMat_mulVec]

private theorem quatLeftMat_mul (p₁ p₂ : Fin 4 → ℝ) :
    quatLeftMat p₁ * quatLeftMat p₂ = quatLeftMat (qmul p₁ p₂) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec, quatLeftMat_mulVec, quatLeftMat_mulVec, quatLeftMat_mulVec,
    qmul_assoc]

private theorem quatLeftMat_one : quatLeftMat qone = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [quatLeftMat, qone]

private theorem quatRightMat_one : quatRightMat qone = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [quatRightMat, qone]

private theorem quatLeftMat_det (p : Fin 4 → ℝ) : (quatLeftMat p).det = qnormSq p ^ 2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, quatLeftMat, qnormSq,
    Fin.val_zero, Fin.val_one, Fin.val_two, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.succAbove]
  simp [Fin.lt_def]
  ring

private theorem quatLeftMat_orth {p : Fin 4 → ℝ} (hp : qnormSq p = 1) :
    (quatLeftMat p)ᵀ * quatLeftMat p = 1 := by
  have hsq : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = 1 := hp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatLeftMat, Matrix.mul_apply, Fin.sum_univ_four] <;> nlinarith [hsq]

/-- 3D cross product on `Fin 3 → ℝ`. -/
private def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Every `R ∈ SO(3)` has a unit fixed axis `R v = v`. -/
private theorem exists_so3_axis {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : Rᵀ * R = 1) (hdet : R.det = 1) :
    ∃ v : Fin 3 → ℝ, (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) ∧ R *ᵥ v = v := by
  have hdet0 : (R - 1).det = 0 := by
    have hfac : R - 1 = R * (1 - Rᵀ) := by
      rw [Matrix.mul_sub, Matrix.mul_one, mul_eq_one_comm.1 hR]
    have h1 : (R - 1).det = (1 - R).det := by
      calc (R - 1).det = (R * (1 - Rᵀ)).det := by rw [hfac]
        _ = R.det * (1 - Rᵀ).det := Matrix.det_mul _ _
        _ = (1 - Rᵀ).det := by rw [hdet, one_mul]
        _ = ((1 - R)ᵀ).det := by rw [Matrix.transpose_sub, Matrix.transpose_one]
        _ = (1 - R).det := Matrix.det_transpose _
    have h2 : (1 - R).det = -(R - 1).det := by
      have hneg : (1 - R : Matrix (Fin 3) (Fin 3) ℝ) = -(R - 1) := by abel
      rw [hneg, Matrix.det_neg, Fintype.card_fin]
      ring
    linarith
  obtain ⟨v₀, hv₀_ne, hv₀_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
  have hnorm_pos : 0 < v₀ 0 ^ 2 + v₀ 1 ^ 2 + v₀ 2 ^ 2 := by
    by_contra hle
    push Not at hle
    have h0 : v₀ 0 = 0 := by nlinarith [sq_nonneg (v₀ 0), sq_nonneg (v₀ 1), sq_nonneg (v₀ 2)]
    have h1 : v₀ 1 = 0 := by nlinarith [sq_nonneg (v₀ 0), sq_nonneg (v₀ 1), sq_nonneg (v₀ 2)]
    have h2 : v₀ 2 = 0 := by nlinarith [sq_nonneg (v₀ 0), sq_nonneg (v₀ 1), sq_nonneg (v₀ 2)]
    apply hv₀_ne
    ext i; fin_cases i <;> assumption
  let s : ℝ := Real.sqrt (v₀ 0 ^ 2 + v₀ 1 ^ 2 + v₀ 2 ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.2 hnorm_pos
  have hs_sq : s ^ 2 = v₀ 0 ^ 2 + v₀ 1 ^ 2 + v₀ 2 ^ 2 := Real.sq_sqrt hnorm_pos.le
  let v : Fin 3 → ℝ := s⁻¹ • v₀
  have hRv₀ : R *ᵥ v₀ = v₀ := by
    have hsub : R *ᵥ v₀ - v₀ = 0 := by
      simpa [Matrix.sub_mulVec, Matrix.one_mulVec] using hv₀_ker
    exact sub_eq_zero.1 hsub
  refine ⟨v, ?_, ?_⟩
  · simp only [v, Pi.smul_apply, smul_eq_mul]
    have hcalc : (s⁻¹ * v₀ 0) ^ 2 + (s⁻¹ * v₀ 1) ^ 2 + (s⁻¹ * v₀ 2) ^ 2 =
        (v₀ 0 ^ 2 + v₀ 1 ^ 2 + v₀ 2 ^ 2) / s ^ 2 := by field_simp
    rw [hcalc, hs_sq, div_self hnorm_pos.ne']
  · simp only [v, Matrix.mulVec_smul, hRv₀]

/-- Complete a unit vector `v ∈ S²` to a positively oriented orthonormal basis `(v, w₁, w₂)`. -/
private theorem exists_so3_frame {v : Fin 3 → ℝ} (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) :
    ∃ w₁ w₂ : Fin 3 → ℝ,
      (w₁ 0 ^ 2 + w₁ 1 ^ 2 + w₁ 2 ^ 2 = 1) ∧
      (w₂ 0 ^ 2 + w₂ 1 ^ 2 + w₂ 2 ^ 2 = 1) ∧
      v ⬝ᵥ w₁ = 0 ∧ v ⬝ᵥ w₂ = 0 ∧ w₁ ⬝ᵥ w₂ = 0 ∧
      w₂ = cross3 v w₁ ∧ cross3 v w₂ = -w₁ ∧
      (Matrix.of fun i j : Fin 3 => ![v, w₁, w₂] j i).det = 1 := by
  obtain ⟨w₁, hw₁_norm, hw₁_orth⟩ :
      ∃ w₁ : Fin 3 → ℝ, (w₁ 0 ^ 2 + w₁ 1 ^ 2 + w₁ 2 ^ 2 = 1) ∧ v ⬝ᵥ w₁ = 0 := by
    by_cases hxy : v 0 ^ 2 + v 1 ^ 2 = 0
    · refine ⟨![1, 0, 0], by norm_num, ?_⟩
      have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      simp [dotProduct, Fin.sum_univ_three, hv0]
    · have hpos : 0 < v 0 ^ 2 + v 1 ^ 2 :=
        lt_of_le_of_ne (by positivity) (Ne.symm hxy)
      let t : ℝ := Real.sqrt (v 0 ^ 2 + v 1 ^ 2)
      have ht_pos : 0 < t := Real.sqrt_pos.2 hpos
      have ht_sq : t ^ 2 = v 0 ^ 2 + v 1 ^ 2 := Real.sq_sqrt hpos.le
      refine ⟨![-(v 1) / t, v 0 / t, 0], ?_, ?_⟩
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have hcalc : (-(v 1) / t) ^ 2 + (v 0 / t) ^ 2 + 0 ^ 2 = (v 0 ^ 2 + v 1 ^ 2) / t ^ 2 := by
          field_simp; ring
        rw [hcalc, ht_sq, div_self hpos.ne']
      · simp [dotProduct, Fin.sum_univ_three]; ring
  let w₂ : Fin 3 → ℝ := cross3 v w₁
  have hw₁_dot : v 0 * w₁ 0 + v 1 * w₁ 1 + v 2 * w₁ 2 = 0 := by
    simpa [dotProduct, Fin.sum_univ_three] using hw₁_orth
  refine ⟨w₁, w₂, hw₁_norm, ?_, hw₁_orth, ?_, ?_, rfl, ?_, ?_⟩
  · simp [w₂, cross3]; nlinarith [hv, hw₁_norm, hw₁_dot]
  · simp [dotProduct, Fin.sum_univ_three, w₂, cross3]; ring
  · simp [dotProduct, Fin.sum_univ_three, w₂, cross3]; ring
  · ext i
    fin_cases i
    · simp [cross3, w₂]; linear_combination -w₁ 0 * hv + v 0 * hw₁_dot
    · simp [cross3, w₂]; linear_combination -w₁ 1 * hv + v 1 * hw₁_dot
    · simp [cross3, w₂]; linear_combination -w₁ 2 * hv + v 2 * hw₁_dot
  · rw [Matrix.det_fin_three]; simp [w₂, cross3]; nlinarith [hv, hw₁_norm, hw₁_dot]

/-- Quaternion conjugation fixes its axis vector. -/
private theorem quatMat_conj_axis (α β : ℝ) (v : Fin 3 → ℝ)
    (hαβ : α ^ 2 + β ^ 2 = 1) (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) :
    quatMat ![α, β * v 0, β * v 1, β * v 2] ![α, β * v 0, β * v 1, β * v 2] *ᵥ
      ![0, v 0, v 1, v 2] = ![0, v 0, v 1, v 2] := by
  rw [quatMat_mulVec]
  ext i
  fin_cases i
  · simp [qmul, qconj]; ring
  · simp [qmul, qconj]; linear_combination v 0 * hαβ + (β ^ 2 * v 0) * hv
  · simp [qmul, qconj]; linear_combination v 1 * hαβ + (β ^ 2 * v 1) * hv
  · simp [qmul, qconj]; linear_combination v 2 * hαβ + (β ^ 2 * v 2) * hv

/-- Quaternion conjugation rotates any vector `u ⊥ v` in the plane `(u, v × u)` by angle `θ`
with `cos θ = α² - β²` and `sin θ = 2 α β`. -/
private theorem quatMat_conj_perp (α β c s : ℝ) (v u w : Fin 3 → ℝ)
    (hcos : α ^ 2 - β ^ 2 = c) (hsin : 2 * α * β = s)
    (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1)
    (hvu : v 0 * u 0 + v 1 * u 1 + v 2 * u 2 = 0)
    (hw : w = cross3 v u) :
    quatMat ![α, β * v 0, β * v 1, β * v 2] ![α, β * v 0, β * v 1, β * v 2] *ᵥ
      ![0, u 0, u 1, u 2] = ![0, c * u 0 + s * w 0, c * u 1 + s * w 1, c * u 2 + s * w 2] := by
  subst hw
  rw [quatMat_mulVec]
  ext i
  fin_cases i
  · simp [qmul, qconj]; ring
  · simp [qmul, qconj, cross3]
    linear_combination u 0 * hcos - β ^ 2 * u 0 * hv + 2 * β ^ 2 * v 0 * hvu +
      (v 1 * u 2 - v 2 * u 1) * hsin
  · simp [qmul, qconj, cross3]
    linear_combination u 1 * hcos - β ^ 2 * u 1 * hv + 2 * β ^ 2 * v 1 * hvu +
      (v 2 * u 0 - v 0 * u 2) * hsin
  · simp [qmul, qconj, cross3]
    linear_combination u 2 * hcos - β ^ 2 * u 2 * hv + 2 * β ^ 2 * v 2 * hvu +
      (v 0 * u 1 - v 1 * u 0) * hsin

private theorem exists_half_angle {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    ∃ α β : ℝ, α ^ 2 + β ^ 2 = 1 ∧ α ^ 2 - β ^ 2 = c ∧ 2 * α * β = s := by
  let zcs : ℂ := (c : ℂ) + Complex.I * (s : ℂ)
  have hzcs_norm : ‖zcs‖ = 1 := by
    have hnsq : ‖zcs‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : zcs.re = c := by simp [zcs]
      have him : zcs.im = s := by simp [zcs]
      rw [hre, him]; linarith [hcs]
    nlinarith [norm_nonneg zcs]
  let θ : ℝ := zcs.arg
  have hpolar : ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) = zcs := by
    have h := Complex.norm_mul_exp_arg_mul_I zcs
    rw [hzcs_norm, Complex.ofReal_one, one_mul, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
    exact h
  have hcos_θ : Real.cos θ = c := by
    have hre := congrArg Complex.re hpolar
    simp only [zcs, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul] at hre
    exact hre
  have hsin_θ : Real.sin θ = s := by
    have him := congrArg Complex.im hpolar
    simp only [zcs, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, one_mul, add_zero, zero_add] at him
    exact him
  refine ⟨Real.cos (θ / 2), Real.sin (θ / 2), ?_, ?_, ?_⟩
  · rw [add_comm]; exact Real.sin_sq_add_cos_sq (θ / 2)
  · have h := Real.cos_two_mul (θ / 2)
    have h1 := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring, hcos_θ] at h
    nlinarith [h, h1]
  · have h := Real.sin_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring, hsin_θ] at h
    linarith

private theorem emb_add_smul_eq (c s : ℝ) (w₁ w₂ : Fin 3 → ℝ) :
    ![0, c * w₁ 0 + s * w₂ 0, c * w₁ 1 + s * w₂ 1, c * w₁ 2 + s * w₂ 2] =
    ![0, (c • w₁ + s • w₂) 0, (c • w₁ + s • w₂) 1, (c • w₁ + s • w₂) 2] := by
  ext i; fin_cases i <;> simp

private theorem emb_sub_smul_eq (c s : ℝ) (w₁ w₂ : Fin 3 → ℝ) :
    ![0, c * w₂ 0 + s * (-w₁) 0, c * w₂ 1 + s * (-w₁) 1, c * w₂ 2 + s * (-w₁) 2] =
    ![0, ((-s) • w₁ + c • w₂) 0, ((-s) • w₁ + c • w₂) 1, ((-s) • w₁ + c • w₂) 2] := by
  ext i; fin_cases i <;> simp <;> ring

/-- Every `R ∈ SO(3)` is realized by conjugation `x ↦ q x q̄` on pure imaginary quaternions. -/
private theorem exists_so3_quat {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : Rᵀ * R = 1) (hdet : R.det = 1) :
    ∃ q : Fin 4 → ℝ, qnormSq q = 1 ∧
      ∀ x : Fin 3 → ℝ,
        quatMat q q *ᵥ ![0, x 0, x 1, x 2] = ![0, (R *ᵥ x) 0, (R *ᵥ x) 1, (R *ᵥ x) 2] := by
  obtain ⟨v, hv_norm, hRv⟩ := exists_so3_axis hR hdet
  obtain ⟨w₁, w₂, hw₁_norm, hw₂_norm, hvw₁, hvw₂, hw₁w₂, hw₂_eq, hvw₂_cross, hP_det⟩ :=
    exists_so3_frame hv_norm
  let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => ![v, w₁, w₂] j i
  have hP_orth : Pᵀ * P = 1 := by
    ext j k
    simp only [Matrix.mul_apply, transpose_apply, Matrix.one_apply, Fin.sum_univ_three]
    fin_cases j <;> fin_cases k <;> simp [P]
    · linarith [hv_norm]
    · simpa [dotProduct, Fin.sum_univ_three] using hvw₁
    · simpa [dotProduct, Fin.sum_univ_three] using hvw₂
    · rw [dotProduct_comm] at hvw₁; simpa [dotProduct, Fin.sum_univ_three] using hvw₁
    · linarith [hw₁_norm]
    · simpa [dotProduct, Fin.sum_univ_three] using hw₁w₂
    · rw [dotProduct_comm] at hvw₂; simpa [dotProduct, Fin.sum_univ_three] using hvw₂
    · rw [dotProduct_comm] at hw₁w₂; simpa [dotProduct, Fin.sum_univ_three] using hw₁w₂
    · linarith [hw₂_norm]
  obtain ⟨c, s, hcs_sq, hRw₁, hRw₂⟩ :
      ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧
        R *ᵥ w₁ = c • w₁ + s • w₂ ∧ R *ᵥ w₂ = (-s) • w₁ + c • w₂ := by
    let S : Matrix (Fin 3) (Fin 3) ℝ := Pᵀ * R * P
    have hS_orth : Sᵀ * S = 1 := by
      calc Sᵀ * S = Pᵀ * (Rᵀ * (P * Pᵀ) * R) * P := by
              simp only [S, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = 1 := by
              rw [mul_eq_one_comm.1 hP_orth, Matrix.mul_one, hR, Matrix.mul_one, hP_orth]
    have hS_det : S.det = 1 := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hP_det, hdet]
      norm_num
    have hS_col0 : ∀ i : Fin 3, S i 0 = if i = 0 then 1 else 0 := by
      have hP0 : P *ᵥ ![1, 0, 0] = v := by
        ext i; simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have hS0 : S *ᵥ ![1, 0, 0] = ![1, 0, 0] := by
        calc S *ᵥ ![1, 0, 0] = Pᵀ *ᵥ (R *ᵥ (P *ᵥ ![1, 0, 0])) := by
                simp only [S, ← Matrix.mulVec_mulVec]
          _ = Pᵀ *ᵥ (P *ᵥ ![1, 0, 0]) := by rw [hP0, hRv]
          _ = ![1, 0, 0] := by rw [Matrix.mulVec_mulVec, hP_orth, Matrix.one_mulVec]
      intro i
      have hi := congrFun hS0 i
      have hcol : (S *ᵥ ![1, 0, 0]) i = S i 0 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hcol] at hi
      fin_cases i <;> simpa using hi
    have hS_row0 : ∀ j : Fin 3, S 0 j = if j = 0 then 1 else 0 := by
      intro j
      by_cases hj : j = 0
      · subst hj; simpa using hS_col0 0
      · have h0j := congrFun (congrFun hS_orth 0) j
        have h01 : (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 j = 0 := by simp [Ne.symm hj]
        rw [h01] at h0j
        simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_three, hS_col0] at h0j
        simpa [hj] using h0j
    have hcs_sq : S 1 1 ^ 2 + S 2 1 ^ 2 = 1 := by
      have h11 := congrFun (congrFun hS_orth 1) 1
      have h01 : S 0 1 = 0 := by simpa using hS_row0 1
      simp only [Matrix.mul_apply, transpose_apply, Matrix.one_apply, ↓reduceIte,
        Fin.sum_univ_three, h01, zero_mul, zero_add] at h11
      nlinarith [h11]
    have hS22_S12 : S 2 2 = S 1 1 ∧ S 1 2 = -(S 2 1) := by
      have h12 := congrFun (congrFun hS_orth 1) 2
      have hdet3 := hS_det
      rw [Matrix.det_fin_three] at hdet3
      have h00 : S 0 0 = 1 := by simpa using hS_col0 0
      have h10 : S 1 0 = 0 := by simpa using hS_col0 1
      have h20 : S 2 0 = 0 := by simpa using hS_col0 2
      have h01 : S 0 1 = 0 := by simpa using hS_row0 1
      have h02 : S 0 2 = 0 := by simpa using hS_row0 2
      have h12_rhs : (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 2 = 0 := by simp
      rw [h12_rhs] at h12
      simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_three,
        h00, h10, h20, h01, h02, zero_mul, zero_add] at h12 hdet3
      have h12' : S 1 1 * S 1 2 + S 2 1 * S 2 2 = 0 := by linarith
      have hdet' : S 1 1 * S 2 2 - S 1 2 * S 2 1 = 1 := by linarith
      exact ⟨by linear_combination S 1 1 * hdet' + S 2 1 * h12' - S 2 2 * hcs_sq,
        by linear_combination S 1 1 * h12' - S 2 1 * hdet' - S 1 2 * hcs_sq⟩
    have hPS : R * P = P * S := by
      calc R * P = (P * Pᵀ) * (R * P) := by rw [mul_eq_one_comm.1 hP_orth, Matrix.one_mul]
        _ = P * S := by simp only [S, Matrix.mul_assoc]
    refine ⟨S 1 1, S 2 1, hcs_sq, ?_, ?_⟩
    · ext i
      have hi := congrFun (congrFun hPS i) 1
      have hlhs : (R * P) i 1 = (R *ᵥ w₁) i := by
        simp [P, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have h01 : S 0 1 = 0 := by simpa using hS_row0 1
      have hrhs : (P * S) i 1 = S 1 1 * w₁ i + S 2 1 * w₂ i := by
        simp [P, Matrix.mul_apply, Fin.sum_univ_three, h01, mul_comm]
      simpa [hlhs, hrhs] using hi
    · ext i
      have hi := congrFun (congrFun hPS i) 2
      have hlhs : (R * P) i 2 = (R *ᵥ w₂) i := by
        simp [P, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have h02 : S 0 2 = 0 := by simpa using hS_row0 2
      have hrhs : (P * S) i 2 = (-(S 2 1)) * w₁ i + S 1 1 * w₂ i := by
        simp [P, Matrix.mul_apply, Fin.sum_univ_three, h02, hS22_S12.1, hS22_S12.2, mul_comm]
      simpa [hlhs, hrhs] using hi
  obtain ⟨α, β, hαβ_sq, hcos_dbl, hsin_dbl⟩ := exists_half_angle hcs_sq
  let q : Fin 4 → ℝ := ![α, β * v 0, β * v 1, β * v 2]
  have hq_norm : qnormSq q = 1 := by
    simp only [qnormSq, q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    nlinarith [hv_norm, hαβ_sq]
  let emb : (Fin 3 → ℝ) → (Fin 4 → ℝ) := fun x => ![0, x 0, x 1, x 2]
  have hQ_v : quatMat q q *ᵥ emb v = emb (R *ᵥ v) := by
    rw [hRv]
    exact quatMat_conj_axis α β v hαβ_sq hv_norm
  have hQ_w₁ : quatMat q q *ᵥ emb w₁ = emb (R *ᵥ w₁) := by
    have hvw₁' : v 0 * w₁ 0 + v 1 * w₁ 1 + v 2 * w₁ 2 = 0 := by
      simpa [dotProduct, Fin.sum_univ_three] using hvw₁
    rw [hRw₁]
    exact (quatMat_conj_perp α β c s v w₁ w₂ hcos_dbl hsin_dbl hv_norm hvw₁' hw₂_eq).trans
      (emb_add_smul_eq c s w₁ w₂)
  have hQ_w₂ : quatMat q q *ᵥ emb w₂ = emb (R *ᵥ w₂) := by
    have hvw₂' : v 0 * w₂ 0 + v 1 * w₂ 1 + v 2 * w₂ 2 = 0 := by
      simpa [dotProduct, Fin.sum_univ_three] using hvw₂
    rw [hRw₂]
    exact (quatMat_conj_perp α β c s v w₂ (-w₁) hcos_dbl hsin_dbl hv_norm hvw₂'
      hvw₂_cross.symm).trans (emb_sub_smul_eq c s w₁ w₂)
  refine ⟨q, hq_norm, fun x => ?_⟩
  have hx_decomp : x = (v ⬝ᵥ x) • v + (w₁ ⬝ᵥ x) • w₁ + (w₂ ⬝ᵥ x) • w₂ := by
    have hPP : P * Pᵀ = 1 := mul_eq_one_comm.1 hP_orth
    have hx1 : (P * Pᵀ) *ᵥ x = x := by rw [hPP, Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec] at hx1
    have hPtx : Pᵀ *ᵥ x = ![v ⬝ᵥ x, w₁ ⬝ᵥ x, w₂ ⬝ᵥ x] := by
      ext j; fin_cases j <;> simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hPtx] at hx1
    ext i
    have hi := congrFun hx1 i
    simpa [P, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm] using hi.symm
  have hemb_add : ∀ y z : Fin 3 → ℝ, emb (y + z) = emb y + emb z := by
    intro y z; ext i; fin_cases i <;> simp [emb]
  have hemb_smul : ∀ (a : ℝ) (y : Fin 3 → ℝ), emb (a • y) = a • emb y := by
    intro a y; ext i; fin_cases i <;> simp [emb]
  have hemb_x : emb x = (v ⬝ᵥ x) • emb v + (w₁ ⬝ᵥ x) • emb w₁ + (w₂ ⬝ᵥ x) • emb w₂ := by
    conv_lhs => rw [hx_decomp]
    rw [hemb_add, hemb_add, hemb_smul, hemb_smul, hemb_smul]
  change quatMat q q *ᵥ emb x = emb (R *ᵥ x)
  rw [hemb_x, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_smul, hQ_v, hQ_w₁, hQ_w₂]
  conv_rhs => rw [hx_decomp]
  rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_smul, hemb_add, hemb_add, hemb_smul, hemb_smul, hemb_smul]

/-- **Surjectivity of `S³ × S³ → SO(4)`**:
every `O ∈ SO(4)` (`Oᵀ * O = 1`, `O.det = 1`) equals `quatMat p q` (`x ↦ p x q̄`) for some unit
quaternions `p, q : Fin 4 → ℝ` (`qnormSq p = 1`, `qnormSq q = 1`). -/
theorem exists_quatMat_eq_of_so4 {O : Matrix (Fin 4) (Fin 4) ℝ}
    (hO : Oᵀ * O = 1) (hdet : O.det = 1) :
    ∃ p q : Fin 4 → ℝ, qnormSq p = 1 ∧ qnormSq q = 1 ∧ O = quatMat p q := by
  let u : Fin 4 → ℝ := fun i => O i 0
  have hu_norm : qnormSq u = 1 := by
    have h00 := congrFun (congrFun hO 0) 0
    simpa [u, qnormSq, Matrix.mul_apply, transpose_apply, Fin.sum_univ_four, sq] using h00
  let O' : Matrix (Fin 4) (Fin 4) ℝ := quatLeftMat (qconj u) * O
  have hQu_orth : (quatLeftMat (qconj u))ᵀ * quatLeftMat (qconj u) = 1 :=
    quatLeftMat_orth (by rw [qnormSq_qconj, hu_norm])
  have hO'_orth : O'ᵀ * O' = 1 := by
    calc O'ᵀ * O' = Oᵀ * ((quatLeftMat (qconj u))ᵀ * quatLeftMat (qconj u)) * O := by
            simp only [O', Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hQu_orth, Matrix.mul_one, hO]
  have hO'_det : O'.det = 1 := by
    rw [Matrix.det_mul, quatLeftMat_det, qnormSq_qconj, hu_norm, one_pow, hdet, mul_one]
  have hO'_col0 : ∀ i : Fin 4, O' i 0 = if i = 0 then 1 else 0 := by
    have hmv : O' *ᵥ qone = qone := by
      have hOe : O *ᵥ qone = u := by
        ext i; simp [u, qone, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      rw [show O' *ᵥ qone = quatLeftMat (qconj u) *ᵥ (O *ᵥ qone) from by
            simp only [O', ← Matrix.mulVec_mulVec],
        hOe, quatLeftMat_mulVec, qconj_qmul_self, hu_norm, one_smul]
    intro i
    have hi := congrFun hmv i
    have hcol : (O' *ᵥ qone) i = O' i 0 := by
      simp [qone, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    rw [hcol] at hi
    fin_cases i <;> simpa [qone] using hi
  have hO'_row0 : ∀ j : Fin 4, O' 0 j = if j = 0 then 1 else 0 := by
    intro j
    by_cases hj : j = 0
    · subst hj; simpa using hO'_col0 0
    · have h0j := congrFun (congrFun hO'_orth 0) j
      have h01 : (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 j = 0 := by simp [Ne.symm hj]
      rw [h01] at h0j
      simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_four, hO'_col0] at h0j
      simpa [hj] using h0j
  let R : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => O' i.succ j.succ
  have hR_orth : Rᵀ * R = 1 := by
    ext i j
    have hij := congrFun (congrFun hO'_orth i.succ) j.succ
    simp only [Matrix.mul_apply, transpose_apply, Matrix.one_apply, Fin.sum_univ_succ,
      hO'_row0 i.succ, hO'_row0 j.succ, Fin.succ_ne_zero, ↓reduceIte, zero_mul, zero_add] at hij
    simp only [Matrix.mul_apply, transpose_apply, Matrix.one_apply, Fin.sum_univ_three, R,
      Matrix.of_apply]
    simpa [Fin.succ_inj, add_assoc] using hij
  have hR_det : R.det = 1 := by
    have h4 := hO'_det
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four] at h4
    have h00 : O' 0 0 = 1 := by simpa using hO'_col0 0
    have h01 : O' 0 1 = 0 := by simpa using hO'_row0 1
    have h02 : O' 0 2 = 0 := by simpa using hO'_row0 2
    have h03 : O' 0 3 = 0 := by simpa using hO'_row0 3
    simp only [h00, h01, h02, h03, Fin.val_zero, pow_zero, one_mul, mul_zero, zero_mul,
      add_zero] at h4
    have hsub : O'.submatrix Fin.succ (Fin.succAbove 0) = R := by
      ext i j; simp [R]
    rwa [hsub] at h4
  obtain ⟨q, hq_norm, hRq⟩ := exists_so3_quat hR_orth hR_det
  have hO'_eq : O' = quatMat q q := by
    apply Matrix.ext_of_mulVec_single
    intro j
    fin_cases j
    · change O' *ᵥ Pi.single (0 : Fin 4) 1 = quatMat q q *ᵥ Pi.single (0 : Fin 4) 1
      have hsingle0 : (Pi.single (0 : Fin 4) (1 : ℝ)) = qone := by
        ext i; fin_cases i <;> simp [qone]
      rw [hsingle0, quatMat_mulVec, qone_qmul, qmul_qconj_self, hq_norm, one_smul]
      ext i; fin_cases i <;> simp [qone, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hO'_col0]
    · change O' *ᵥ Pi.single (1 : Fin 4) 1 = quatMat q q *ᵥ Pi.single (1 : Fin 4) 1
      have hsingle : (Pi.single (1 : Fin 4) (1 : ℝ)) = ![0, 1, 0, 0] := by
        ext i; fin_cases i <;> simp
      have hq1 : quatMat q q *ᵥ ![0, 1, 0, 0] =
          ![0, (R *ᵥ ![1, 0, 0]) 0, (R *ᵥ ![1, 0, 0]) 1, (R *ᵥ ![1, 0, 0]) 2] := hRq ![1, 0, 0]
      rw [hsingle, hq1]
      ext i; fin_cases i <;>
        simp [R, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, hO'_row0]
    · change O' *ᵥ Pi.single (2 : Fin 4) 1 = quatMat q q *ᵥ Pi.single (2 : Fin 4) 1
      have hsingle : (Pi.single (2 : Fin 4) (1 : ℝ)) = ![0, 0, 1, 0] := by
        ext i; fin_cases i <;> simp
      have hq2 : quatMat q q *ᵥ ![0, 0, 1, 0] =
          ![0, (R *ᵥ ![0, 1, 0]) 0, (R *ᵥ ![0, 1, 0]) 1, (R *ᵥ ![0, 1, 0]) 2] := hRq ![0, 1, 0]
      rw [hsingle, hq2]
      ext i; fin_cases i <;>
        simp [R, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, hO'_row0]
    · change O' *ᵥ Pi.single (3 : Fin 4) 1 = quatMat q q *ᵥ Pi.single (3 : Fin 4) 1
      have hsingle : (Pi.single (3 : Fin 4) (1 : ℝ)) = ![0, 0, 0, 1] := by
        ext i; fin_cases i <;> simp
      have hq3 : quatMat q q *ᵥ ![0, 0, 0, 1] =
          ![0, (R *ᵥ ![0, 0, 1]) 0, (R *ᵥ ![0, 0, 1]) 1, (R *ᵥ ![0, 0, 1]) 2] := hRq ![0, 0, 1]
      rw [hsingle, hq3]
      ext i; fin_cases i <;>
        simp [R, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, hO'_row0]
  refine ⟨qmul u q, q, by rw [qnormSq_qmul, hu_norm, hq_norm, mul_one], hq_norm, ?_⟩
  calc O = (quatLeftMat u * quatLeftMat (qconj u)) * O := by
          rw [quatLeftMat_mul, qmul_qconj_self, hu_norm, one_smul, quatLeftMat_one, Matrix.one_mul]
    _ = quatLeftMat u * O' := by simp only [O', Matrix.mul_assoc]
    _ = quatLeftMat u * (quatLeftMat q * quatRightMat q) := by rw [hO'_eq, quatMat]
    _ = quatMat (qmul u q) q := by rw [← Matrix.mul_assoc, quatLeftMat_mul, quatMat]

end QuaternionSO4

/-! ### Magic basis, Cartan decomposition of `U(4)`, and full Harrow–Nielsen Theorem 5 -/

section MagicBasisAndCartan

/-- Unnormalized magic-basis matrix `√2 · Q`. -/
private def magicQRaw : Matrix (Fin 2 × Fin 2) (Fin 4) ℂ :=
  Matrix.of fun p k =>
    (![![![1, 0, 0, Complex.I], ![0, Complex.I, 1, 0]],
       ![![0, Complex.I, -1, 0], ![1, 0, 0, -Complex.I]]] p.1 p.2) k

/-- The `4 × 4` magic-basis unitary matrix `Q` sending computational Bell-type basis vectors
to the simultaneous eigenbasis of `X ⊗ X`, `Y ⊗ Y`, and `Z ⊗ Z`. -/
noncomputable def magicQ : Matrix (Fin 2 × Fin 2) (Fin 4) ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • magicQRaw

private theorem inv_sqrt2_sq :
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simp

private theorem magicQ_conj_mul (M : Matrix (Fin 4) (Fin 4) ℂ) :
    magicQ * M * magicQᴴ = ((2 : ℂ)⁻¹) • (magicQRaw * M * magicQRawᴴ) := by
  simp only [magicQ, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  simp only [Complex.star_def, map_inv₀, Complex.conj_ofReal, inv_sqrt2_sq]

theorem magicQ_conjTranspose_mul : magicQᴴ * magicQ = 1 := by
  have hraw : magicQRawᴴ * magicQRaw = (2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [magicQRaw, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two] <;> ring_nf
  simp only [magicQ, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hraw,
    Complex.star_def, map_inv₀, Complex.conj_ofReal]
  rw [← mul_assoc, inv_sqrt2_sq, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]

theorem magicQ_mul_conjTranspose : magicQ * magicQᴴ = 1 := by
  have hraw :
      magicQRaw * magicQRawᴴ = (2 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      simp [magicQRaw, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_four] <;>
      ring_nf
  simp only [magicQ, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hraw,
    Complex.star_def, map_inv₀, Complex.conj_ofReal]
  rw [← mul_assoc, inv_sqrt2_sq, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]

/-- Left quaternion `SU(2)` embedding `p ↦ p₀ I + i (p₁ X - p₂ Y + p₃ Z)`. -/
def su2Left (p : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(p 0 : ℂ) + Complex.I * (p 3 : ℂ), -(p 2 : ℂ) + Complex.I * (p 1 : ℂ);
     (p 2 : ℂ) + Complex.I * (p 1 : ℂ), (p 0 : ℂ) - Complex.I * (p 3 : ℂ)]

/-- Right quaternion `SU(2)` embedding `q ↦ q₀ I - i (q₁ X + q₂ Y + q₃ Z)`. -/
def su2Right (q : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(q 0 : ℂ) - Complex.I * (q 3 : ℂ), -(q 2 : ℂ) - Complex.I * (q 1 : ℂ);
     (q 2 : ℂ) - Complex.I * (q 1 : ℂ), (q 0 : ℂ) + Complex.I * (q 3 : ℂ)]

theorem su2Left_mem_unitary {p : Fin 4 → ℝ} (hp : qnormSq p = 1) :
    su2Left p ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have hpC : ((p 0 : ℂ) ^ 2 + (p 1 : ℂ) ^ 2 + (p 2 : ℂ) ^ 2 + (p 3 : ℂ) ^ 2) = 1 := by
    exact_mod_cast hp
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su2Left, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two] <;>
    ring_nf <;>
    simp [Complex.I_sq] <;>
    linear_combination hpC

theorem su2Left_det {p : Fin 4 → ℝ} (hp : qnormSq p = 1) : (su2Left p).det = 1 := by
  have hpC : ((p 0 : ℂ) ^ 2 + (p 1 : ℂ) ^ 2 + (p 2 : ℂ) ^ 2 + (p 3 : ℂ) ^ 2) = 1 := by
    exact_mod_cast hp
  rw [Matrix.det_fin_two]
  simp only [su2Left, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  ring_nf
  simp only [Complex.I_sq]
  linear_combination hpC

theorem su2Right_mem_unitary {q : Fin 4 → ℝ} (hq : qnormSq q = 1) :
    su2Right q ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have hqC : ((q 0 : ℂ) ^ 2 + (q 1 : ℂ) ^ 2 + (q 2 : ℂ) ^ 2 + (q 3 : ℂ) ^ 2) = 1 := by
    exact_mod_cast hq
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su2Right, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two] <;>
    ring_nf <;>
    simp [Complex.I_sq] <;>
    linear_combination hqC

theorem su2Right_det {q : Fin 4 → ℝ} (hq : qnormSq q = 1) : (su2Right q).det = 1 := by
  have hqC : ((q 0 : ℂ) ^ 2 + (q 1 : ℂ) ^ 2 + (q 2 : ℂ) ^ 2 + (q 3 : ℂ) ^ 2) = 1 := by
    exact_mod_cast hq
  rw [Matrix.det_fin_two]
  simp only [su2Right, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  ring_nf
  simp only [Complex.I_sq]
  linear_combination hqC

private theorem magicQ_mul_quatLeftMat_mul_conjTranspose (p : Fin 4 → ℝ) :
    magicQ * (quatLeftMat p).map Complex.ofReal * magicQᴴ =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ su2Left p := by
  rw [magicQ_conj_mul]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [magicQRaw, quatLeftMat, su2Left, Matrix.mul_apply, conjTranspose_apply,
      kroneckerMap_apply, Fin.sum_univ_four] <;>
    ring_nf <;>
    simp [Complex.I_sq] <;>
    ring

private theorem magicQ_mul_quatRightMat_mul_conjTranspose (q : Fin 4 → ℝ) :
    magicQ * (quatRightMat q).map Complex.ofReal * magicQᴴ =
      su2Right q ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [magicQ_conj_mul]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [magicQRaw, quatRightMat, su2Right, Matrix.mul_apply, conjTranspose_apply,
      kroneckerMap_apply, Fin.sum_univ_four] <;>
    ring_nf <;>
    simp [Complex.I_sq] <;>
    ring

/-- Magic-basis intertwining of `SU(2) ⊗ SU(2)` with the quaternion `SO(4)` action:
`Q (quatMat p q) Qᴴ = su2Right q ⊗ su2Left p`. -/
theorem magicQ_mul_quatMat_mul_conjTranspose (p q : Fin 4 → ℝ) :
    magicQ * (quatMat p q).map Complex.ofReal * magicQᴴ = su2Right q ⊗ₖ su2Left p := by
  calc magicQ * (quatMat p q).map Complex.ofReal * magicQᴴ
      = magicQ * ((quatLeftMat p).map Complex.ofReal * (quatRightMat q).map Complex.ofReal) *
          magicQᴴ := by rw [quatMat, ofReal_map_mul]
    _ = (magicQ * (quatLeftMat p).map Complex.ofReal * magicQᴴ) *
          (magicQ * (quatRightMat q).map Complex.ofReal * magicQᴴ) := by
          have hQQ : magicQᴴ * magicQ = 1 := magicQ_conjTranspose_mul
          calc magicQ * ((quatLeftMat p).map Complex.ofReal * (quatRightMat q).map Complex.ofReal) *
                magicQᴴ
              = magicQ * (quatLeftMat p).map Complex.ofReal * (magicQᴴ * magicQ) *
                  (quatRightMat q).map Complex.ofReal * magicQᴴ := by
                    rw [hQQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = _ := by simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ su2Left p) *
          (su2Right q ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
          rw [magicQ_mul_quatLeftMat_mul_conjTranspose, magicQ_mul_quatRightMat_mul_conjTranspose]
    _ = su2Right q ⊗ₖ su2Left p := by
          rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- Pauli-diagonal coefficients `c` associated with a diagonal matrix `diagonal d` in the magic
basis. -/
noncomputable def magicDiagPauliCoeff (d : Fin 4 → ℂ) : Fin 4 → ℂ :=
  ![(d 0 + d 1 + d 2 + d 3) / 4,
    (d 0 + d 1 - d 2 - d 3) / 4,
    (-d 0 + d 1 - d 2 + d 3) / 4,
    (d 0 - d 1 - d 2 + d 3) / 4]

/-- Conjugating any diagonal matrix by the magic basis yields a Pauli-diagonal matrix
`∑ μ, c μ • (σ_μ ⊗ σ_μ)`. -/
theorem magicQ_mul_diagonal_mul_conjTranspose (d : Fin 4 → ℂ) :
    magicQ * Matrix.diagonal d * magicQᴴ =
      ∑ μ : Fin 4, magicDiagPauliCoeff d μ • (pauli2 μ ⊗ₖ pauli2 μ) := by
  rw [magicQ_conj_mul]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [magicQRaw, magicDiagPauliCoeff, pauli2, Matrix.mul_apply, conjTranspose_apply,
      kroneckerMap_apply, Fin.sum_univ_four] <;>
    ring_nf <;>
    simp [Complex.I_sq] <;>
    ring

/-- **Cartan (KAK / Kraus–Cirac) decomposition of every two-qubit unitary `U ∈ U(4)`**:
every `U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ` factors as
`U = (LA ⊗ LB) * (∑ μ : Fin 4, c μ • (σ_μ ⊗ σ_μ)) * (RA ⊗ RB)` with `LA, LB, RA, RB ∈ SU(2)`
and unitary Pauli-diagonal core `D = ∑ μ, c μ • (σ_μ ⊗ σ_μ)`. -/
theorem exists_cartan_decomp {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    ∃ (LA LB RA RB : Matrix (Fin 2) (Fin 2) ℂ) (c : Fin 4 → ℂ),
      LA ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ LA.det = 1 ∧
      LB ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ LB.det = 1 ∧
      RA ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ RA.det = 1 ∧
      RB ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ RB.det = 1 ∧
      (∑ μ : Fin 4, c μ • (pauli2 μ ⊗ₖ pauli2 μ)) ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ ∧
      U = (LA ⊗ₖ LB) * (∑ μ : Fin 4, c μ • (pauli2 μ ⊗ₖ pauli2 μ)) * (RA ⊗ₖ RB) := by
  let M : Matrix (Fin 4) (Fin 4) ℂ := magicQᴴ * U * magicQ
  have hM : M ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
    calc Mᴴ * M = magicQᴴ * (Uᴴ * ((magicQ * magicQᴴ) * (U * magicQ))) := by
            simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
      _ = magicQᴴ * ((Uᴴ * U) * magicQ) := by
            rw [magicQ_mul_conjTranspose, Matrix.one_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hUU, Matrix.one_mul, magicQ_conjTranspose_mul]
  obtain ⟨O₁, O₂, d, hO₁, hO₁_det, hO₂, hO₂_det, hd_norm, hM_eq⟩ :=
    exists_so4_mul_diag_mul_so4_transpose hM
  obtain ⟨p₁, q₁, hp₁, hq₁, hO₁_eq⟩ := exists_quatMat_eq_of_so4 hO₁ hO₁_det
  have hO₂T : (O₂ᵀ)ᵀ * O₂ᵀ = 1 := by
    rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.1 hO₂
  have hO₂T_det : O₂ᵀ.det = 1 := by rw [Matrix.det_transpose, hO₂_det]
  obtain ⟨p₂, q₂, hp₂, hq₂, hO₂T_eq⟩ := exists_quatMat_eq_of_so4 hO₂T hO₂T_det
  let D : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    ∑ μ : Fin 4, magicDiagPauliCoeff d μ • (pauli2 μ ⊗ₖ pauli2 μ)
  have hD_eq : D = magicQ * Matrix.diagonal d * magicQᴴ :=
    (magicQ_mul_diagonal_mul_conjTranspose d).symm
  have hD_unit : D ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
    rw [hD_eq, Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    have hdiag_u : (Matrix.diagonal d)ᴴ * Matrix.diagonal d = 1 := by
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext k
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', hd_norm k, Complex.ofReal_one,
        one_pow]
    calc (magicQ * Matrix.diagonal d * magicQᴴ)ᴴ * (magicQ * Matrix.diagonal d * magicQᴴ)
        = magicQ * ((Matrix.diagonal d)ᴴ *
            ((magicQᴴ * magicQ) * (Matrix.diagonal d * magicQᴴ))) := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
      _ = magicQ * (((Matrix.diagonal d)ᴴ * Matrix.diagonal d) * magicQᴴ) := by
            rw [magicQ_conjTranspose_mul, Matrix.one_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hdiag_u, Matrix.one_mul, magicQ_mul_conjTranspose]
  refine ⟨su2Right q₁, su2Left p₁, su2Right q₂, su2Left p₂, magicDiagPauliCoeff d,
    su2Right_mem_unitary hq₁, su2Right_det hq₁,
    su2Left_mem_unitary hp₁, su2Left_det hp₁,
    su2Right_mem_unitary hq₂, su2Right_det hq₂,
    su2Left_mem_unitary hp₂, su2Left_det hp₂,
    hD_unit, ?_⟩
  have hU_M : U = magicQ * M * magicQᴴ := by
    calc U = (magicQ * magicQᴴ) * U * (magicQ * magicQᴴ) := by
            rw [magicQ_mul_conjTranspose, Matrix.one_mul, Matrix.mul_one]
      _ = magicQ * M * magicQᴴ := by simp only [M, Matrix.mul_assoc]
  rw [hU_M, hM_eq, hO₁_eq, hO₂T_eq,
    ← magicQ_mul_quatMat_mul_conjTranspose p₁ q₁,
    ← magicQ_mul_quatMat_mul_conjTranspose p₂ q₂,
    ← magicQ_mul_diagonal_mul_conjTranspose d]
  have hQQ : magicQᴴ * magicQ = 1 := magicQ_conjTranspose_mul
  calc magicQ * ((quatMat p₁ q₁).map Complex.ofReal * Matrix.diagonal d *
          (quatMat p₂ q₂).map Complex.ofReal) * magicQᴴ
      = magicQ * (quatMat p₁ q₁).map Complex.ofReal * (magicQᴴ * magicQ) *
          Matrix.diagonal d * (magicQᴴ * magicQ) *
          (quatMat p₂ q₂).map Complex.ofReal * magicQᴴ := by
          rw [hQQ, Matrix.mul_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = (magicQ * (quatMat p₁ q₁).map Complex.ofReal * magicQᴴ) *
          (magicQ * Matrix.diagonal d * magicQᴴ) *
          (magicQ * (quatMat p₂ q₂).map Complex.ofReal * magicQᴴ) := by
          simp only [Matrix.mul_assoc]

/-- **Full unconditional Harrow–Nielsen Theorem 5 for every two-qubit unitary `U ∈ U(4)`**
(arXiv:quant-ph/0301108, §V.B, Theorem 5):
for every two-qubit unitary `U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ`, its Choi-state
robustness `R(ρ(U))`, operational global gate robustness `R_g(U)`, and operational separable
gate robustness `R_s(U)` all coincide:
`R(ρ(U)) = R_g(U) = R_s(U)`. -/
theorem twoQubit_robustness_eq {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    stateRob (choiState (krausOp U)) = opGlobalRob (krausOp U) ∧
      opGlobalRob (krausOp U) = opSepRob (krausOp U) := by
  obtain ⟨LA, LB, RA, RB, c, hLA, _, hLB, _, hRA, _, hRB, _, hD, hdecomp⟩ :=
    exists_cartan_decomp hU
  have hmain := pauliDiag2_localUnitary_robustness_eq hLA hLB hRA hRB hD
  rw [← hdecomp] at hmain
  exact ⟨hmain.1.trans hmain.2.1.symm, hmain.2.1.trans hmain.2.2.symm⟩

/-- **Sharp universal upper bound for all two-qubit unitaries**:
every two-qubit unitary `U ∈ U(4)` satisfies `R(ρ(U)) = R_g(U) = R_s(U) ≤ 3`, with the maximum
`3` attained by `SWAP` (`HarrowNielsen.swap2_robustness_eq`). -/
theorem twoQubit_robustness_le_three {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    stateRob (choiState (krausOp U)) ≤ 3 ∧
      opGlobalRob (krausOp U) ≤ 3 ∧
      opSepRob (krausOp U) ≤ 3 := by
  obtain ⟨LA, LB, RA, RB, c, hLA, _, hLB, _, hRA, _, hRB, _, hD, hdecomp⟩ :=
    exists_cartan_decomp hU
  have hmain := pauliDiag2_localUnitary_robustness_eq hLA hLB hRA hRB hD
  rw [← hdecomp] at hmain
  have hsum_sq : ∑ μ : Fin 4, ‖c μ‖ ^ 2 = 1 := by
    have hDD : (∑ μ : Fin 4, c μ • (pauli2 μ ⊗ₖ pauli2 μ))ᴴ *
        (∑ μ : Fin 4, c μ • (pauli2 μ ⊗ₖ pauli2 μ)) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp hD
    have htr1 : (((∑ μ : Fin 4, c μ • (pauli2 μ ⊗ₖ pauli2 μ))ᴴ *
        (∑ μ : Fin 4, c μ • (pauli2 μ ⊗ₖ pauli2 μ))).trace) = 4 := by
      rw [hDD, Matrix.trace_one, Fintype.card_prod, Fintype.card_fin]
      norm_num
    have htr2 : (((∑ μ : Fin 4, c μ • (pauli2 μ ⊗ₖ pauli2 μ))ᴴ *
        (∑ μ : Fin 4, c μ • (pauli2 μ ⊗ₖ pauli2 μ))).trace) =
        4 * ((∑ μ : Fin 4, ‖c μ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.conjTranspose_sum, Matrix.sum_mul, trace_sum]
      have hrow : ∀ μ : Fin 4,
          (((c μ • (pauli2 μ ⊗ₖ pauli2 μ))ᴴ *
            ∑ ν : Fin 4, c ν • (pauli2 ν ⊗ₖ pauli2 ν)).trace) =
          4 * ((‖c μ‖ ^ 2 : ℝ) : ℂ) := by
        intro μ
        rw [Matrix.mul_sum, trace_sum]
        have hterm : ∀ ν : Fin 4,
            ((c μ • (pauli2 μ ⊗ₖ pauli2 μ))ᴴ * (c ν • (pauli2 ν ⊗ₖ pauli2 ν))).trace =
            if μ = ν then 4 * ((‖c μ‖ ^ 2 : ℝ) : ℂ) else 0 := by
          intro ν
          rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_kronecker, Matrix.smul_mul,
            Matrix.mul_smul, ← Matrix.mul_kronecker_mul, trace_smul, trace_smul,
            Matrix.trace_kronecker, pauli2_trace_orth μ ν]
          by_cases h : μ = ν
          · subst h
            simp only [↓reduceIte, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul,
              Complex.star_def, Complex.ofReal_pow]
            calc (starRingEnd ℂ) (c μ) * (c μ * (2 * 2))
                = 4 * ((starRingEnd ℂ) (c μ) * c μ) := by ring
              _ = 4 * ((‖c μ‖ : ℂ) ^ 2) := by rw [Complex.conj_mul']
          · simp [h]
        simp_rw [hterm]
        simp
      simp_rw [hrow, ← Finset.mul_sum, Complex.ofReal_sum]
    have hre := congrArg Complex.re (htr2.symm.trans htr1)
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.re_ofNat] at hre
    linarith
  have hcs : (∑ μ : Fin 4, ‖c μ‖) ^ 2 ≤ 4 := by
    rw [Fin.sum_univ_four] at hsum_sq ⊢
    nlinarith [sq_nonneg (‖c 0‖ - ‖c 1‖), sq_nonneg (‖c 0‖ - ‖c 2‖), sq_nonneg (‖c 0‖ - ‖c 3‖),
      sq_nonneg (‖c 1‖ - ‖c 2‖), sq_nonneg (‖c 1‖ - ‖c 3‖), sq_nonneg (‖c 2‖ - ‖c 3‖)]
  have hle : (∑ μ : Fin 4, ‖c μ‖) ^ 2 - 1 ≤ 3 := by linarith
  exact ⟨hmain.1.le.trans hle, hmain.2.1.le.trans hle, hmain.2.2.le.trans hle⟩

end MagicBasisAndCartan

end HarrowNielsen
