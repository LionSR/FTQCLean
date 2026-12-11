/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Quantum.Code.FourQubitCommuting
import Mathlib.Analysis.InnerProductSpace.JointEigenspace

/-!
# A `((4, 4, 2))` code is spanned by four products of maximally entangled pairs

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 8.2.2, p. 134, states that the five-qubit code is unique up to single-qubit unitaries.
The proof for general codes goes through the classification of the `((4, 4, 2))` codes
(E. M. Rains, *Quantum codes of minimum distance two*, IEEE Trans. Inform. Theory 45 (1999)):
the slices of a `((5, 2, 3))` code at one qubit form such a code. For the cut of the four
qubits into the pairs `{0, 1}` and `{2, 3}`, the projector of a `((4, 4, 2))` code is
`¼ ∑_u σ_u ⊗ T_u`, the sum over the two-qubit Pauli labels, with `T_0 = 1` and `T_u` Hermitian
and pairwise commuting (`Code442.exists_commuting_decomposition`). This file draws the
consequence: a joint eigenbasis `γ_s` of the `T_u` gives `C = span {β_s ⊗ γ_s}` with both
families orthonormal and made of maximally entangled vectors.

## Main definitions

* `Code442.pairProd β γ`: the vector `β ⊗ γ` of four qubits, `β` on qubits `0, 1` and `γ` on
  qubits `2, 3`.
* `Code442.coeffMatrix β`, `Code442.IsMaxEntangled β`: the `2 × 2` matrix of coefficients of a
  two-qubit vector, and the condition `B Bᴴ = ½` that the vector is maximally entangled and of
  norm one.

## Main statements

* `Code442.exists_pairProd_basis_of_decomposition`: from the decomposition to a product basis.
* `Code442.isMaxEntangled_of_span_pairProd`: the factors are maximally entangled and those of
  the first pair are orthogonal.
* `Code442.exists_maxEntangled_span`: the conclusion for a `((4, 4, 2))` code.
-/

open Matrix Module Function

namespace Code442

/-- **The product of two two-qubit vectors**: `β` on the qubits `0, 1` and `γ` on the qubits
`2, 3` of a register of four qubits. -/
def pairProd (β γ : (Fin 2 → F2) → ℂ) : (Fin 4 → F2) → ℂ :=
  fun x => β ![x 0, x 1] * γ ![x 2, x 3]

/-- The `2 × 2` matrix of the coefficients of a two-qubit vector: the entry `(a, c)` is the
coefficient of `|a c⟩`. -/
def coeffMatrix (β : (Fin 2 → F2) → ℂ) : Matrix F2 F2 ℂ :=
  Matrix.of fun a c => β ![a, c]

/-- **A maximally entangled two-qubit vector of norm one**: its matrix of coefficients `B`
satisfies `B Bᴴ = ½`, that is, `√2 B` is unitary; equivalently both one-qubit reduced states
are `½`. -/
def IsMaxEntangled (β : (Fin 2 → F2) → ℂ) : Prop :=
  coeffMatrix β * (coeffMatrix β)ᴴ = (2⁻¹ : ℂ) • (1 : Matrix F2 F2 ℂ)

/-- The splitting of a configuration of four qubits into those of the pairs `{0, 1}` and
`{2, 3}`. -/
private def pairEquiv : (Fin 4 → F2) ≃ (Fin 2 → F2) × (Fin 2 → F2) where
  toFun x := (![x 0, x 1], ![x 2, x 3])
  invFun p := ![p.1 0, p.1 1, p.2 0, p.2 1]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv p := by ext i <;> fin_cases i <;> rfl

/-- A sum over the configurations of four qubits of a function of the two pairs is the double
sum over the configurations of the pairs. -/
private theorem sum_split {M : Type*} [AddCommMonoid M]
    (f : (Fin 2 → F2) → (Fin 2 → F2) → M) :
    ∑ x : Fin 4 → F2, f ![x 0, x 1] ![x 2, x 3] = ∑ p, ∑ r, f p r := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv pairEquiv _ _ fun _ => rfl

/-- The inner product of two products of pairs is the product of the inner products. -/
theorem star_dotProduct_pairProd (β γ β' γ' : (Fin 2 → F2) → ℂ) :
    star (pairProd β γ) ⬝ᵥ pairProd β' γ' = (star β ⬝ᵥ β') * (star γ ⬝ᵥ γ') := by
  simp only [dotProduct, pairProd, Pi.star_apply, star_mul', Finset.sum_mul_sum]
  rw [sum_split (fun p r => star (β p) * star (γ r) * (β' p * γ' r))]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **Joint eigenbasis.** A commuting family of Hermitian matrices on a space of dimension `k`
has an orthonormal basis of common eigenvectors, indexed by `Fin k`. -/
private theorem exists_jointEigenbasis {m ι : Type*} [Fintype m] {k : ℕ}
    (hk : Fintype.card m = k) (T : ι → Matrix m m ℂ) (hTh : ∀ u, (T u).IsHermitian)
    (hTc : ∀ u u', Commute (T u) (T u')) :
    ∃ (γ : Fin k → m → ℂ) (μ : ι → Fin k → ℂ),
      (∀ s t, star (γ s) ⬝ᵥ γ t = if s = t then 1 else 0) ∧
      ∀ u s, T u *ᵥ γ s = μ u s • γ s := by
  classical
  let A : ι → Module.End ℂ (EuclideanSpace ℂ m) := fun u => Matrix.toEuclideanLin (T u)
  have hA : ∀ u, (A u).IsSymmetric := fun u =>
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (hTh u)
  have hC : Pairwise (Commute on A) := fun u u' _ => by
    change Matrix.toEuclideanLin (T u) * Matrix.toEuclideanLin (T u') =
      Matrix.toEuclideanLin (T u') * Matrix.toEuclideanLin (T u)
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← Matrix.toLpLin_mul_same,
      ← Matrix.toLpLin_mul_same, (hTc u u').eq]
  let V : (ι → ℂ) → Submodule ℂ (EuclideanSpace ℂ m) := fun χ =>
    ⨅ u, Module.End.eigenspace (A u) (χ u)
  have hI0 : DirectSum.IsInternal V :=
    LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute hA hC
  have hI : DirectSum.IsInternal fun χ : {χ // V χ ≠ ⊥} => V χ :=
    DirectSum.isInternal_ne_bot_iff.mpr hI0
  have hO : OrthogonalFamily ℂ (fun χ : {χ // V χ ≠ ⊥} => V χ)
      fun χ => (V χ).subtypeₗᵢ :=
    (LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hA).comp Subtype.val_injective
  let _ : Fintype {χ // V χ ≠ ⊥} := hI0.submodule_iSupIndep.fintypeNeBotOfFiniteDimensional
  have hn : finrank ℂ (EuclideanSpace ℂ m) = k := by simp [hk]
  let b := hI.subordinateOrthonormalBasis hn hO
  refine ⟨fun s => (b s : EuclideanSpace ℂ m).ofLp,
    fun u s => (hI.subordinateOrthonormalBasisIndex hn s hO).val u, fun s t => ?_,
    fun u s => ?_⟩
  · have := orthonormal_iff_ite.mp b.orthonormal s t
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at this
    exact this
  · have hm := hI.subordinateOrthonormalBasis_subordinate hn s hO
    have h1 := (Submodule.mem_iInf _).mp hm u
    rw [Module.End.mem_eigenspace_iff] at h1
    have h2 := congrArg WithLp.ofLp h1
    simpa [A] using h2

/-- The action of a projector `¼ ∑_u σ_u ⊗ T_u` on a product of pairs. -/
private theorem projMatrix_mulVec_pairProd (C : QCode (Fin 4 → F2))
    (T : Symp (Fin 2) F2 → Matrix (Fin 2 → F2) (Fin 2 → F2) ℂ)
    (hproj : ∀ x y : Fin 4 → F2, C.projMatrix x y =
      (4⁻¹ : ℂ) * ∑ u : Symp (Fin 2) F2,
        Pauli.sigma u ![x 0, x 1] ![y 0, y 1] * T u ![x 2, x 3] ![y 2, y 3])
    (φ g : (Fin 2 → F2) → ℂ) :
    C.projMatrix *ᵥ pairProd φ g = fun x => (4⁻¹ : ℂ) * ∑ u : Symp (Fin 2) F2,
      (Pauli.sigma u *ᵥ φ) ![x 0, x 1] * (T u *ᵥ g) ![x 2, x 3] := by
  funext x
  simp only [mulVec, dotProduct, hproj, pairProd]
  rw [sum_split (fun p r => (4⁻¹ * ∑ u, Pauli.sigma u ![x 0, x 1] p * T u ![x 2, x 3] r) *
    (φ p * g r))]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

/-- A configuration of two qubits is the vector of its two entries. -/
private theorem vec_two_eta (p : Fin 2 → F2) : ![p 0, p 1] = p := by
  funext i; fin_cases i <;> rfl

/-- The coefficient of a product of pairs at the configuration made of `p` and `r`. -/
private theorem pairProd_symm_apply (a g : (Fin 2 → F2) → ℂ) (p r : Fin 2 → F2) :
    pairProd a g (pairEquiv.symm (p, r)) = a p * g r := by
  change a ![p 0, p 1] * g ![r 0, r 1] = a p * g r
  rw [vec_two_eta, vec_two_eta]

/-- A product of pairs determines its first factor when the second one is nonzero. -/
private theorem pairProd_left_cancel {a b g : (Fin 2 → F2) → ℂ} (hg : g ≠ 0)
    (h : pairProd a g = pairProd b g) : a = b := by
  obtain ⟨r, hr⟩ := Function.ne_iff.mp hg
  funext p
  have := congrFun h (pairEquiv.symm (p, r))
  rw [pairProd_symm_apply, pairProd_symm_apply] at this
  exact mul_right_cancel₀ hr this

/-- A nonzero vector has a multiple of norm one. -/
private theorem exists_smul_star_dotProduct_eq_one {n : Type*} [Fintype n] {v : n → ℂ}
    (hv : v ≠ 0) :
    ∃ c : ℂ, star (c • v) ⬝ᵥ (c • v) = 1 := by
  set w : EuclideanSpace ℂ n := WithLp.toLp 2 v
  have hw : ‖w‖ ≠ 0 := by
    rw [norm_ne_zero_iff]; exact fun h => hv (congrArg WithLp.ofLp h)
  have hn : star v ⬝ᵥ v = ((‖w‖ : ℂ)) ^ 2 := by
    have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) w
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at this
    exact this
  refine ⟨((‖w‖ : ℂ))⁻¹, ?_⟩
  rw [star_smul, smul_dotProduct, dotProduct_smul, hn, smul_eq_mul, smul_eq_mul]
  have : star ((‖w‖ : ℂ))⁻¹ = ((‖w‖ : ℂ))⁻¹ := by simp
  rw [this]
  field_simp

/-- A matrix acting as an idempotent with a one-dimensional range fixes a vector of norm one. -/
private theorem exists_unit_of_finrank_range_eq_one {n : Type*} [Fintype n]
    {M : Matrix n n ℂ} (hM : IsIdempotentElem M.mulVecLin)
    (h1 : finrank ℂ (LinearMap.range M.mulVecLin) = 1) :
    ∃ b : n → ℂ, star b ⬝ᵥ b = 1 ∧ M *ᵥ b = b := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun h : LinearMap.range M.mulVecLin = ⊥ => by
      rw [h, finrank_bot] at h1; exact zero_ne_one h1)
  obtain ⟨c, hcv⟩ := exists_smul_star_dotProduct_eq_one hv0
  have hb : c • v ∈ LinearMap.range M.mulVecLin := Submodule.smul_mem _ c hv
  refine ⟨c • v, hcv, ?_⟩
  obtain ⟨y, hy⟩ := hb
  rw [← hy]
  exact congrArg (fun f => f y) hM

/-- The trace of a two-qubit Pauli matrix: `4` for the identity, `0` otherwise. -/
private theorem trace_sigma (u : Symp (Fin 2) F2) :
    (Pauli.sigma u).trace = if 0 = u then 4 else 0 := by
  rw [← Matrix.one_mul (Pauli.sigma u), ← Pauli.sigma_zero, Pauli.trace_sigma_mul_sigma]
  norm_num

/-- A subspace whose projector is `¼ ∑_u σ_u ⊗ T_u` with `T_0 = 1` has dimension `4`: the
trace of the projector is `4`. -/
private theorem trace_projMatrix_of_decomposition (C : QCode (Fin 4 → F2))
    (T : Symp (Fin 2) F2 → Matrix (Fin 2 → F2) (Fin 2 → F2) ℂ) (hT0 : T 0 = 1)
    (hproj : ∀ x y : Fin 4 → F2, C.projMatrix x y =
      (4⁻¹ : ℂ) * ∑ u : Symp (Fin 2) F2,
        Pauli.sigma u ![x 0, x 1] ![y 0, y 1] * T u ![x 2, x 3] ![y 2, y 3]) :
    C.projMatrix.trace = 4 := by
  simp only [Matrix.trace, diag, hproj]
  rw [sum_split (fun p r => 4⁻¹ * ∑ u, Pauli.sigma u p p * T u r r)]
  calc _ = 4⁻¹ * ∑ u, (Pauli.sigma u).trace * (T u).trace := by
          simp only [Matrix.trace, diag, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
    _ = 4 := by
          simp only [trace_sigma, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
            ite_true, hT0, trace_one]
          norm_num


/-- **From a commuting decomposition to a product basis.** A subspace of four qubits whose
projector is `¼ ∑_u σ_u ⊗ T_u` with `T_0 = 1` and `T_u` Hermitian and pairwise commuting is
spanned by four products `β_s ⊗ γ_s`, with `(γ_s)` an orthonormal basis of the second pair (a
joint eigenbasis of the `T_u`) and `β_s` of norm one. -/
theorem exists_pairProd_basis_of_decomposition (C : QCode (Fin 4 → F2))
    (T : Symp (Fin 2) F2 → Matrix (Fin 2 → F2) (Fin 2 → F2) ℂ) (hT0 : T 0 = 1)
    (hTh : ∀ u, (T u).IsHermitian) (hTc : ∀ u u', Commute (T u) (T u'))
    (hproj : ∀ x y : Fin 4 → F2, C.projMatrix x y =
      (4⁻¹ : ℂ) * ∑ u : Symp (Fin 2) F2,
        Pauli.sigma u ![x 0, x 1] ![y 0, y 1] * T u ![x 2, x 3] ![y 2, y 3]) :
    ∃ β γ : Fin 4 → (Fin 2 → F2) → ℂ,
      (∀ s, star (β s) ⬝ᵥ β s = 1) ∧
      (∀ s t, star (γ s) ⬝ᵥ γ t = if s = t then 1 else 0) ∧
      C = Submodule.span ℂ (Set.range fun s => pairProd (β s) (γ s)) := by
  obtain ⟨γ, μ, hγ, hμ⟩ := exists_jointEigenbasis (k := 4) (by simp) T hTh hTc
  have hγ0 : ∀ s, γ s ≠ 0 := fun s h => by simpa [h] using hγ s s
  have hμ0 : ∀ s, μ 0 s = 1 := fun s => by
    have h := congrArg (star (γ s) ⬝ᵥ ·) (hμ 0 s)
    simp only [hT0, one_mulVec, dotProduct_smul, hγ s s, ite_true, smul_eq_mul, mul_one] at h
    exact h.symm
  set B : Fin 4 → Matrix (Fin 2 → F2) (Fin 2 → F2) ℂ :=
    fun s => ∑ u, (4⁻¹ * μ u s) • Pauli.sigma u with hBdef
  have hB : ∀ s φ, C.projMatrix *ᵥ pairProd φ (γ s) = pairProd (B s *ᵥ φ) (γ s) := by
    intro s φ
    rw [projMatrix_mulVec_pairProd C T hproj]
    funext x
    simp only [hμ, pairProd, hBdef, sum_mulVec, smul_mulVec, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hBi : ∀ s, IsIdempotentElem (B s).mulVecLin := fun s => by
    refine LinearMap.ext fun φ => pairProd_left_cancel (hγ0 s) ?_
    simp only [mul_apply_eq_comp, mulVecLin_apply]
    rw [← hB, ← hB, mulVec_mulVec, C.projMatrix_mul_self]
  have htr : ∀ s, (B s).trace = 1 := fun s => by
    simp only [hBdef, trace_sum, trace_smul, trace_sigma, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, hμ0]
    norm_num
  have hrank : ∀ s, finrank ℂ (LinearMap.range (B s).mulVecLin) = 1 := fun s => by
    have := (LinearMap.IsIdempotentElem.isProj_range _ (hBi s)).trace
    rw [Matrix.trace_mulVecLin_eq, htr] at this
    exact_mod_cast this.symm
  choose b hb1 hbB using fun s => exists_unit_of_finrank_range_eq_one (hBi s) (hrank s)
  refine ⟨b, γ, hb1, hγ, ?_⟩
  have hle : Submodule.span ℂ (Set.range fun s => pairProd (b s) (γ s)) ≤ C := by
    rw [Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    have := C.projMatrix_mulVec_mem (pairProd (b s) (γ s))
    rwa [hB, hbB] at this
  have hli : LinearIndependent ℂ fun s => pairProd (b s) (γ s) := by
    refine linearIndependent_iff'.2 fun t g hg i hi => ?_
    have := congrArg (star (pairProd (b i) (γ i)) ⬝ᵥ ·) hg
    simpa [dotProduct_sum, dotProduct_smul, star_dotProduct_pairProd, hγ, hb1, hi] using this
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [finrank_span_eq_card hli, Fintype.card_fin]
  have htrC := C.trace_projMatrix
  have h4 := trace_projMatrix_of_decomposition C T hT0 hproj
  rw [h4] at htrC
  exact_mod_cast htrC

-- SKEL unit=g08.code442_product size=M route=purity at qubits `0, 1, 2, 3` on the product basis
/-- **The factors of a product basis of a `((4, 4, 2))` code.** If such a code is spanned by
`β_s ⊗ γ_s` with `β_s` of norm one and `(γ_s)` orthonormal, then every `β_s` and every `γ_s` is
maximally entangled and the `β_s` are pairwise orthogonal. -/
theorem isMaxEntangled_of_span_pairProd (C : QCode (Fin 4 → F2))
    (h : QCode.HasParams (X := fun _ : Fin 4 => F2) C 4 2)
    (β γ : Fin 4 → (Fin 2 → F2) → ℂ) (hβ : ∀ s, star (β s) ⬝ᵥ β s = 1)
    (hγ : ∀ s t, star (γ s) ⬝ᵥ γ t = if s = t then 1 else 0)
    (hC : C = Submodule.span ℂ (Set.range fun s => pairProd (β s) (γ s))) :
    (∀ s, IsMaxEntangled (β s)) ∧ (∀ s, IsMaxEntangled (γ s)) ∧
      ∀ s t, s ≠ t → star (β s) ⬝ᵥ β t = 0 := by
  sorry

/-- **A `((4, 4, 2))` code is spanned by four products of maximally entangled pairs** (Rains
1999): `C = span {β_s ⊗ γ_s}` with `(β_s)` and `(γ_s)` orthonormal families of maximally
entangled vectors of the pairs `{0, 1}` and `{2, 3}`. -/
theorem exists_maxEntangled_span (C : QCode (Fin 4 → F2))
    (h : QCode.HasParams (X := fun _ : Fin 4 => F2) C 4 2) :
    ∃ β γ : Fin 4 → (Fin 2 → F2) → ℂ,
      (∀ s, IsMaxEntangled (β s)) ∧ (∀ s, IsMaxEntangled (γ s)) ∧
      (∀ s t, s ≠ t → star (β s) ⬝ᵥ β t = 0) ∧ (∀ s t, s ≠ t → star (γ s) ⬝ᵥ γ t = 0) ∧
      C = Submodule.span ℂ (Set.range fun s => pairProd (β s) (γ s)) := by
  obtain ⟨T, hT0, hTh, hTc, hproj⟩ := exists_commuting_decomposition C h
  obtain ⟨β, γ, hβ, hγ, hC⟩ := exists_pairProd_basis_of_decomposition C T hT0 hTh hTc hproj
  obtain ⟨h1, h2, h3⟩ := isMaxEntangled_of_span_pairProd C h β γ hβ hγ hC
  exact ⟨β, γ, h1, h2, h3, fun s t hst => by simp [hγ s t, hst], hC⟩

end Code442
