/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Small
import FTQCLean.Quantum.Code.LinearProgramming
import FTQCLean.Quantum.Code.QuditLinearProgramming
import FTQCLean.Stabilizer.Hilbert.AncillaMeasurement
import Mathlib.Analysis.Matrix.Order

/-!
# An impure non-degenerate code, and the shadow inequalities for qudit codes

Two leftovers of Gottesman's Section 7.4 about general (non-stabilizer) quantum codes.

## An impure non-degenerate code

Gottesman, after Definition 7.3 (p. 118): "for stabilizer codes, pure is the same as
non-degenerate. However, for more general codes, the property of being pure is more stringent
than the property of being non-degenerate. In other words, a code can be impure without being
degenerate". The library proves both implications that hold in general
(`StabCode.isPure_codeSpace_iff_not_isDegenerateFor`, `QCode.not_isDegenerateFor_of_isPure`).
Here is an explicit code showing that the remaining implication fails.

**The code.** On the eight qubits `Fin 7 ⊕ Unit` (the seven qubits of the Steane code and one
extra qubit `anc`) let `P₀ = X₀ Z₁` and

  `C = { 2 |φ⟩ ⊗ |0⟩ + P₀ |φ⟩ ⊗ |1⟩ : |φ⟩ ∈ Steane code }`,

a two-dimensional code: the Steane code tensored with the extra qubit, restricted to the
non-stabilizer state `(2 |0⟩ + |1⟩)/√5` of a second logical qubit whose logical `Z` is the
single-qubit `Z_anc`. The syndrome of `P₀` is not the syndrome of any single-qubit error.

* **Distance 3** (`ImpureCode.distGE_three`). For a Pauli `E = A ⊗ Q` of weight at most two
  (`A` on the Steane qubits, `Q` on `anc`), `⟨ψ'|E|ψ⟩` is a combination of `⟨φ'|A|φ⟩`,
  `⟨φ'|A P₀|φ⟩`, `⟨φ'|P₀⁻¹ A|φ⟩` and `⟨φ'|P₀⁻¹ A P₀|φ⟩`; for `A ≠ 1` these vanish because the
  operators are outside the normalizer of the Steane code (its distance is `3`, its stabilizer
  has weight `≥ 4`, and `A P₀` has a nonzero syndrome when `wt A ≤ 1`).
* **Impure** (`ImpureCode.not_isPure`): `Z_anc` has weight one and acts on `C` as `3/5` times
  the identity, a fractional error-detection constant: `Π Z_anc Π = (3/5) Π ≠ 0`.
* **Non-degenerate** (`ImpureCode.not_isDegenerateFor_one`): an error of weight at most one is
  `A ⊗ 1 + 1 ⊗ M` with `A` of weight at most one on the Steane qubits; if it annihilates `C`,
  the `P₀`-syndrome component forces `M` diagonal and `A` scalar on the Steane code, hence
  scalar (the Steane code is non-degenerate), and then the error is zero.
* Consequently `C` is **not a stabilizer code** (`ImpureCode.not_isStabilizerCode`).

## The shadow inequalities for qudit codes

For qubits, the shadow enumerator of Definition 7.4 uses the spin flip
`Π ↦ Y^{⊗n} Π^* Y^{⊗n}`. On one qubit the spin flip is the *reduction map*
`R(X) = tr(X) 1 - X`, and this is the form that generalizes to registers of any dimension `d`
(Rains). On `n` registers we use `R^{⊗n}`, and define the qudit shadow coefficients

  `Sh_j = K⁻¹ ∑_{wt v = j} tr (P_v Π P_v† R^{⊗n}(Π))`.

* **Positivity** (Rains). `R(X) = tr₁ [(1 - SWAP) (X ⊗ 1)]`, and `1 - SWAP` is twice the
  projector onto the antisymmetric subspace. Hence for positive semidefinite `A, B`,
  `tr (A R^{⊗n}(B)) = tr (W (B ⊗ A))` with `W = (1 - SWAP)^{⊗n}` positive semidefinite, so it
  is nonnegative, although `R^{⊗n}` is not a positive map for `d > 2`. In particular
  `Sh_j ≥ 0`: **the qudit shadow inequalities**.
* **The shadow identity.** `R` is diagonal in the Pauli basis: `R(P) = (d - 1) P` for `P = 1`
  and `R(P) = -P` for the other single-qudit Paulis, so
  `R^{⊗n}(P_u) = (-1)^{wt u} (d - 1)^{n - wt u} P_u`. With the qudit twirl identity this gives

    `dⁿ Sh_j = K ∑_{i ≤ n} (-1)^i (d - 1)^{n - i} K_j(i) A_i`,

  with the Krawtchouk polynomials of the alphabet of `d²` letters; for `d = 2` it is the qubit
  identity `QCode.shadow_macWilliams`. As a linear constraint on the weight distribution it
  joins the qudit linear program of `FTQCLean.Quantum.Code.QuditLinearProgramming`
  (`QCode.quditShadow_lp`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 7.4: the remarks that the bounds generalize to qudits (before Section 7.4.1 and after
Theorem 7.8), Definition 7.3 and the paragraph after it (p. 118), Definition 7.4 and
Theorem 7.9 (p. 121); E. M. Rains, *Quantum shadow enumerators*, IEEE Trans. Inform. Theory 45
(1999); E. M. Rains, *Polynomial invariants of quantum codes*, IEEE Trans. Inform. Theory 46
(2000).

## Main definitions

* `AncillaMeas.branchEquiv`: configurations of `ι ⊕ Unit` as pairs.
* `ImpureCode.P0`, `ImpureCode.enc`, `ImpureCode.code`: the impure non-degenerate code.
* `QuditShadow.swapMatrix`, `QuditShadow.antisym`: `SWAP` and `1 - SWAP` on two copies of a
  register.
* `QuditShadow.kernel`: `W = (1 - SWAP)^{⊗n}` on two copies of `n` registers.
* `QuditShadow.reduction`: the reduction map `R^{⊗n}`.
* `QCode.quditShadowCoeff Q j`: `Sh_j`.

## Main statements

* `AncillaMeas.star_branch_dotProduct_branch`, `AncillaMeas.toMatrix_tensor_mulVec_branch`.
* `StabCode.star_dotProduct_toMatrix_mulVec_eq_zero`: operators outside the normalizer map the
  code space to an orthogonal subspace.
* `ImpureCode.impure_nondegenerate`: **an impure non-degenerate `((8, 2, 3))` code**
  (`ImpureCode.finrank_code`, `ImpureCode.distGE_three`, `ImpureCode.not_isPure`,
  `ImpureCode.not_isDegenerateFor_one`).
* `ImpureCode.not_isStabilizerCode`.
* `QuditShadow.posSemidef_kernel`: `W` is positive semidefinite.
* `QuditShadow.trace_mul_reduction_nonneg`: `tr (A R^{⊗n}(B)) ≥ 0` for positive semidefinite
  `A, B` (Rains's shadow inequality).
* `QuditShadow.reduction_sigma`: `R^{⊗n}(P_u) = (-1)^{wt u} (d - 1)^{n - wt u} P_u`.
* `QCode.quditShadowCoeff_nonneg`: **the qudit shadow inequalities** `Sh_j ≥ 0`.
* `QCode.quditShadow_macWilliams`: **the qudit shadow identity**.
* `QCode.quditShadow_lp`: `∑_i (-1)^i (d - 1)^{n - i} K_j(i) A_i ≥ 0` for every nonzero code.
-/

section ImpureNondegenerateCode

open Matrix Module Pauli

namespace AncillaMeas

/-! ### Branches -/

section Branch

variable {ι : Type*}

/-- A configuration of `ι ⊕ Unit` is a configuration of `ι` and a value of the ancilla. -/
def branchEquiv (ι : Type*) : (ι → F2) × F2 ≃ (ι ⊕ Unit → F2) where
  toFun p := Sum.elim p.1 fun _ => p.2
  invFun s := (s ∘ Sum.inl, s (Sum.inr ()))
  left_inv _ := rfl
  right_inv s := by
    funext k
    cases k with
    | inl i => rfl
    | inr u => cases u; rfl

@[simp] theorem branchEquiv_comp_inl (x : ι → F2) (b : F2) :
    branchEquiv ι (x, b) ∘ Sum.inl = x :=
  rfl

@[simp] theorem branchEquiv_anc (x : ι → F2) (b : F2) : branchEquiv ι (x, b) anc = b :=
  rfl

private theorem univ_F2 : (Finset.univ : Finset F2) = {0, 1} := by decide

theorem branch_eq_zero_iff {v₀ v₁ : (ι → F2) → ℂ} : branch v₀ v₁ = 0 ↔ v₀ = 0 ∧ v₁ = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have := congrArg (ancBranch 0) h
      rw [ancBranch_branch_zero] at this
      rw [this]; rfl
    · have := congrArg (ancBranch 1) h
      rw [ancBranch_branch_one] at this
      rw [this]; rfl
  · rintro ⟨rfl, rfl⟩
    ext s
    simp [branch]

variable [Fintype ι] [DecidableEq ι]

/-- `⟨branch w₀ w₁, branch v₀ v₁⟩ = ⟨w₀, v₀⟩ + ⟨w₁, v₁⟩`. -/
theorem star_branch_dotProduct_branch (w₀ w₁ v₀ v₁ : (ι → F2) → ℂ) :
    star (branch w₀ w₁) ⬝ᵥ branch v₀ v₁ = star w₀ ⬝ᵥ v₀ + star w₁ ⬝ᵥ v₁ := by
  rw [dotProduct, ← Fintype.sum_equiv (branchEquiv ι)
    (fun p => star (branch w₀ w₁) (branchEquiv ι p) * branch v₀ v₁ (branchEquiv ι p)) _
    fun _ => rfl, Fintype.sum_prod_type]
  simp only [dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [univ_F2, Finset.sum_pair (by decide)]
  simp [branch]

/-- A matrix whose entries factor over the data and the ancilla acts on branches through the
`2 × 2` matrix of its ancilla factor. -/
theorem mulVec_branch_of_apply {F : Matrix (ι ⊕ Unit → F2) (ι ⊕ Unit → F2) ℂ}
    (A : Matrix (ι → F2) (ι → F2) ℂ) (N : Matrix F2 F2 ℂ)
    (hF : ∀ t s, F t s = A (t ∘ Sum.inl) (s ∘ Sum.inl) * N (t anc) (s anc))
    (v₀ v₁ : (ι → F2) → ℂ) :
    F *ᵥ branch v₀ v₁ = branch (N 0 0 • (A *ᵥ v₀) + N 0 1 • (A *ᵥ v₁))
      (N 1 0 • (A *ᵥ v₀) + N 1 1 • (A *ᵥ v₁)) := by
  ext t
  rw [mulVec, dotProduct, ← Fintype.sum_equiv (branchEquiv ι)
    (fun p => F t (branchEquiv ι p) * branch v₀ v₁ (branchEquiv ι p)) _ fun _ => rfl,
    Fintype.sum_prod_type, Finset.sum_comm, univ_F2, Finset.sum_pair (by decide)]
  simp only [hF, branchEquiv_comp_inl, branchEquiv_anc, branch, show (1 : F2) ≠ 0 by decide,
    ↓reduceIte]
  rcases F2.eq_zero_or_eq_one (t anc) with ht | ht
  · simp only [ht, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
      Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  · simp only [ht, show (1 : F2) ≠ 0 by decide, ↓reduceIte, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, mulVec, dotProduct, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

/-- **A Pauli operator `A ⊗ Q` on branches**: with `N_{b b'} = ⟨b|Q|b'⟩`,
`(A ⊗ Q) (|0⟩ v₀ + |1⟩ v₁) = |0⟩ (N₀₀ A v₀ + N₀₁ A v₁) + |1⟩ (N₁₀ A v₀ + N₁₁ A v₁)`. -/
theorem toMatrix_tensor_mulVec_branch (A : Pauli ι) (Q : Pauli Unit) (v₀ v₁ : (ι → F2) → ℂ) :
    toMatrix (GenPauli.tensor (A, Q)) *ᵥ branch v₀ v₁ =
      branch (toMatrix Q (fun _ => 0) (fun _ => 0) • (toMatrix A *ᵥ v₀) +
          toMatrix Q (fun _ => 0) (fun _ => 1) • (toMatrix A *ᵥ v₁))
        (toMatrix Q (fun _ => 1) (fun _ => 0) • (toMatrix A *ᵥ v₀) +
          toMatrix Q (fun _ => 1) (fun _ => 1) • (toMatrix A *ᵥ v₁)) := by
  refine mulVec_branch_of_apply (toMatrix A)
    (of fun b b' => toMatrix Q (fun _ => b) (fun _ => b')) (fun t s => ?_) v₀ v₁
  rw [toMatrix, GenPauli.toMatrix_tensor, reindex_apply, submatrix_apply, Equiv.symm_symm,
    kroneckerMap_apply]
  have ht : t ∘ Sum.inr = fun _ : Unit => t anc := funext fun u => by cases u; rfl
  have hs : s ∘ Sum.inr = fun _ : Unit => s anc := funext fun u => by cases u; rfl
  change toMatrix A (t ∘ Sum.inl) (s ∘ Sum.inl) * toMatrix Q (t ∘ Sum.inr) (s ∘ Sum.inr) = _
  rw [ht, hs]
  rfl

end Branch

end AncillaMeas

/-! ### Orthogonality in stabilizer codes -/

namespace StabCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An operator outside the normalizer maps the code space to an orthogonal subspace
(Gottesman, proof of Theorem 3.4). -/
theorem star_dotProduct_toMatrix_mulVec_eq_zero {T : StabCode ι} {F : Pauli ι}
    (hF : F ∉ T.normalizer) {ψ φ : (ι → F2) → ℂ} (hψ : ψ ∈ T.codeSpace)
    (hφ : φ ∈ T.codeSpace) : star ψ ⬝ᵥ (toMatrix F *ᵥ φ) = 0 := by
  obtain ⟨M, hM⟩ := T.exists_isBasis
  refine Pauli.star_dotProduct_eq_zero_of_mem_syndromeSpace hM.isGeneratedBy.isHermitian
    (Ne.symm (mt hM.isGeneratedBy.syndrome_eq_zero_iff.1 hF))
    (hM.isGeneratedBy.syndromeSpace_zero.symm ▸ hψ) ?_
  rw [hM.isGeneratedBy.syndromeSpace_syndrome, codeSpace_conj]
  exact Submodule.mem_map_of_mem hφ

end StabCode

namespace ImpureCode

open AncillaMeas

/-! ### The Steane code and the Pauli `P₀ = X₀ Z₁` -/

/-- `P₀ = X₀ Z₁` on the Steane qubits. -/
def P0 : Pauli (Fin 7) := ⟨Pi.single 0 1, Pi.single 1 1, 0⟩

/-- Normalizer membership for the Steane code is the vanishing of both Hamming syndromes. -/
theorem mem_normalizer_steane_iff {F : Pauli (Fin 7)} :
    F ∈ Steane713.code.normalizer ↔
      Hamming743.checkMatrix *ᵥ F.x = 0 ∧ Hamming743.checkMatrix *ᵥ F.z = 0 := by
  rw [Steane713.code, CSSCode.mem_normalizer_toStabCode]
  simp [Steane713.css, Hamming743.code, LinearCode.mem_ofCheck]

/-- A vector of weight at most one is supported on one site. -/
theorem exists_single_of_weight_le_one {v : Symp (Fin 7) F2} (h : Symp.weight v ≤ 1) :
    ∃ k a b, Symp.x v = Pi.single k a ∧ Symp.z v = Pi.single k b := by
  obtain ⟨k, hk⟩ := Finset.card_le_one_iff_subset_singleton.1 h
  refine ⟨k, v (Sum.inl k), v (Sum.inr k), funext fun j => ?_, funext fun j => ?_⟩ <;>
  · by_cases hj : j = k
    · subst hj; simp
    · have hj' : j ∉ Symp.support v := fun hm => hj (Finset.mem_singleton.1 (hk hm))
      rw [Symp.notMem_support] at hj'
      simp [hj, hj'.1, hj'.2]

/-- **No error of weight at most one has the syndrome of `P₀`**: the operators `F P₀` and
`P₀⁻¹ F` are outside the normalizer of the Steane code for `wt F ≤ 1`. -/
theorem mul_P0_notMem_normalizer {F : Pauli (Fin 7)} (hF : F.weight ≤ 1) :
    F * P0 ∉ Steane713.code.normalizer ∧ P0⁻¹ * F ∉ Steane713.code.normalizer := by
  obtain ⟨k, a, b, hx, hz⟩ := exists_single_of_weight_le_one hF
  have hx' : F.x = Pi.single k a := hx
  have hz' : F.z = Pi.single k b := hz
  have key : ∀ k : Fin 7, ∀ a b : F2,
      ¬ (Hamming743.checkMatrix *ᵥ (Pi.single k a + Pi.single 0 1) = 0 ∧
        Hamming743.checkMatrix *ᵥ (Pi.single k b + Pi.single 1 1) = 0) := by decide
  have key' : ∀ k : Fin 7, ∀ a b : F2,
      ¬ (Hamming743.checkMatrix *ᵥ (Pi.single k a + -Pi.single 0 1) = 0 ∧
        Hamming743.checkMatrix *ᵥ (Pi.single k b + -Pi.single 1 1) = 0) := by decide
  rw [mem_normalizer_steane_iff, mem_normalizer_steane_iff]
  refine ⟨fun h => key k a b ?_, fun h => key' k a b ?_⟩
  · simpa [GenPauli.mul_x, GenPauli.mul_z, hx', hz', P0] using h
  · simpa [GenPauli.mul_x, GenPauli.mul_z, GenPauli.inv_x, GenPauli.inv_z, hx', hz', P0,
      add_comm] using h

/-- A Pauli operator of weight at most two on the Steane qubits is either a phase or outside the
normalizer. -/
theorem notMem_normalizer_of_weight_le_two {F : Pauli (Fin 7)} (hw : F.weight ≤ 2)
    (h0 : F.toSymp ≠ 0) : F ∉ Steane713.code.normalizer := by
  intro hF
  obtain ⟨Q, hQ, hQF⟩ := Steane713.distGE_code F hF (by omega)
  by_cases hQ1 : Q = 1
  · subst hQ1
    exact h0 (by rw [← hQF]; simp)
  · have h4 := Steane713.four_le_weight_of_mem hQ hQ1
    have hw' : Q.weight = F.weight := by rw [GenPauli.weight_def, GenPauli.weight_def, hQF]
    omega

theorem P0_notMem_normalizer : P0 ∉ Steane713.code.normalizer := by
  simpa using (mul_P0_notMem_normalizer (F := 1) (by simp)).1

/-! ### The code -/

/-- The encoding `φ ↦ 2 |φ⟩ ⊗ |0⟩ + P₀ |φ⟩ ⊗ |1⟩`. -/
noncomputable def enc : ((Fin 7 → F2) → ℂ) →ₗ[ℂ] ((Fin 7 ⊕ Unit → F2) → ℂ) where
  toFun φ := branch ((2 : ℂ) • φ) (toMatrix P0 *ᵥ φ)
  map_add' φ ψ := by rw [branch_add, smul_add, Matrix.mulVec_add]
  map_smul' c φ := by
    rw [branch_smul, smul_comm, Matrix.mulVec_smul]
    rfl

/-- **The impure non-degenerate code**: `{2 |φ⟩ ⊗ |0⟩ + P₀ |φ⟩ ⊗ |1⟩ : |φ⟩ ∈ Steane code}`. -/
noncomputable def code : QCode (Fin 7 ⊕ Unit → F2) :=
  Steane713.code.codeSpace.map enc

theorem enc_apply (φ : (Fin 7 → F2) → ℂ) :
    enc φ = branch ((2 : ℂ) • φ) (toMatrix P0 *ᵥ φ) := rfl

theorem star_toMatrix_mulVec_dotProduct_toMatrix_mulVec (Q : Pauli (Fin 7))
    (φ' φ : (Fin 7 → F2) → ℂ) :
    star (toMatrix Q *ᵥ φ') ⬝ᵥ (toMatrix Q *ᵥ φ) = star φ' ⬝ᵥ φ := by
  rw [star_mulVec_dotProduct_mulVec, conjTranspose_toMatrix, ← map_mul, inv_mul_cancel, map_one,
    one_mulVec]

theorem star_toMatrix_mulVec_dotProduct (Q : Pauli (Fin 7)) (φ' ψ : (Fin 7 → F2) → ℂ) :
    star (toMatrix Q *ᵥ φ') ⬝ᵥ ψ = star φ' ⬝ᵥ (toMatrix Q⁻¹ *ᵥ ψ) := by
  rw [star_mulVec, dotProduct_mulVec, ← conjTranspose_toMatrix, vecMul_conjTranspose, star_star]

/-- `⟨enc φ', enc φ⟩ = 5 ⟨φ', φ⟩`. -/
theorem star_enc_dotProduct_enc (φ' φ : (Fin 7 → F2) → ℂ) :
    star (enc φ') ⬝ᵥ enc φ = 5 * (star φ' ⬝ᵥ φ) := by
  rw [enc_apply, enc_apply, star_branch_dotProduct_branch,
    star_toMatrix_mulVec_dotProduct_toMatrix_mulVec, star_smul, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul, Complex.star_def, map_ofNat]
  ring

theorem enc_injective : Function.Injective enc := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro φ h
  have h5 := star_enc_dotProduct_enc φ φ
  rw [h, star_zero, zero_dotProduct] at h5
  have : star φ ⬝ᵥ φ = 0 := by
    have := h5.symm
    simpa using this
  exact star_dotProduct_self_eq_zero.1 this

/-- `C` encodes one qubit: it is two-dimensional. -/
theorem finrank_code : finrank ℂ code = 2 := by
  rw [code, ← (Submodule.equivMapOfInjective enc enc_injective _).finrank_eq,
    Steane713.code.finrank_codeSpace, Steane713.numLogical_code, pow_one]

theorem mem_code {ψ : (Fin 7 ⊕ Unit → F2) → ℂ} :
    ψ ∈ code ↔ ∃ φ ∈ Steane713.code.codeSpace, enc φ = ψ :=
  Submodule.mem_map

/-! ### Distance three -/

/-- The inner products of encoded states under a Pauli `A ⊗ Q`, with `q_{b b'} = ⟨b|Q|b'⟩`. -/
theorem star_enc_dotProduct_tensor_mulVec_enc (A : Pauli (Fin 7)) (Q : Pauli Unit)
    (φ' φ : (Fin 7 → F2) → ℂ) :
    star (enc φ') ⬝ᵥ (toMatrix (GenPauli.tensor (A, Q)) *ᵥ enc φ) =
      4 * toMatrix Q (fun _ => 0) (fun _ => 0) * (star φ' ⬝ᵥ (toMatrix A *ᵥ φ)) +
        2 * toMatrix Q (fun _ => 0) (fun _ => 1) * (star φ' ⬝ᵥ (toMatrix (A * P0) *ᵥ φ)) +
        2 * toMatrix Q (fun _ => 1) (fun _ => 0) * (star φ' ⬝ᵥ (toMatrix (P0⁻¹ * A) *ᵥ φ)) +
        toMatrix Q (fun _ => 1) (fun _ => 1) * (star φ' ⬝ᵥ (toMatrix (P0⁻¹ * A * P0) *ᵥ φ)) := by
  rw [enc_apply, enc_apply, toMatrix_tensor_mulVec_branch, star_branch_dotProduct_branch,
    star_toMatrix_mulVec_dotProduct]
  simp only [map_mul, ← mulVec_mulVec, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul,
    star_smul, smul_dotProduct, smul_eq_mul, Complex.star_def, map_ofNat]
  ring

/-- The off-diagonal entries of a Pauli on one qubit without `X` part vanish. -/
theorem toMatrix_offDiag_eq_zero {Q : Pauli Unit} (hQ : Q.x = 0) :
    toMatrix Q (fun _ => 0) (fun _ => 1) = 0 ∧ toMatrix Q (fun _ => 1) (fun _ => 0) = 0 := by
  refine ⟨?_, ?_⟩ <;> simp [toMatrix_apply, hQ, funext_iff]

theorem one_le_weight_of_x_ne_zero {Q : Pauli Unit} (hQ : Q.x ≠ 0) : 1 ≤ Q.weight := by
  rw [GenPauli.weight_def, Symp.weight, Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem, not_forall]
  refine ⟨(), ?_⟩
  rw [not_not, Symp.mem_support]
  left
  intro h
  exact hQ (funext fun u => by cases u; exact h)

theorem eq_scalar_of_toSymp_eq_zero {ι : Type*} [Finite ι] {A : Pauli ι} (h : A.toSymp = 0) :
    ∃ a, A = scalar a := by
  have := Fintype.ofFinite ι
  obtain ⟨a, ha⟩ := (GenPauli.toSymp_eq_iff (P := 1) (Q := A)).1 (by rw [h]; simp)
  exact ⟨a, by rw [ha, mul_one]⟩

theorem toSymp_eq_zero_of_weight_eq_zero {ι : Type*} [Fintype ι] {A : Pauli ι}
    (h : A.weight = 0) : A.toSymp = 0 := by
  rwa [GenPauli.weight_def, Symp.weight, Finset.card_eq_zero, Symp.support_eq_empty] at h

theorem P0_inv_notMem_normalizer : P0⁻¹ ∉ Steane713.code.normalizer := fun h =>
  P0_notMem_normalizer (by simpa using Subgroup.inv_mem _ h)

/-- **`C` has distance three**: every Pauli error of weight at most two is detectable. -/
theorem distGE_three : QCode.DistGE (X := fun _ : Fin 7 ⊕ Unit => F2) code 3 := by
  rw [QCode.distGE_iff_pauli]
  intro E hE
  obtain ⟨⟨A, Q⟩, rfl⟩ := GenPauli.tensor_surjective E
  rw [GenPauli.weight_tensor] at hE
  dsimp only at hE
  have hN := fun {F : Pauli (Fin 7)} (hF : F ∉ Steane713.code.normalizer) {φ' φ}
      (h' : φ' ∈ Steane713.code.codeSpace) (h : φ ∈ Steane713.code.codeSpace) =>
    StabCode.star_dotProduct_toMatrix_mulVec_eq_zero hF h' h
  by_cases hA : A.toSymp = 0
  · obtain ⟨a, rfl⟩ := eq_scalar_of_toSymp_eq_zero hA
    refine ⟨Complex.I ^ a.val * (4 * toMatrix Q (fun _ => 0) (fun _ => 0) +
      toMatrix Q (fun _ => 1) (fun _ => 1)) / 5, ?_⟩
    rintro _ ⟨φ', hφ', rfl⟩ _ ⟨φ, hφ, rfl⟩
    rw [star_enc_dotProduct_tensor_mulVec_enc, star_enc_dotProduct_enc]
    have h1 : star φ' ⬝ᵥ (toMatrix (scalar a * P0) *ᵥ φ) = 0 := by
      rw [map_mul, toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul, smul_mulVec, dotProduct_smul,
        hN P0_notMem_normalizer hφ' hφ, smul_zero]
    have h2 : star φ' ⬝ᵥ (toMatrix (P0⁻¹ * scalar a) *ᵥ φ) = 0 := by
      rw [map_mul, toMatrix_scalar, Matrix.mul_smul, Matrix.mul_one, smul_mulVec, dotProduct_smul,
        hN P0_inv_notMem_normalizer hφ' hφ, smul_zero]
    have h3 : star φ' ⬝ᵥ (toMatrix (P0⁻¹ * scalar a * P0) *ᵥ φ) =
        Complex.I ^ a.val * (star φ' ⬝ᵥ φ) := by
      rw [map_mul, map_mul, toMatrix_scalar, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
        ← map_mul, inv_mul_cancel, map_one, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    rw [h1, h2, h3, toMatrix_scalar, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    ring
  · refine ⟨0, ?_⟩
    rintro _ ⟨φ', hφ', rfl⟩ _ ⟨φ, hφ, rfl⟩
    rw [star_enc_dotProduct_tensor_mulVec_enc, zero_mul]
    have hA2 : A.weight ≤ 2 := by omega
    have h0 : star φ' ⬝ᵥ (toMatrix A *ᵥ φ) = 0 :=
      hN (notMem_normalizer_of_weight_le_two hA2 hA) hφ' hφ
    have h3 : star φ' ⬝ᵥ (toMatrix (P0⁻¹ * A * P0) *ᵥ φ) = 0 := by
      refine hN (fun hm => notMem_normalizer_of_weight_le_two hA2 hA ?_) hφ' hφ
      refine (StabCode.mem_normalizer_congr ?_).1 hm
      rw [GenPauli.toSymp_mul, GenPauli.toSymp_mul, GenPauli.toSymp_inv]
      abel
    rw [h0, h3]
    by_cases hQ : Q.x = 0
    · obtain ⟨h01, h10⟩ := toMatrix_offDiag_eq_zero hQ
      rw [h01, h10]
      ring
    · have hA1 : A.weight ≤ 1 := by have := one_le_weight_of_x_ne_zero hQ; omega
      rw [hN (mul_P0_notMem_normalizer hA1).1 hφ' hφ, hN (mul_P0_notMem_normalizer hA1).2 hφ' hφ]
      ring

/-! ### Impurity -/

theorem herm_toSymp_Z_anc :
    herm (GenPauli.Z (anc : Fin 7 ⊕ Unit) : Pauli (Fin 7 ⊕ Unit)).toSymp = GenPauli.Z anc := by
  have hY : numY (GenPauli.Z (anc : Fin 7 ⊕ Unit) : Pauli (Fin 7 ⊕ Unit)).toSymp = 0 := by
    rw [numY, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ h
    simp [GenPauli.Z_def, GenPauli.toSymp] at h
  ext1
  · rfl
  · rfl
  · rw [herm_phase, hY]
    simp [GenPauli.Z_def]

/-- **`Z_anc` acts on `C` as `3/5`**: `⟨ψ'|Z_anc|ψ⟩ = (3/5) ⟨ψ'|ψ⟩`, a fractional error-detection
constant. -/
theorem star_enc_dotProduct_Z_anc_mulVec_enc (φ' φ : (Fin 7 → F2) → ℂ) :
    star (enc φ') ⬝ᵥ (toMatrix (GenPauli.Z (anc : Fin 7 ⊕ Unit)) *ᵥ enc φ) =
      3 / 5 * (star (enc φ') ⬝ᵥ enc φ) := by
  rw [star_enc_dotProduct_enc, enc_apply, enc_apply, toMatrix_Z_anc_mulVec_branch,
    star_branch_dotProduct_branch, dotProduct_neg, star_toMatrix_mulVec_dotProduct_toMatrix_mulVec,
    star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, Complex.star_def,
    map_ofNat]
  ring

/-- **`C` is impure**: the weight-one error `Z_anc` has `Π Z_anc Π = (3/5) Π ≠ 0`. -/
theorem not_isPure : ¬ code.IsPure 3 := by
  rw [QCode.isPure_iff_projMatrix_mul_sigma_mul_projMatrix]
  intro h
  have hw : Symp.weight (GenPauli.Z (anc : Fin 7 ⊕ Unit) : Pauli (Fin 7 ⊕ Unit)).toSymp = 1 :=
    GenPauli.weight_Z _
  have hProj := h (GenPauli.Z (anc : Fin 7 ⊕ Unit) : Pauli (Fin 7 ⊕ Unit)).toSymp
    (by omega) (by omega)
  obtain ⟨φ, hφ, hφ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot Steane713.code.codeSpace_ne_bot
  have hψ : enc φ ∈ code := ⟨φ, hφ, rfl⟩
  have h0 : star (enc φ) ⬝ᵥ ((code.projMatrix * sigma
      (GenPauli.Z (anc : Fin 7 ⊕ Unit) : Pauli (Fin 7 ⊕ Unit)).toSymp * code.projMatrix) *ᵥ
        enc φ) = 0 := by
    rw [hProj, zero_mulVec, dotProduct_zero]
  rw [← mulVec_mulVec, ← mulVec_mulVec, code.projMatrix_mulVec_of_mem hψ,
    code.star_dotProduct_projMatrix_mulVec hψ, sigma, herm_toSymp_Z_anc,
    star_enc_dotProduct_Z_anc_mulVec_enc, star_enc_dotProduct_enc] at h0
  have hne : star φ ⬝ᵥ φ ≠ 0 := fun h => hφ0 (star_dotProduct_self_eq_zero.1 h)
  apply hne
  have : (3 / 5 * 5 : ℂ) ≠ 0 := by norm_num
  have h0' : (3 / 5 * 5 : ℂ) * (star φ ⬝ᵥ φ) = 0 := by rw [mul_assoc]; exact h0
  exact (mul_eq_zero.1 h0').resolve_left this

/-! ### Non-degeneracy -/

/-- The errors acting on branches as `A ⊗ 1 + 1 ⊗ M` with `A` an error of weight at most one on
the Steane qubits. -/
noncomputable def branchForm :
    Submodule ℂ (Matrix (Fin 7 ⊕ Unit → F2) (Fin 7 ⊕ Unit → F2) ℂ) where
  carrier := {F | ∃ A ∈ ManyBody.weightAtMostOperators (fun _ : Fin 7 => F2) 1, ∃ m : Matrix F2 F2
      ℂ,
    ∀ v₀ v₁, F *ᵥ branch v₀ v₁ =
      branch (A *ᵥ v₀ + m 0 0 • v₀ + m 0 1 • v₁) (A *ᵥ v₁ + m 1 0 • v₀ + m 1 1 • v₁)}
  zero_mem' := ⟨0, Submodule.zero_mem _, 0, fun v₀ v₁ => by
    rw [zero_mulVec, eq_comm, branch_eq_zero_iff]
    simp⟩
  add_mem' := by
    rintro F G ⟨A, hA, m, hm⟩ ⟨B, hB, n, hn⟩
    refine ⟨A + B, Submodule.add_mem _ hA hB, m + n, fun v₀ v₁ => ?_⟩
    rw [add_mulVec, hm, hn, branch_add]
    refine congrArg₂ branch ?_ ?_ <;> simp only [add_mulVec, Matrix.add_apply, add_smul] <;> abel
  smul_mem' := by
    rintro c F ⟨A, hA, m, hm⟩
    refine ⟨c • A, Submodule.smul_mem _ c hA, c • m, fun v₀ v₁ => ?_⟩
    rw [smul_mulVec, hm, branch_smul]
    refine congrArg₂ branch ?_ ?_ <;>
      simp only [smul_mulVec, Matrix.smul_apply, smul_add, smul_smul, smul_eq_mul]

theorem toMatrix_mem_branchForm {E : Pauli (Fin 7 ⊕ Unit)} (hE : E.weight ≤ 1) :
    toMatrix E ∈ branchForm := by
  obtain ⟨⟨A, Q⟩, rfl⟩ := GenPauli.tensor_surjective E
  rw [GenPauli.weight_tensor] at hE
  dsimp only at hE
  by_cases hQ : Q.weight = 0
  · have hQ0 := toSymp_eq_zero_of_weight_eq_zero hQ
    obtain ⟨b, rfl⟩ := eq_scalar_of_toSymp_eq_zero hQ0
    have hdiag : toMatrix (scalar b : Pauli Unit) (fun _ => 1) (fun _ => 1) =
        toMatrix (scalar b : Pauli Unit) (fun _ => 0) (fun _ => 0) := by
      simp [toMatrix_scalar]
    obtain ⟨h01, h10⟩ := toMatrix_offDiag_eq_zero (Q := scalar b) rfl
    refine ⟨toMatrix (scalar b : Pauli Unit) (fun _ => 0) (fun _ => 0) • toMatrix A,
      Submodule.smul_mem _ _ (toMatrix_mem_siteErrors (by omega)), 0, fun v₀ v₁ => ?_⟩
    rw [toMatrix_tensor_mulVec_branch, h01, h10, hdiag]
    simp [smul_mulVec]
  · have hA0 := toSymp_eq_zero_of_weight_eq_zero (A := A) (by omega)
    obtain ⟨a, rfl⟩ := eq_scalar_of_toSymp_eq_zero hA0
    refine ⟨0, Submodule.zero_mem _,
      of fun b b' => Complex.I ^ a.val * toMatrix Q (fun _ => b) (fun _ => b'), fun v₀ v₁ => ?_⟩
    rw [toMatrix_tensor_mulVec_branch, toMatrix_scalar]
    simp only [smul_mulVec, one_mulVec, zero_mulVec, zero_add, of_apply, smul_smul]
    refine congrArg₂ branch ?_ ?_ <;> rw [mul_comm (toMatrix Q _ _), mul_comm (toMatrix Q _ _)]

theorem mem_branchForm_of_mem_siteErrors {F : Matrix (Fin 7 ⊕ Unit → F2) (Fin 7 ⊕ Unit → F2) ℂ}
    (hF : F ∈ ManyBody.weightAtMostOperators (fun _ : Fin 7 ⊕ Unit => F2) 1) : F ∈ branchForm := by
  rw [← Pauli.span_toMatrix_weight_le] at hF
  refine (Submodule.span_le.2 ?_) hF
  rintro _ ⟨E, hE, rfl⟩
  exact toMatrix_mem_branchForm hE

/-- Errors of weight at most one on the Steane qubits keep the code orthogonal to `P₀` times the
code. -/
theorem star_P0_mulVec_dotProduct_eq_zero {B : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ}
    (hB : B ∈ ManyBody.weightAtMostOperators (fun _ : Fin 7 => F2) 1) {φ' φ : (Fin 7 → F2) → ℂ}
    (hφ' : φ' ∈ Steane713.code.codeSpace) (hφ : φ ∈ Steane713.code.codeSpace) :
    star (toMatrix P0 *ᵥ φ') ⬝ᵥ (B *ᵥ φ) = 0 := by
  rw [← Pauli.span_toMatrix_weight_le] at hB
  induction hB using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨E, hE, rfl⟩ := h
    rw [star_toMatrix_mulVec_dotProduct, mulVec_mulVec, ← map_mul]
    exact StabCode.star_dotProduct_toMatrix_mulVec_eq_zero (mul_P0_notMem_normalizer hE).2 hφ' hφ
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [add_mulVec, dotProduct_add, h1, h2, add_zero]
  | smul c _ _ h => rw [smul_mulVec, dotProduct_smul, h, smul_zero]

/-- **`C` is non-degenerate**: no nonzero error of weight at most one annihilates it. -/
theorem not_isDegenerateFor_one :
    ¬ QCode.IsDegenerateFor (X := fun _ : Fin 7 ⊕ Unit => F2) code 1 := by
  rintro ⟨F, hF, hF0, hkill⟩
  rw [Submodule.span_eq] at hF
  obtain ⟨A, hA, m, hm⟩ := mem_branchForm_of_mem_siteErrors hF
  have hcomp : ∀ φ ∈ Steane713.code.codeSpace,
      A *ᵥ ((2 : ℂ) • φ) + m 0 0 • ((2 : ℂ) • φ) + m 0 1 • (toMatrix P0 *ᵥ φ) = 0 ∧
        A *ᵥ (toMatrix P0 *ᵥ φ) + m 1 0 • ((2 : ℂ) • φ) + m 1 1 • (toMatrix P0 *ᵥ φ) = 0 :=
    fun φ hφ => branch_eq_zero_iff.1 (by rw [← hm]; exact hkill _ ⟨φ, hφ, rfl⟩)
  obtain ⟨φ, hφ, hφ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot Steane713.code.codeSpace_ne_bot
  have hne : star φ ⬝ᵥ φ ≠ 0 := fun h => hφ0 (star_dotProduct_self_eq_zero.1 h)
  have hP0φ : star (toMatrix P0 *ᵥ φ) ⬝ᵥ φ = 0 := by
    rw [star_toMatrix_mulVec_dotProduct]
    exact StabCode.star_dotProduct_toMatrix_mulVec_eq_zero P0_inv_notMem_normalizer hφ hφ
  have hφP0 : star φ ⬝ᵥ (toMatrix P0 *ᵥ φ) = 0 :=
    StabCode.star_dotProduct_toMatrix_mulVec_eq_zero P0_notMem_normalizer hφ hφ
  have hPP : star (toMatrix P0 *ᵥ φ) ⬝ᵥ (toMatrix P0 *ᵥ φ) = star φ ⬝ᵥ φ :=
    star_toMatrix_mulVec_dotProduct_toMatrix_mulVec P0 φ φ
  -- `m₀₁ = 0`: the `P₀`-component of the first branch
  have hm01 : m 0 1 = 0 := by
    have h := congrArg (fun v => star (toMatrix P0 *ᵥ φ) ⬝ᵥ v) (hcomp φ hφ).1
    simp only [dotProduct_add, dotProduct_smul, mulVec_smul, smul_eq_mul, dotProduct_zero,
      star_P0_mulVec_dotProduct_eq_zero hA hφ hφ, hP0φ, hPP, mul_zero, zero_add] at h
    exact (mul_eq_zero.1 h).resolve_right hne
  -- `A` acts as the scalar `-m₀₀` on the Steane code, hence is that scalar
  have hAact : ∀ φ' ∈ Steane713.code.codeSpace, (A + m 0 0 • 1) *ᵥ φ' = 0 := by
    intro φ' hφ'
    have h := (hcomp φ' hφ').1
    rw [hm01, zero_smul, add_zero, mulVec_smul, smul_comm (m 0 0) (2 : ℂ), ← smul_add] at h
    rw [add_mulVec, smul_mulVec, one_mulVec]
    exact (smul_eq_zero.1 h).resolve_left two_ne_zero
  have hAeq : A + m 0 0 • 1 = 0 := by
    by_contra hne'
    have hS : ¬ QCode.IsDegenerateFor (X := fun _ : Fin 7 => F2) Steane713.code.codeSpace 1 := by
      rw [StabCode.isDegenerateFor_codeSpace_iff]
      exact Steane713.not_isDegenerateFor_one
    refine hS ⟨A + m 0 0 • 1, ?_, hne', hAact⟩
    rw [Submodule.span_eq]
    refine Submodule.add_mem _ hA (Submodule.smul_mem _ _ ?_)
    have := toMatrix_mem_siteErrors (P := (1 : Pauli (Fin 7))) (t := 1) (by simp)
    rwa [map_one] at this
  have hA' : A = -(m 0 0 • 1) := eq_neg_of_add_eq_zero_left hAeq
  -- `m₁₀ = 0` and `m₁₁ = m₀₀` from the second branch
  have h2 := (hcomp φ hφ).2
  rw [hA', neg_mulVec, smul_mulVec, one_mulVec] at h2
  have hm10 : m 1 0 = 0 := by
    have h := congrArg (fun v => star φ ⬝ᵥ v) h2
    simp only [dotProduct_add, dotProduct_neg, dotProduct_smul, smul_eq_mul, dotProduct_zero,
      hφP0, mul_zero, neg_zero, zero_add, add_zero] at h
    have : (2 * m 1 0) * (star φ ⬝ᵥ φ) = 0 := by rw [← h]; ring
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hne)).resolve_left two_ne_zero
  have hm11 : m 1 1 = m 0 0 := by
    have h := congrArg (fun v => star (toMatrix P0 *ᵥ φ) ⬝ᵥ v) h2
    simp only [dotProduct_add, dotProduct_neg, dotProduct_smul, smul_eq_mul, dotProduct_zero,
      hPP, hP0φ, hm10, mul_zero, add_zero] at h
    have : (m 1 1 - m 0 0) * (star φ ⬝ᵥ φ) = 0 := by rw [← h]; ring
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hne)
  -- hence the error is zero
  apply hF0
  have hact : ∀ v₀ v₁, F *ᵥ branch v₀ v₁ = 0 := fun v₀ v₁ => by
    rw [hm, hA', hm01, hm10, hm11, branch_eq_zero_iff]
    simp only [neg_mulVec, smul_mulVec, one_mulVec, zero_smul, add_zero]
    exact ⟨neg_add_cancel _, neg_add_cancel _⟩
  ext t s
  have := congrFun (hact (ancBranch 0 (Pi.single s 1)) (ancBranch 1 (Pi.single s 1))) t
  rw [branch_ancBranch] at this
  simpa [mulVec_single] using this

/-- **An impure non-degenerate code** (Gottesman, p. 118: "a code can be impure without being
degenerate"): `C` is a two-dimensional code on eight qubits of distance three that is impure
but not degenerate for the errors of weight at most one. -/
theorem impure_nondegenerate :
    finrank ℂ code = 2 ∧ QCode.DistGE (X := fun _ : Fin 7 ⊕ Unit => F2) code 3 ∧
      ¬ code.IsPure 3 ∧ ¬ QCode.IsDegenerateFor (X := fun _ : Fin 7 ⊕ Unit => F2) code 1 :=
  ⟨finrank_code, distGE_three, not_isPure, not_isDegenerateFor_one⟩

/-- **`C` is not a stabilizer code**: for stabilizer codes of distance three, purity and
non-degeneracy coincide (`StabCode.isPure_codeSpace_iff_not_isDegenerateFor`). -/
theorem not_isStabilizerCode : ¬ QCode.IsStabilizerCode code := by
  rintro ⟨T, hT⟩
  have hd : T.DistGE (2 * 1 + 1) := StabCode.distGE_codeSpace_iff.1 (hT ▸ distGE_three)
  have hiff := StabCode.isPure_codeSpace_iff_not_isDegenerateFor T hd
  rw [hT] at hiff
  refine not_isPure (hiff.2 ?_)
  rw [← StabCode.isDegenerateFor_codeSpace_iff, hT]
  exact not_isDegenerateFor_one

end ImpureCode

end ImpureNondegenerateCode

section QuditShadowInequality

open Matrix Finset Module
open scoped ComplexOrder Kronecker

namespace QuditShadow

/-! ### `1 - SWAP` on two copies of a register -/

section Site

variable (α : Type*) [DecidableEq α]

/-- The swap of two copies of a register, `|a b⟩ ↦ |b a⟩`. -/
def swapMatrix : Matrix (α × α) (α × α) ℂ :=
  of fun p q => if p = q.swap then 1 else 0

/-- `1 - SWAP`: twice the projector onto the antisymmetric subspace. -/
def antisym : Matrix (α × α) (α × α) ℂ :=
  1 - swapMatrix α

theorem swapMatrix_mul_self [Fintype α] : swapMatrix α * swapMatrix α = 1 := by
  ext p q
  simp only [swapMatrix, Matrix.mul_apply, of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single p.swap]
  · simp [Prod.swap_eq_iff_eq_swap]
  · intro r _ hr
    have : ¬ p = r.swap := fun h => hr (by rw [h, Prod.swap_swap])
    simp [this]
  · simp

theorem conjTranspose_swapMatrix : (swapMatrix α)ᴴ = swapMatrix α := by
  ext p q
  simp only [swapMatrix, conjTranspose_apply, of_apply]
  by_cases h : p = q.swap
  · simp [h]
  · have h' : ¬ q = p.swap := fun h' => h (by rw [h', Prod.swap_swap])
    simp [h, h']

theorem conjTranspose_antisym : (antisym α)ᴴ = antisym α := by
  rw [antisym, conjTranspose_sub, conjTranspose_one, conjTranspose_swapMatrix]

theorem antisym_mul_self [Fintype α] : antisym α * antisym α = (2 : ℂ) • antisym α := by
  have h := swapMatrix_mul_self α
  simp only [antisym, sub_mul, mul_sub, one_mul, mul_one, h, smul_sub, two_smul]
  abel

theorem antisym_apply (a b a' b' : α) :
    antisym α (a, b) (a', b') =
      (if a = a' ∧ b = b' then 1 else 0) - (if a = b' ∧ b = a' then 1 else 0) := by
  simp [antisym, swapMatrix, Matrix.one_apply, Prod.ext_iff]

end Site

/-! ### The kernel `W = (1 - SWAP)^{⊗n}` and the reduction map -/

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- Two configurations of `n` registers as one configuration of `n` pairs of registers. -/
def pairEquiv (ι α : Type*) : (ι → α) × (ι → α) ≃ (ι → α × α) :=
  (Equiv.arrowProdEquivProdArrow ι (fun _ => α) (fun _ => α)).symm

/-- The kernel `W = (1 - SWAP)^{⊗n}` on two copies of the `n` registers `ι`. -/
def kernel (ι α : Type*) [Fintype ι] [Fintype α] [DecidableEq α] :
    Matrix ((ι → α) × (ι → α)) ((ι → α) × (ι → α)) ℂ :=
  (piKronecker fun _ : ι => antisym α).submatrix (pairEquiv ι α) (pairEquiv ι α)

omit [DecidableEq ι] in
theorem kernel_apply (x y x' y' : ι → α) :
    kernel ι α (x, y) (x', y') = ∏ i, antisym α (x i, y i) (x' i, y' i) :=
  rfl

omit [DecidableEq ι] in
theorem conjTranspose_kernel : (kernel ι α)ᴴ = kernel ι α := by
  rw [kernel, conjTranspose_submatrix, conjTranspose_piKronecker]
  simp_rw [conjTranspose_antisym]

theorem kernel_mul_self :
    kernel ι α * kernel ι α = ((2 : ℂ) ^ Fintype.card ι) • kernel ι α := by
  rw [kernel, submatrix_mul_equiv, piKronecker_mul]
  simp_rw [antisym_mul_self]
  rw [piKronecker_pi_smul (fun _ => (2 : ℂ)), Finset.prod_const, Finset.card_univ]
  rfl

theorem kernel_eq_smul :
    kernel ι α = ((2 : ℂ) ^ Fintype.card ι)⁻¹ • ((kernel ι α)ᴴ * kernel ι α) := by
  rw [conjTranspose_kernel, kernel_mul_self, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_smul]

omit [DecidableEq ι] in
theorem inv_two_pow_nonneg : (0 : ℂ) ≤ ((2 : ℂ) ^ Fintype.card ι)⁻¹ := by
  have : ((2 : ℂ) ^ Fintype.card ι)⁻¹ = (((2 : ℝ) ^ Fintype.card ι)⁻¹ : ℝ) := by push_cast; rfl
  rw [this]
  exact_mod_cast (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ Fintype.card ι)⁻¹)

omit [DecidableEq ι] in
/-- **`W = (1 - SWAP)^{⊗n}` is positive semidefinite**: `W = 2⁻ⁿ Wᴴ W`. -/
theorem posSemidef_kernel : (kernel ι α).PosSemidef := by
  classical
  rw [kernel_eq_smul]
  exact (posSemidef_conjTranspose_mul_self _).smul inv_two_pow_nonneg

/-- **The reduction map** `R^{⊗n}`, `R(X) = tr(X) 1 - X` on each register, through its kernel:
`R^{⊗n}(M)_{y y'} = ∑_{x, x'} W_{(x, y), (x', y')} M_{x' x}`. -/
def reduction (M : Matrix (ι → α) (ι → α) ℂ) : Matrix (ι → α) (ι → α) ℂ :=
  of fun y y' => ∑ x, ∑ x', kernel ι α (x, y) (x', y') * M x' x

omit [DecidableEq ι] in
/-- The kernel is symmetric under the exchange of the two copies. -/
theorem kernel_swap (x y x' y' : ι → α) :
    kernel ι α (y, x) (y', x') = kernel ι α (x, y) (x', y') := by
  rw [kernel_apply, kernel_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [antisym_apply, antisym_apply]
  congr 1
  · simp only [and_comm]
  · apply if_congr _ rfl rfl
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h2, h1⟩

/-- `tr (A R^{⊗n}(B)) = tr (W (B ⊗ A))`. -/
theorem trace_mul_reduction_eq (A B : Matrix (ι → α) (ι → α) ℂ) :
    (A * reduction B).trace = (kernel ι α * (B ⊗ₖ A)).trace := by
  have hL : (A * reduction B).trace = ∑ t : ((ι → α) × (ι → α)) × ((ι → α) × (ι → α)),
      A t.1.1 t.1.2 * (kernel ι α (t.2.1, t.1.2) (t.2.2, t.1.1) * B t.2.2 t.2.1) := by
    simp only [trace, Matrix.diag, Matrix.mul_apply, reduction, of_apply, Finset.mul_sum,
      Fintype.sum_prod_type]
  have hR : (kernel ι α * (B ⊗ₖ A)).trace = ∑ t : ((ι → α) × (ι → α)) × ((ι → α) × (ι → α)),
      kernel ι α t.1 t.2 * (B t.2.1 t.1.1 * A t.2.2 t.1.2) := by
    simp only [trace, Matrix.diag, Matrix.mul_apply, kroneckerMap_apply, Fintype.sum_prod_type]
  rw [hL, hR]
  let e : ((ι → α) × (ι → α)) × ((ι → α) × (ι → α)) ≃
      ((ι → α) × (ι → α)) × ((ι → α) × (ι → α)) :=
    { toFun := fun t => ((t.2.1, t.1.2), (t.2.2, t.1.1))
      invFun := fun t => ((t.2.2, t.1.2), (t.1.1, t.2.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Fintype.sum_equiv e _ _ fun t => by simp only [e, Equiv.coe_fn_mk]; ring

/-- **Rains's shadow inequality**: for positive semidefinite `A, B`,
`tr (A R^{⊗n}(B)) ≥ 0`. -/
theorem trace_mul_reduction_nonneg {A B : Matrix (ι → α) (ι → α) ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) : 0 ≤ (A * reduction B).trace := by
  rw [trace_mul_reduction_eq, kernel_eq_smul, Matrix.smul_mul, trace_smul, smul_eq_mul,
    Matrix.mul_assoc, trace_mul_comm]
  exact mul_nonneg inv_two_pow_nonneg
    (((hB.kronecker hA).mul_mul_conjTranspose_same (kernel ι α)).trace_nonneg)

/-- `R^{⊗n}` is self-adjoint for the trace pairing. -/
theorem trace_mul_reduction_comm (M N : Matrix (ι → α) (ι → α) ℂ) :
    (M * reduction N).trace = (reduction M * N).trace := by
  have hL : (M * reduction N).trace = ∑ t : ((ι → α) × (ι → α)) × ((ι → α) × (ι → α)),
      M t.1.1 t.1.2 * (kernel ι α (t.2.1, t.1.2) (t.2.2, t.1.1) * N t.2.2 t.2.1) := by
    simp only [trace, Matrix.diag, Matrix.mul_apply, reduction, of_apply, Finset.mul_sum,
      Fintype.sum_prod_type]
  have hR : (reduction M * N).trace = ∑ t : ((ι → α) × (ι → α)) × ((ι → α) × (ι → α)),
      kernel ι α (t.2.1, t.1.1) (t.2.2, t.1.2) * M t.2.2 t.2.1 * N t.1.2 t.1.1 := by
    simp only [trace, Matrix.diag, Matrix.mul_apply, reduction, of_apply, Finset.sum_mul,
      Fintype.sum_prod_type]
  rw [hL, hR]
  let e : ((ι → α) × (ι → α)) × ((ι → α) × (ι → α)) ≃
      ((ι → α) × (ι → α)) × ((ι → α) × (ι → α)) :=
    { toFun := fun t => ((t.2.1, t.2.2), (t.1.2, t.1.1))
      invFun := fun t => ((t.2.2, t.2.1), (t.1.1, t.1.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine Fintype.sum_equiv e _ _ fun t => ?_
  simp only [e, Equiv.coe_fn_mk]
  rw [kernel_swap t.2.1 t.1.2 t.2.2 t.1.1]
  ring

/-! ### `R^{⊗n}` is diagonal in the qudit Pauli basis -/

variable {d : ℕ} [NeZero d]

open QuditPauli

/-- The eigenvalue of `R^{⊗n}` at the Pauli `P_u`: `(-1)^{wt u} (d - 1)^{n - wt u}`. -/
noncomputable def eigen (u : Symp ι (ZMod d)) : ℂ :=
  (-1) ^ Symp.weight u * ((d : ℂ) - 1) ^ (Fintype.card ι - Symp.weight u)

/-- The one-register factor of `P_u`. -/
noncomputable def siteEntry (s t : ZMod d) (a' a : ZMod d) : ℂ :=
  if a' = a + s then phaseChar d (t * a) else 0

omit [DecidableEq ι] in
/-- The entries of `P_u` are products over the registers. -/
theorem sigma_apply_eq_prod [DecidableEq ι] (u : Symp ι (ZMod d)) (t s : ι → ZMod d) :
    sigma u t s = ∏ i, siteEntry (u (Sum.inl i)) (u (Sum.inr i)) (t i) (s i) := by
  rw [sigma, QuditPauli.toMatrix_apply]
  simp only [GenPauli.ofSymp_x, GenPauli.ofSymp_z]
  by_cases h : t = s + Symp.x u
  · subst h
    simp only [↓reduceIte]
    rw [show (GenPauli.ofSymp u : QuditPauli d ι).phase = 0 from rfl, AddChar.map_zero_eq_one,
      one_mul, dotProduct, AddChar.map_sum_eq_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [siteEntry, mul_comm]
  · simp only [h, ↓reduceIte]
    obtain ⟨i, hi⟩ : ∃ i, t i ≠ s i + u (Sum.inl i) := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [siteEntry, hi])).symm

/-- The one-register computation: `∑_{a, a'} (1 - SWAP)_{(a, b), (a', b')} P_{a' a}` is
`(d - 1) P_{b b'}` for `P = 1` and `-P_{b b'}` otherwise. -/
theorem sum_antisym_mul_siteEntry (s t b b' : ZMod d) :
    ∑ a, ∑ a', antisym (ZMod d) (a, b) (a', b') * siteEntry s t a' a =
      (if s = 0 ∧ t = 0 then ((d : ℂ) - 1) else -1) * siteEntry s t b b' := by
  simp only [antisym_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
  have h1 : ∑ a, ∑ a', (if a = a' ∧ b = b' then siteEntry s t a' a else 0) =
      if b = b' then ∑ a, siteEntry s t a a else 0 := by
    split_ifs with hb
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a] <;> simp_all [eq_comm]
    · simp [hb]
  have h2 : ∑ a, ∑ a', (if a = b' ∧ b = a' then siteEntry s t a' a else 0) =
      siteEntry s t b b' := by
    rw [Finset.sum_eq_single b']
    · rw [Finset.sum_eq_single b] <;> simp_all [eq_comm]
    · intro a _ ha; simp [ha]
    · simp
  have htr : ∑ a, siteEntry s t a a = if s = 0 ∧ t = 0 then (d : ℂ) else 0 := by
    by_cases hs : s = 0
    · subst hs
      simp only [siteEntry, add_zero, ↓reduceIte, true_and]
      have := AddChar.sum_mulShift (ψ := phaseChar d) t (isPrimitive_phaseChar (d := d))
      simp only [ZMod.card] at this
      rw [Finset.sum_congr rfl fun a _ => by rw [mul_comm], this]
      split_ifs <;> simp
    · simp [siteEntry, hs]
  rw [h1, h2, htr]
  by_cases hst : s = 0 ∧ t = 0
  · obtain ⟨rfl, rfl⟩ := hst
    by_cases hb : b = b'
    · simp [hb, siteEntry]
    · simp [hb, siteEntry]
  · simp [hst]

/-- **`R^{⊗n}` is diagonal in the Pauli basis**: `R^{⊗n}(P_u) = (-1)^{wt u} (d - 1)^{n - wt u} P_u`
(Rains; for one qubit, `Y P^T Y = -P` for `P = X, Y, Z`). -/
theorem reduction_sigma (u : Symp ι (ZMod d)) : reduction (sigma u) = eigen u • sigma u := by
  ext y y'
  rw [Matrix.smul_apply, smul_eq_mul, sigma_apply_eq_prod]
  simp only [reduction, of_apply, kernel_apply, sigma_apply_eq_prod, ← Finset.prod_mul_distrib]
  have hinner : ∀ x : ι → ZMod d, ∑ x' : ι → ZMod d, ∏ i,
      antisym (ZMod d) (x i, y i) (x' i, y' i) *
        siteEntry (u (Sum.inl i)) (u (Sum.inr i)) (x' i) (x i) =
      ∏ i, ∑ a', antisym (ZMod d) (x i, y i) (a', y' i) *
        siteEntry (u (Sum.inl i)) (u (Sum.inr i)) a' (x i) := fun x =>
    (Fintype.prod_sum fun i a' => antisym (ZMod d) (x i, y i) (a', y' i) *
      siteEntry (u (Sum.inl i)) (u (Sum.inr i)) a' (x i)).symm
  simp_rw [hinner]
  rw [← Fintype.prod_sum fun i a => ∑ a', antisym (ZMod d) (a, y i) (a', y' i) *
      siteEntry (u (Sum.inl i)) (u (Sum.inr i)) a' a]
  simp_rw [sum_antisym_mul_siteEntry]
  rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const, Finset.prod_const, eigen]
  have hw : (Finset.univ.filter fun i => ¬ (u (Sum.inl i) = 0 ∧ u (Sum.inr i) = 0)).card =
      Symp.weight u := by
    rw [Symp.weight, Symp.support]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hc := Finset.card_filter_add_card_filter_not
    (s := Finset.univ) (fun i => u (Sum.inl i) = 0 ∧ u (Sum.inr i) = 0)
  rw [hw, Finset.card_univ] at hc
  rw [hw, show (Finset.univ.filter fun i => u (Sum.inl i) = 0 ∧ u (Sum.inr i) = 0).card =
    Fintype.card ι - Symp.weight u by omega]
  ring

/-- `tr (P_u R^{⊗n}(N)) = (-1)^{wt u} (d - 1)^{n - wt u} tr (P_u N)`. -/
theorem trace_sigma_mul_reduction (u : Symp ι (ZMod d)) (N : Matrix (ι → ZMod d) (ι → ZMod d) ℂ) :
    (sigma u * reduction N).trace = eigen u * (sigma u * N).trace := by
  rw [trace_mul_reduction_comm, reduction_sigma, Matrix.smul_mul, trace_smul, smul_eq_mul]

end QuditShadow

/-! ### The qudit shadow enumerator -/

namespace QCode

open QuditPauli QuditShadow

variable {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : QCode (ι → ZMod d))

/-- The projector of a code is positive semidefinite. -/
theorem posSemidef_projMatrix : Q.projMatrix.PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self Q.projMatrix
  rwa [Submodule.conjTranspose_projMatrix, Submodule.projMatrix_mul_self] at h

/-- The terms `tr (P_v Π P_v† R^{⊗n}(Π))` of the qudit shadow enumerator are nonnegative real
numbers. -/
theorem trace_quditShadowTerm_nonneg (v : Symp ι (ZMod d)) :
    0 ≤ (sigma v * Q.projMatrix * (sigma v)ᴴ * reduction Q.projMatrix).trace :=
  trace_mul_reduction_nonneg ((posSemidef_projMatrix Q).mul_mul_conjTranspose_same _)
    (posSemidef_projMatrix Q)

/-- **The qudit shadow enumerator coefficients**
`Sh_j = K⁻¹ ∑_{wt v = j} tr (P_v Π P_v† R^{⊗n}(Π))`, with the reduction map `R(X) = tr(X) 1 - X`
on each register in place of the qubit spin flip (Gottesman, Definition 7.4, generalized to
qudits as in Rains). -/
noncomputable def quditShadowCoeff (j : ℕ) : ℝ :=
  (finrank ℂ Q : ℝ)⁻¹ * ∑ v : Symp ι (ZMod d) with Symp.weight v = j,
    (sigma v * Q.projMatrix * (sigma v)ᴴ * reduction Q.projMatrix).trace.re

/-- **The qudit shadow inequalities** `Sh_j ≥ 0` (Gottesman, Theorem 7.9 (a), for qudits; Rains). -/
theorem quditShadowCoeff_nonneg (j : ℕ) : 0 ≤ Q.quditShadowCoeff j :=
  mul_nonneg (by positivity) (sum_nonneg fun v _ =>
    (Complex.nonneg_iff.1 (trace_quditShadowTerm_nonneg Q v)).1)

theorem ofReal_quditShadowCoeff (j : ℕ) :
    (Q.quditShadowCoeff j : ℂ) = (finrank ℂ Q : ℂ)⁻¹ *
      ∑ v : Symp ι (ZMod d) with Symp.weight v = j,
        (sigma v * Q.projMatrix * (sigma v)ᴴ * reduction Q.projMatrix).trace := by
  simp only [quditShadowCoeff, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_sum, Complex.ofReal_re_of_nonneg (trace_quditShadowTerm_nonneg Q _)]

/-- **The qudit shadow identity** (Rains; Gottesman, Theorem 7.9 (b), for qudits):
`dⁿ Sh_j = K ∑_{i ≤ n} (-1)^i (d - 1)^{n - i} K_j(i) A_i`, with the Krawtchouk polynomials of
the alphabet of `d²` letters. -/
theorem quditShadow_macWilliams (j : ℕ) :
    (d : ℝ) ^ Fintype.card ι * Q.quditShadowCoeff j =
      (finrank ℂ Q : ℝ) * ∑ i ∈ range (Fintype.card ι + 1),
        (-1 : ℝ) ^ i * ((d : ℝ) - 1) ^ (Fintype.card ι - i) *
          (krawtchouk (d ^ 2 - 1) (Fintype.card ι) j i : ℝ) * Q.quditWeightCoeff i := by
  apply Complex.ofReal_injective
  push_cast
  rw [ofReal_quditShadowCoeff, sum_weight_trace_sigma_mul_mul_conjTranspose_mul,
    QuditPauli.sum_eq_sum_range_sum_weight]
  have hterm : ∀ i ∈ range (Fintype.card ι + 1),
      ∑ u : Symp ι (ZMod d) with Symp.weight u = i,
        (krawtchouk (d ^ 2 - 1) (Fintype.card ι) j (Symp.weight u) : ℂ) *
          ((sigma u)ᴴ * Q.projMatrix).trace * (sigma u * reduction Q.projMatrix).trace =
      (krawtchouk (d ^ 2 - 1) (Fintype.card ι) j i : ℂ) *
        ((-1) ^ i * ((d : ℂ) - 1) ^ (Fintype.card ι - i)) *
          ((finrank ℂ Q : ℂ) ^ 2 * (Q.quditWeightCoeff i : ℂ)) := by
    intro i _
    rw [← sum_quditTrace_mul_trace_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [trace_sigma_mul_reduction, eigen, (Finset.mem_filter.1 hu).2]
    ring
  rw [Finset.sum_congr rfl hterm]
  have hd : (d : ℂ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne d))
  rcases eq_or_ne (finrank ℂ Q : ℂ) 0 with h | h
  · simp [h]
  · field_simp
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The qudit shadow inequalities as linear constraints on the weight distribution**: for a
nonzero code, `∑_{i ≤ n} (-1)^i (d - 1)^{n - i} K_j(i) A_i ≥ 0` for every `j`. Together with
the constraints of `QCode.not_distGE_of_quditLP` this is the qudit linear program with shadow
(Rains). -/
theorem quditShadow_lp (hQ : Q ≠ ⊥) (j : ℕ) :
    0 ≤ ∑ i ∈ range (Fintype.card ι + 1),
      (-1 : ℝ) ^ i * ((d : ℝ) - 1) ^ (Fintype.card ι - i) *
        (krawtchouk (d ^ 2 - 1) (Fintype.card ι) j i : ℝ) * Q.quditWeightCoeff i := by
  have hK : (0 : ℝ) < finrank ℂ Q := by
    exact_mod_cast Nat.pos_of_ne_zero fun h => hQ (Submodule.finrank_eq_zero.1 h)
  have hpos : 0 ≤ (d : ℝ) ^ Fintype.card ι * Q.quditShadowCoeff j :=
    mul_nonneg (by positivity) (Q.quditShadowCoeff_nonneg j)
  rw [Q.quditShadow_macWilliams j] at hpos
  exact (mul_nonneg_iff_of_pos_left hK).1 hpos

end QCode

end QuditShadowInequality
