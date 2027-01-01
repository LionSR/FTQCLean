/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Limits.CodeBounds.CovariantCriterion

/-!
# No perfect covariant code for `n` dephased qubits with `H = ∑ᵢ (Zᵢ + Xᵢ)`

This extends `CovariantHKS.no_perfect_covariant_code` from one qubit to `n` qubits. The noise is
independent dephasing `ρ ↦ (1 - p) ρ + p Z ρ Z` on each qubit (`0 < p < 1`), with Kraus operators
`⊗ⱼ K_{e j}`, and the physical Hamiltonian is `H = ∑ᵢ (Zᵢ + Xᵢ)`. The HKS condition of Zhou, Liu
and Jiang (arXiv:2005.11918, Theorem 1) fails here, since the Kraus span is spanned by products of
`I` and `Z`, which have no `X` component. Nevertheless no perfectly correctable covariant code
exists, for any noiseless ancilla (`CovariantHKS.NCopy.no_perfect_covariant_code_nCopy`). This
answers the question of the paper's Conclusion, whether the HKS condition is necessary, for this
many-qubit family as well; the failure of the HKS condition is argued above, not formalized.

## Proof

By `CovariantHKS.hasPerfectCovariantCode_iff` it suffices to show that the noise distinguishes any
two eigenspaces of `H` with different eigenvalues. The observable `M = ∑ᵢ Zᵢ` lies in the Kraus span
(`CovariantHKS.NCopy.site_pZ_mem`). Write `Zᵢ = (hᵢ + kᵢ) / 2` with `hᵢ = Zᵢ + Xᵢ`,
`kᵢ = Zᵢ - Xᵢ`. Since `hᵢ² = 2`, `hᵢ kᵢ = -kᵢ hᵢ`, and `kᵢ` commutes with the other `hⱼ`,
`kᵢ = [H, hᵢ kᵢ] / 4`, and a commutator with `H` has zero expectation in an eigenstate of `H`.
Hence the expectation of `M` in a state supported in the eigenspace of eigenvalue `l` is `l / 2`
(`CovariantHKS.NCopy.trace_sum_pZ_mul`), which separates different eigenvalues.

## Scope

The ancilla is noiseless, as in `CovariantHKS.HasPerfectCovariantCode`. Only exact correction is
treated.
-/

open Matrix
open scoped ComplexOrder

namespace CovariantHKS

namespace NCopy

variable {D : Type} [Fintype D] {n : ℕ}

/-- The tensor product `⊗ⱼ A j` on `n` sites, as a matrix on `Fin n → D`. -/
def prodOp (A : Fin n → Matrix D D ℂ) : Matrix (Fin n → D) (Fin n → D) ℂ :=
  of fun x y => ∏ j, A j (x j) (y j)

theorem prodOp_mul (A B : Fin n → Matrix D D ℂ) :
    prodOp A * prodOp B = prodOp fun j => A j * B j := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [prodOp, of_apply, Matrix.mul_apply]
  symm
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp [Finset.prod_mul_distrib]

omit [Fintype D] in
theorem conjTranspose_prodOp (A : Fin n → Matrix D D ℂ) :
    (prodOp A)ᴴ = prodOp fun j => (A j)ᴴ := by
  ext x y
  simp [prodOp, conjTranspose_apply]

omit [Fintype D] in
theorem prodOp_smul (c : Fin n → ℂ) (A : Fin n → Matrix D D ℂ) :
    (prodOp fun j => c j • A j) = (∏ j, c j) • prodOp A := by
  ext x y
  simp [prodOp, Finset.prod_mul_distrib]

variable [DecidableEq D]

/-- The operator `A` acting on site `i`, the identity on the other sites. -/
def site (i : Fin n) (A : Matrix D D ℂ) : Matrix (Fin n → D) (Fin n → D) ℂ :=
  prodOp (Function.update 1 i A)

omit [Fintype D] in
theorem site_apply (i : Fin n) (A : Matrix D D ℂ) (x y : Fin n → D) :
    site i A x y = A (x i) (y i) * ∏ j ∈ Finset.univ.erase i, (1 : Matrix D D ℂ) (x j) (y j) := by
  rw [site, prodOp, of_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rfl

omit [Fintype D] in
theorem site_add (i : Fin n) (A B : Matrix D D ℂ) : site i (A + B) = site i A + site i B := by
  ext x y
  simp only [site_apply, Matrix.add_apply, add_mul]

omit [Fintype D] in
theorem site_smul (i : Fin n) (c : ℂ) (A : Matrix D D ℂ) : site i (c • A) = c • site i A := by
  ext x y
  simp only [site_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

theorem site_mul_site (i : Fin n) (A B : Matrix D D ℂ) : site i A * site i B = site i (A * B) := by
  rw [site, site, site, prodOp_mul]
  congr 1
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [Function.update_of_ne h]

theorem site_mul_site_of_ne {i j : Fin n} (hij : i ≠ j) (A B : Matrix D D ℂ) :
    site i A * site j B = site j B * site i A := by
  rw [site, site, prodOp_mul, prodOp_mul]
  congr 1
  funext k
  by_cases hi : k = i
  · subst hi; simp [Function.update_of_ne hij]
  · by_cases hj : k = j
    · subst hj; simp [Function.update_of_ne hi]
    · simp [Function.update_of_ne hi, Function.update_of_ne hj]

omit [Fintype D] in
theorem conjTranspose_site (i : Fin n) (A : Matrix D D ℂ) : (site i A)ᴴ = site i Aᴴ := by
  rw [site, site, conjTranspose_prodOp]
  congr 1
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [Function.update_of_ne h]

/-! ## Traces against eigenstates -/

section General

variable {S ι : Type} [Fintype S]

/-- A commutator `[H, X]` has zero expectation in a state supported in an eigenspace of the
Hermitian matrix `H`. -/
theorem trace_commutator_mul_eq_zero {H X ρ : Matrix S S ℂ} {l : ℝ} (hH : H.IsHermitian)
    (hρ : ρ.IsHermitian) (h : H * ρ = (l : ℂ) • ρ) : ((H * X - X * H) * ρ).trace = 0 := by
  have h' : ρ * H = (l : ℂ) • ρ := by
    have := congrArg conjTranspose h
    rw [conjTranspose_mul, hH.eq, hρ.eq, conjTranspose_smul, hρ.eq] at this
    simpa using this
  rw [Matrix.sub_mul, trace_sub, Matrix.mul_assoc, trace_mul_comm H, Matrix.mul_assoc, h',
    Matrix.mul_assoc, h, sub_self]

/-- Two states on which every `K_aᴴ K_b` has the same expectation give every element of the span
of the `K_aᴴ K_b` the same expectation. -/
theorem trace_eq_of_mem_span {K : ι → Matrix S S ℂ} {ρ σ : Matrix S S ℂ}
    (hK : ∀ a b, ((K a)ᴴ * K b * ρ).trace = ((K a)ᴴ * K b * σ).trace) (M : Matrix S S ℂ)
    (hM : M ∈ Submodule.span ℂ (Set.range fun q : ι × ι => (K q.1)ᴴ * K q.2)) :
    (M * ρ).trace = (M * σ).trace := by
  induction hM using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨a, b⟩, rfl⟩ := hx
    exact hK a b
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.add_mul, Matrix.add_mul, trace_add, trace_add, hx, hy]
  | smul c x _ hx => rw [Matrix.smul_mul, Matrix.smul_mul, trace_smul, trace_smul, hx]

end General

/-! ## `n` qubits with independent dephasing -/

/-- The physical Hamiltonian `H = ∑ᵢ (Zᵢ + Xᵢ)` on `n` qubits. -/
def hamiltonian (n : ℕ) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ := ∑ i, site i hS

/-- The Kraus operators `⊗ⱼ K_{e j}` of independent dephasing `ρ ↦ (1 - p) ρ + p Z ρ Z` on each of
`n` qubits. -/
noncomputable def krausN (n : ℕ) (p : ℝ) (e : Fin n → Fin 2) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  prodOp fun j => kraus p (e j)

theorem hamiltonian_isHermitian : (hamiltonian n).IsHermitian := by
  simp [IsHermitian, hamiltonian, conjTranspose_sum, conjTranspose_site, hS_conjTranspose]

theorem commutator_site (i : Fin n) :
    hamiltonian n * site i (hS * kS) - site i (hS * kS) * hamiltonian n =
      (4 : ℂ) • site i kS := by
  have hkh : kS * hS = -(hS * kS) := by
    rw [eq_neg_iff_add_eq_zero, add_comm, hS_mul_kS_add]
  rw [hamiltonian, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single i]
  · rw [site_mul_site, site_mul_site, ← Matrix.mul_assoc, hS_mul_hS, Matrix.mul_assoc, hkh,
      Matrix.mul_neg, ← Matrix.mul_assoc, hS_mul_hS, Matrix.smul_mul, Matrix.one_mul,
      ← neg_smul, site_smul, site_smul, ← sub_smul]
    norm_num
  · intro j _ hj
    rw [site_mul_site_of_ne hj, sub_self]
  · simp

/-- **The expectation of `∑ᵢ Zᵢ` in an eigenstate of `H = ∑ᵢ (Zᵢ + Xᵢ)` with eigenvalue `l` is
`l / 2`.** -/
theorem trace_sum_pZ_mul {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} {l : ℝ}
    (hρ : ρ.IsHermitian) (h : hamiltonian n * ρ = (l : ℂ) • ρ) :
    ((∑ i, site i FinTwo.pauliZ) * ρ).trace = (l / 2 : ℂ) * ρ.trace := by
  have hz (i : Fin n) : site i FinTwo.pauliZ = (1 / 2 : ℂ) • site i hS +
      (1 / 8 : ℂ) • (hamiltonian n * site i (hS * kS) - site i (hS * kS) * hamiltonian n) := by
    rw [commutator_site, pZ_eq, site_smul, site_add, smul_add, smul_smul]
    norm_num
  have hc : ((∑ i, (hamiltonian n * site i (hS * kS) - site i (hS * kS) * hamiltonian n)) *
      ρ).trace = 0 := by
    rw [Finset.sum_mul, trace_sum]
    exact Finset.sum_eq_zero fun i _ => trace_commutator_mul_eq_zero hamiltonian_isHermitian hρ h
  rw [Finset.sum_congr rfl fun i _ => hz i, Finset.sum_add_distrib, ← Finset.smul_sum,
    ← Finset.smul_sum, Matrix.add_mul, trace_add, Matrix.smul_mul, Matrix.smul_mul, trace_smul,
    trace_smul, hc, ← hamiltonian, h, trace_smul]
  simp only [smul_eq_mul, mul_zero, add_zero]
  ring

/-- `Zᵢ` lies in the Kraus span of independent dephasing. -/
theorem site_pZ_mem {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (i : Fin n) :
    site i FinTwo.pauliZ ∈ Submodule.span ℂ
      (Set.range fun q : (Fin n → Fin 2) × (Fin n → Fin 2) =>
        (krausN n p q.1)ᴴ * krausN n p q.2) := by
  set c : Fin n → ℂ := fun j => if j = i then (Real.sqrt (1 - p) : ℂ) * Real.sqrt p
    else (Real.sqrt (1 - p) : ℂ) * Real.sqrt (1 - p) with hc
  have hprod : (krausN n p 0)ᴴ * krausN n p (Function.update 0 i 1)
      = (∏ j, c j) • site i FinTwo.pauliZ := by
    rw [krausN, krausN, conjTranspose_prodOp, prodOp_mul, site, ← prodOp_smul]
    congr 1
    funext j
    by_cases h : j = i
    · subst h
      ext a b
      simp [hc, kraus]
      ring
    · ext a b
      simp [hc, kraus, h]
      ring
  have hne : (∏ j, c j) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j _
    have h1 : (Real.sqrt (1 - p) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (by linarith)).ne'
    have h2 : (Real.sqrt p : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hp0).ne'
    simp only [hc]
    split_ifs
    · exact mul_ne_zero h1 h2
    · exact mul_ne_zero h1 h1
  have hmem := Submodule.smul_mem _ (∏ j, c j)⁻¹
    (Submodule.subset_span ⟨(0, Function.update 0 i 1), rfl⟩ :
      (krausN n p 0)ᴴ * krausN n p (Function.update 0 i 1) ∈ Submodule.span ℂ
        (Set.range fun q : (Fin n → Fin 2) × (Fin n → Fin 2) =>
          (krausN n p q.1)ᴴ * krausN n p q.2))
  rwa [hprod, inv_smul_smul₀ hne] at hmem

/-- **No perfect covariant code for `n` qubits with independent dephasing and
`H = ∑ᵢ (Zᵢ + Xᵢ)`, even with a noiseless ancilla.** -/
theorem no_perfect_covariant_code_nCopy (n : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ¬ HasPerfectCovariantCode (hamiltonian n) (krausN n p) := by
  rw [hasPerfectCovariantCode_iff]
  rintro ⟨l, m, ρ, σ, hlm, hρ, hσ, hρ1, hσ1, hHρ, hHσ, hK⟩
  have h := trace_eq_of_mem_span hK _
    (Submodule.sum_mem (t := Finset.univ) _ fun i _ => site_pZ_mem (n := n) hp0 hp1 i)
  rw [trace_sum_pZ_mul hρ.isHermitian hHρ, trace_sum_pZ_mul hσ.isHermitian hHσ, hρ1, hσ1]
    at h
  apply hlm
  have h' : (l : ℂ) = m := by linear_combination 2 * h
  exact_mod_cast h'

end NCopy

end CovariantHKS
