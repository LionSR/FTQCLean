/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Pauli.Matrix.FinTwo
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The HKS condition is not necessary for the absence of perfect covariant codes

Zhou, Liu and Jiang (*New perspectives on covariant quantum error correction*, Quantum 5, 521
(2021), arXiv:2005.11918, Section "Metrological bound" and Conclusion) show that perfectly
error-correcting covariant codes do not exist when the physical Hamiltonian lies in the Kraus span
of the noise, `H_S ∈ span {K_iᴴ K_j}` (the HKS condition), and write: "it is not known, whether the
HKS
condition, which was shown to be sufficient for the non-existence of perfect covariant QEC codes, is
also necessary."

**Answer: it is not necessary.** For one qubit with dephasing noise `ρ ↦ (1 - p) ρ + p Z ρ Z`
(`0 < p < 1`) and physical Hamiltonian `H = Z + X`:

* the HKS condition fails: `Z + X ∉ span {I, Z}` (`CovariantHKS.hS_notMem_krausSpan`);
* still, no perfectly correctable code `V : L → ℂ² ⊗ A` is covariant for a logical Hamiltonian that
  is not a multiple of the identity, for any noiseless ancilla `A`
  (`CovariantHKS.no_perfect_covariant_code`).

Proof: a covariant code contains encoded eigenvectors of `H ⊗ I` for two different eigenvalues
`λ = ±√2`. Since `Z = H / 2 + (Z - X) / 2` and `Z - X` anticommutes with `H`, every unit eigenvector
`v` has `⟨v|Z|v⟩ = λ / 2` (`CovariantHKS.expect_Z_of_eigen`). The Knill–Laflamme condition for the
error `Z` needs the same value in all code states, a contradiction.

The same argument applies to `n` qubits with independent noise of this kind and `H = ∑ᵢ (Zᵢ + Xᵢ)`,
using `M = ∑ᵢ Zᵢ` in the Kraus span, whose compression to every eigenspace of `H` is a multiple
`λ / 2` of the identity. This extension is argued on paper, not formalized.

Conventions: covariance is stated with generators, `(H ⊗ I) V = V H_L`, which is equivalent to
`e^{-iθ(H ⊗ I)} V = V e^{-iθ H_L}` for all `θ`; perfect correctability is the Knill–Laflamme
condition `Vᴴ K_aᴴ K_b V ∝ I`.
-/

open Matrix
open scoped Kronecker

namespace CovariantHKS

/-- The physical Hamiltonian `H = Z + X`. -/
def hS : Matrix (Fin 2) (Fin 2) ℂ := FinTwo.pauliZ + FinTwo.pauliX

/-- `Z - X`, which anticommutes with `H`. -/
def kS : Matrix (Fin 2) (Fin 2) ℂ := FinTwo.pauliZ - FinTwo.pauliX

theorem hS_mul_kS_add : hS * kS + kS * hS = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hS, kS, FinTwo.pauliZ_eq,
    FinTwo.pauliX_eq]

theorem hS_mul_hS : hS * hS = (2 : ℂ) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hS, FinTwo.pauliZ_eq,
    FinTwo.pauliX_eq, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

theorem pZ_eq : FinTwo.pauliZ = (1 / 2 : ℂ) • (hS + kS) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hS, kS, FinTwo.pauliZ_eq,
    FinTwo.pauliX_eq] <;> ring

theorem hS_conjTranspose : hSᴴ = hS := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hS, FinTwo.pauliZ_eq,
    FinTwo.pauliX_eq]

/-! ## The physical system with a noiseless ancilla -/

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- `H ⊗ I` on the qubit and a noiseless ancilla `A`. -/
def H (A : Type*) [Fintype A] [DecidableEq A] : Matrix (Fin 2 × A) (Fin 2 × A) ℂ := hS ⊗ₖ 1

/-- `Z ⊗ I`. -/
def Z (A : Type*) [Fintype A] [DecidableEq A] : Matrix (Fin 2 × A) (Fin 2 × A) ℂ :=
    FinTwo.pauliZ ⊗ₖ 1

/-- `(Z - X) ⊗ I`. -/
def K (A : Type*) [Fintype A] [DecidableEq A] : Matrix (Fin 2 × A) (Fin 2 × A) ℂ := kS ⊗ₖ 1

theorem H_mul_K_add : H A * K A + K A * H A = 0 := by
  rw [H, K, ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, ← add_kronecker, hS_mul_kS_add,
    zero_kronecker]

theorem H_mul_H : H A * H A = (2 : ℂ) • 1 := by
  rw [H, ← mul_kronecker_mul, one_mul, hS_mul_hS, smul_kronecker, one_kronecker_one]

theorem Z_eq : Z A = (1 / 2 : ℂ) • (H A + K A) := by
  rw [Z, H, K, pZ_eq, smul_kronecker, add_kronecker]

theorem H_conjTranspose : (H A)ᴴ = H A := by
  rw [H, conjTranspose_kronecker, hS_conjTranspose, conjTranspose_one]

/-- **The key identity.** A unit eigenvector `v` of `H ⊗ I` has eigenvalue `±√2` and
`⟨v|Z ⊗ I|v⟩ = λ / 2`: the part `(Z - X) ⊗ I` of `Z ⊗ I` anticommutes with `H ⊗ I` and has zero
expectation in its eigenvectors. -/
theorem expect_Z_of_eigen {v : Fin 2 × A → ℂ} {l : ℂ} (hv : H A *ᵥ v = l • v)
    (hn : star v ⬝ᵥ v = 1) : star v ⬝ᵥ (Z A *ᵥ v) = l / 2 := by
  have hl2 : l * l = 2 := by
    have h1 : H A *ᵥ (H A *ᵥ v) = (l * l) • v := by rw [hv, mulVec_smul, hv, smul_smul]
    rw [mulVec_mulVec, H_mul_H, smul_mulVec, one_mulVec] at h1
    have h2 := congrArg (fun w => star v ⬝ᵥ w) h1
    simp only [dotProduct_smul, hn, smul_eq_mul, mul_one] at h2
    exact h2.symm
  have hre : l + star l ≠ 0 := by
    have : l = (Real.sqrt 2 : ℂ) ∨ l = -(Real.sqrt 2 : ℂ) := by
      have hs : ((Real.sqrt 2 : ℝ) : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      have : (l - Real.sqrt 2) * (l + Real.sqrt 2) = 0 := by linear_combination hl2 - hs
      rcases mul_eq_zero.1 this with h | h
      · left; linear_combination h
      · right; linear_combination h
    have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    rcases this with rfl | rfl
    · rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_add]
      exact_mod_cast (by linarith : Real.sqrt 2 + Real.sqrt 2 ≠ 0)
    · rw [Complex.star_def, map_neg, Complex.conj_ofReal, ← neg_add, neg_ne_zero,
        ← Complex.ofReal_add]
      exact_mod_cast (by linarith : Real.sqrt 2 + Real.sqrt 2 ≠ 0)
  -- `⟨v|K v⟩ = 0`
  set k := star v ⬝ᵥ (K A *ᵥ v)
  have hk : (l + star l) * k = 0 := by
    have h0 := congrArg (fun M => star v ⬝ᵥ (M *ᵥ v)) H_mul_K_add
    simp only [zero_mulVec, dotProduct_zero, add_mulVec, dotProduct_add] at h0
    rw [← mulVec_mulVec, ← mulVec_mulVec, hv, mulVec_smul, dotProduct_smul] at h0
    have h3 : star v ⬝ᵥ (H A *ᵥ (K A *ᵥ v)) = star l * k := by
      rw [dotProduct_mulVec, ← H_conjTranspose, ← star_mulVec, hv, star_smul,
        smul_dotProduct]
      rfl
    rw [h3] at h0
    simp only [smul_eq_mul] at h0
    linear_combination h0
  have hk0 : k = 0 := (mul_eq_zero.1 hk).resolve_left hre
  have hk0' : star v ⬝ᵥ (K A *ᵥ v) = 0 := hk0
  rw [Z_eq, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, hv, dotProduct_smul,
    hn, hk0']
  simp only [smul_eq_mul]
  ring

/-! ## The noise and the failure of the HKS condition -/

/-- The Kraus operators `√(1 - p) I` and `√p Z` of dephasing along `Z` with probability `p`. -/
noncomputable def kraus (p : ℝ) : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![(Real.sqrt (1 - p) : ℂ) • 1, (Real.sqrt p : ℂ) • FinTwo.pauliZ]

/-- The Kraus span `span {K_aᴴ K_b}` of the dephasing channel. -/
noncomputable def krausSpan (p : ℝ) : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
  Submodule.span ℂ (Set.range fun ab : Fin 2 × Fin 2 => (kraus p ab.1)ᴴ * kraus p ab.2)

/-- The matrices with vanishing `(0, 1)` entry. -/
def offZero : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {M | M 0 1 = 0}
  add_mem' {a b} ha hb := by simp_all [Matrix.add_apply]
  zero_mem' := rfl
  smul_mem' c a ha := by simp_all [Matrix.smul_apply]

/-- **The HKS condition fails**: `H = Z + X` is not in the Kraus span of dephasing. -/
theorem hS_notMem_krausSpan (p : ℝ) : hS ∉ krausSpan p := by
  have hle : krausSpan p ≤ offZero := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨a, b⟩, rfl⟩
    change (_ : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0
    fin_cases a <;> fin_cases b <;>
      simp [kraus, FinTwo.pauliZ_eq, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_smul]
  intro h
  have : hS 0 1 = 0 := hle h
  simp [hS, FinTwo.pauliZ_eq, FinTwo.pauliX_eq] at this

/-! ## No perfect covariant code -/

/-- A Hermitian matrix that is not a multiple of the identity has two different eigenvalues. -/
theorem exists_eigenvalues_ne {L : Type*} [Fintype L] [DecidableEq L] {M : Matrix L L ℂ}
    (hM : M.IsHermitian) (hne : ¬ ∃ c : ℂ, M = c • 1) :
    ∃ i j, hM.eigenvalues i ≠ hM.eigenvalues j := by
  by_contra h
  push Not at h
  apply hne
  rcases isEmpty_or_nonempty L with hL | ⟨⟨i0⟩⟩
  · exact ⟨0, Subsingleton.elim _ _⟩
  refine ⟨(hM.eigenvalues i0 : ℂ), ?_⟩
  have hd : diagonal (RCLike.ofReal ∘ hM.eigenvalues) =
      (hM.eigenvalues i0 : ℂ) • (1 : Matrix L L ℂ) := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp [h a i0]
    · simp [hab]
  have hs := hM.spectral_theorem
  rw [hd] at hs
  exact hs.trans (by rw [map_smul, map_one])

/-- **No perfect covariant code for dephasing and `H = Z + X`, even with a noiseless ancilla.**
Let `V : L → ℂ² ⊗ A` be an isometric encoding (`Vᴴ V = 1`) that is covariant (`(H ⊗ I) V = V H_L`)
for a logical Hamiltonian `H_L` that is not a multiple of the identity. If the Knill–Laflamme
conditions hold for the Kraus operators `√(1 - p) I`, `√p Z` (`0 < p < 1`), acting on the qubit,
we reach a contradiction. -/
theorem no_perfect_covariant_code {L : Type*} [Fintype L] [DecidableEq L] {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (V : Matrix (Fin 2 × A) L ℂ) (hV : Vᴴ * V = 1) {HL : Matrix L L ℂ}
    (hHL : HL.IsHermitian) (hnt : ¬ ∃ c : ℂ, HL = c • 1) (hcov : H A * V = V * HL)
    (hKL : ∀ a b : Fin 2, ∃ α : ℂ, Vᴴ * (((kraus p a)ᴴ * kraus p b) ⊗ₖ (1 : Matrix A A ℂ)) * V =
      α • (1 : Matrix L L ℂ)) : False := by
  obtain ⟨i, j, hij⟩ := exists_eigenvalues_ne hHL hnt
  -- the Knill–Laflamme condition for `Z ⊗ I`
  obtain ⟨α, hα⟩ := hKL 0 1
  have hprod : (kraus p 0)ᴴ * kraus p 1 =
      ((Real.sqrt (1 - p) * Real.sqrt p : ℝ) : ℂ) • FinTwo.pauliZ := by
    simp only [kraus, Matrix.cons_val_zero, Matrix.cons_val_one, conjTranspose_smul,
      conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    congr 1
    simp [Complex.ofReal_mul, mul_comm]
  have hc : ((Real.sqrt (1 - p) * Real.sqrt p : ℝ) : ℂ) ≠ 0 := by
    have : 0 < Real.sqrt (1 - p) * Real.sqrt p :=
      mul_pos (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_pos.2 hp0)
    exact_mod_cast this.ne'
  set γ : ℂ := ((Real.sqrt (1 - p) * Real.sqrt p : ℝ) : ℂ)
  have hZ : Vᴴ * Z A * V = (α / γ) • (1 : Matrix L L ℂ) := by
    rw [hprod, smul_kronecker] at hα
    rw [Matrix.mul_smul, Matrix.smul_mul] at hα
    have : Vᴴ * Z A * V = γ⁻¹ • (γ • (Vᴴ * Z A * V)) := by
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [this, Z, hα, smul_smul, div_eq_inv_mul]
  -- the expectation of `Z ⊗ I` in an encoded eigenvector
  have hexp (m : L) : (hHL.eigenvalues m : ℂ) / 2 = α / γ := by
    set u : L → ℂ := ⇑(hHL.eigenvectorBasis m)
    have hu : HL *ᵥ u = (hHL.eigenvalues m : ℂ) • u := by
      rw [hHL.mulVec_eigenvectorBasis, RCLike.real_smul_eq_coe_smul (K := ℂ)]
      rfl
    have hn : star u ⬝ᵥ u = 1 := by
      have h1 := orthonormal_iff_ite.1 hHL.eigenvectorBasis.orthonormal m m
      rw [ite_eq_left rfl, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
      exact h1
    have hcv : H A *ᵥ (V *ᵥ u) = (hHL.eigenvalues m : ℂ) • (V *ᵥ u) := by
      rw [mulVec_mulVec, hcov, ← mulVec_mulVec, hu, mulVec_smul]
    have hcn : star (V *ᵥ u) ⬝ᵥ (V *ᵥ u) = 1 := by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hV, one_mulVec, hn]
    have h1 := expect_Z_of_eigen hcv hcn
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hZ,
      smul_mulVec, one_mulVec, dotProduct_smul, hn, smul_eq_mul, mul_one] at h1
    exact h1.symm
  have := (hexp i).trans (hexp j).symm
  apply hij
  have h2 : (hHL.eigenvalues i : ℂ) = hHL.eigenvalues j := by linear_combination 2 * this
  exact_mod_cast h2

end CovariantHKS
