/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.DephasingStorage
import QICLean.Entropy.Relative.RelativeEntropyDataProcessing

/-!
# Three-nonzero-weight Pauli channels in the BGH depolarizing class

Ben-Or, Gottesman and Hassidim, *Quantum refrigerator*, arXiv:1301.1995, Section 4 (p. 6),
claim that for any unital qubit noise channel that contracts all three Bloch directions (the
depolarizing class), a computation on `n` qubits without fresh qubits lasts at most `O(log n)`
steps. Their proof sets `p = min(p_X, p_Y, p_Z)` and compares the channel with the depolarizing
channel `D_p`, which breaks down when one Pauli weight vanishes (e.g. `w_Y = 0` and
`w_0, w_X, w_Z > 0`), even though all three Bloch eigenvalues
`λ_X = w_0 + w_X - w_Y - w_Z`, `λ_Y = w_0 - w_X + w_Y - w_Z`, `λ_Z = w_0 - w_X - w_Y + w_Z`
have modulus strictly less than `1`.

This file resolves `docs/paper-gaps/bgh13_depolarizing_class.tex` by formalizing the repair of
`docs/new-results/bgh-dephasing.tex` (Theorem `thm:qubit`(4) and Remark `rem:gap`), covering
every Pauli channel in the depolarizing class:

1. **Bloch-contraction characterization (`blochContractive_iff_three_pos`)**: a Pauli channel
   `P(ρ) = w_0 ρ + w_X X ρ X + w_Y Y ρ Y + w_Z Z ρ Z` (`w_j ≥ 0`, `∑ w_j = 1`) satisfies
   `|λ_X| < 1 ∧ |λ_Y| < 1 ∧ |λ_Z| < 1` if and only if at least three of `w_0, w_X, w_Y, w_Z`
   are strictly positive.
2. **Berta–Christandl–Colbeck–Renes–Renner entropic uncertainty relation with quantum memory
   for qubit `X` and `Z` (`berta_eur_xz`)**: for every density matrix `τ` on `Fin 2 × β`,
   `log 2 + S(τ_B) + S(τ) ≤ S((E_X ⊗ id) τ) + S((E_Z ⊗ id) τ)`.
   The proof uses joint convexity and unitary invariance of quantum relative entropy
   (`convexOn_quantumRelativeEntropy_index`, `quantumRelativeEntropy_conj_unitary`) to obtain
   data processing under `E_X`, together with the pinching identity
   `D(τ ‖ (E_Z ⊗ id) τ) = S((E_Z ⊗ id) τ) - S(τ)` and `(E_X ∘ E_Z) ⊗ id = (I/2) ⊗ tr_A`, then
   passes from positive definite states to all positive semidefinite states via
   `tendsto_re_trace_perturbAffine_mul_log_perturbAffine`.
3. **Single-site entropy contraction (`stateEntropy_pauliChannel_ge_wY`,
   `stateEntropy_pauliChannel_ge_depolClassRate`)**: for any Pauli channel with `w_0, w_X, w_Z > 0`
   (including `w_Y = 0`) and `c = min(w_0, 2 w_X, 2 w_Z)`,
   `S((P ⊗ id) τ) - S(τ) ≥ c (log 2 - S(A | B)_τ)`.
   Symmetrically, conjugating by `I, X, Y, Z` covers whichever weight vanishes, yielding a
   strictly positive rate `depolClassRate w0 wX wY wZ > 0` for every Pauli channel in the
   depolarizing class.
4. **Exponential deficit decay and `O(log n / c)` storage bound (`deficit_pauliEvolve_le`,
   `deficit_pauliEvolve_le_wY`, `storage_time_lt_log_div`,
   `storage_time_lt_log_div_of_blochContractive`)**: on `n` qubits with an untouched reference
   `R` and arbitrary unitaries `U_t` between noise layers `P^{⊗ n}`, the entropy deficit
   `Δ(ρ) = n log 2 + S(R)_ρ - S(RC)_ρ` decays as `Δ(ρ_T) ≤ (1 - c)^T Δ(ρ_0)`, and any storage
   protocol with `S(R)_{ρ_0} ≥ log 2` whose decoded coherent information `I_c(R ⟩ Q)` remains
   strictly positive satisfies `T < log(n + 1) / c`.
5. **Complete 4-case Pauli-channel classification (Theorem `thm:qubit` of
   `docs/new-results/bgh-dephasing.tex`)**:
   * Case (1) (one nonzero weight, unitary channel): `storage_forever_one_weight_pauli` — unitaries
     `U_t = (σ^{⊗ n})ᴴ` invert the noise at every step, preserving `ρ₀` forever.
   * Case (2) (two nonzero weights, `w_min = dephasingWeight w0 wX wY wZ ∈ (0, 1/2]`):
     `exists_unitary_conj_qdeph_of_two_pos` conjugates `P` into `qdeph (1 - 2 w_min)`, and
     `storage_bound_two_weight_pauli` proves `(1 + 2 w_min T) I_c(R⟩Q) ≤ n log 2 - S(ρ₀)` (with
     the Lean-proved `2 w_min` constant).
   * Cases (3)–(4) (three or four nonzero weights): `storage_time_lt_log_div_of_blochContractive`.
   * Combined in `pauliChannel_classification`.
-/

open Matrix Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

namespace PauliThreeWeightDecay

open EntropyFresh DephasingStorage TNLean.RelativeEntropyConvexity

/-! ### Pauli channels and Bloch eigenvalues -/

section PauliChannel

/-- Conjugation by a fixed matrix `U` as a linear map `X ↦ U X Uᴴ`. -/
noncomputable def conjMap {α : Type*} [Fintype α] (U : Matrix α α ℂ) :
    Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ where
  toFun X := U * X * Uᴴ
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem conjMap_apply {α : Type*} [Fintype α] (U X : Matrix α α ℂ) :
    conjMap U X = U * X * Uᴴ := rfl

theorem isKrausCP_conjMap {α : Type*} [Fintype α] [DecidableEq α] (U : Matrix α α ℂ) :
    IsKrausCP (conjMap U) :=
  ⟨1, fun _ => U, fun X => by simp [conjMap_apply]⟩

theorem trace_conjMap {α : Type*} [Fintype α] [DecidableEq α] {U : Matrix α α ℂ}
    (hU : Uᴴ * U = 1) (X : Matrix α α ℂ) : (conjMap U X).trace = X.trace := by
  rw [conjMap_apply, trace_mul_cycle, hU, Matrix.one_mul]

/-- The single-qubit Pauli channel
`X ↦ w0 X + wX (X_p X X_p) + wY (Y_p X Y_p) + wZ (Z_p X Z_p)`. -/
noncomputable def pauliChannel (w0 wX wY wZ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  (w0 : ℂ) • LinearMap.id + (wX : ℂ) • conjMap FinTwo.pauliX +
    (wY : ℂ) • conjMap FinTwo.pauliY + (wZ : ℂ) • conjMap FinTwo.pauliZ

theorem pauliChannel_apply (w0 wX wY wZ : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliChannel w0 wX wY wZ M =
      (w0 : ℂ) • M + (wX : ℂ) • (FinTwo.pauliX * M * FinTwo.pauliXᴴ) +
        (wY : ℂ) • (FinTwo.pauliY * M * FinTwo.pauliYᴴ) +
          (wZ : ℂ) • (FinTwo.pauliZ * M * FinTwo.pauliZᴴ) := rfl

theorem pauliChannel_one (w0 wX wY wZ : ℝ) (hsum : w0 + wX + wY + wZ = 1) :
    pauliChannel w0 wX wY wZ 1 = 1 := by
  rw [pauliChannel_apply, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one,
    pX_herm.eq, pY_herm.eq, pZ_herm.eq, FinTwo.pauliX_mul_self, FinTwo.pauliY_mul_self,
    FinTwo.pauliZ_mul_self,
    ← add_smul, ← add_smul, ← add_smul]
  have h : (w0 : ℂ) + (wX : ℂ) + (wY : ℂ) + (wZ : ℂ) = 1 := by exact_mod_cast hsum
  rw [h, one_smul]

theorem trace_pauliChannel {w0 wX wY wZ : ℝ} (hsum : w0 + wX + wY + wZ = 1)
    (M : Matrix (Fin 2) (Fin 2) ℂ) : (pauliChannel w0 wX wY wZ M).trace = M.trace := by
  rw [pauliChannel_apply, trace_add, trace_add, trace_add,
    trace_smul, trace_smul, trace_smul, trace_smul,
    trace_mul_cycle, FinTwo.pauliX_conjTranspose_mul_self, Matrix.one_mul,
    trace_mul_cycle, FinTwo.pauliY_conjTranspose_mul_self, Matrix.one_mul,
    trace_mul_cycle, FinTwo.pauliZ_conjTranspose_mul_self, Matrix.one_mul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have h : (w0 : ℂ) + (wX : ℂ) + (wY : ℂ) + (wZ : ℂ) = 1 := by exact_mod_cast hsum
  calc (w0 : ℂ) * M.trace + (wX : ℂ) * M.trace + (wY : ℂ) * M.trace + (wZ : ℂ) * M.trace
      = ((w0 : ℂ) + (wX : ℂ) + (wY : ℂ) + (wZ : ℂ)) * M.trace := by ring
    _ = M.trace := by rw [h, one_mul]

theorem isKrausCPTP_pauliChannel {w0 wX wY wZ : ℝ}
    (h0 : 0 ≤ w0) (hX : 0 ≤ wX) (hY : 0 ≤ wY) (hZ : 0 ≤ wZ)
    (hsum : w0 + wX + wY + wZ = 1) :
    IsKrausCPTP (pauliChannel w0 wX wY wZ) := by
  refine isKrausCPTP_of_isKrausCP_trace_preserving ?_ (trace_pauliChannel hsum)
  exact (((isKrausCPTP_id.isKrausCP.nonneg_smul h0).add
    ((isKrausCP_conjMap FinTwo.pauliX).nonneg_smul hX)).add
    ((isKrausCP_conjMap FinTwo.pauliY).nonneg_smul hY)).add
    ((isKrausCP_conjMap FinTwo.pauliZ).nonneg_smul hZ)

/-- The Bloch `X`-eigenvalue `w0 + wX - wY - wZ` of a Pauli channel. -/
def blochX (w0 wX wY wZ : ℝ) : ℝ := w0 + wX - wY - wZ
/-- The Bloch `Y`-eigenvalue `w0 - wX + wY - wZ` of a Pauli channel. -/
def blochY (w0 wX wY wZ : ℝ) : ℝ := w0 - wX + wY - wZ
/-- The Bloch `Z`-eigenvalue `w0 - wX - wY + wZ` of a Pauli channel. -/
def blochZ (w0 wX wY wZ : ℝ) : ℝ := w0 - wX - wY + wZ

theorem pauliChannel_pX (w0 wX wY wZ : ℝ) :
    pauliChannel w0 wX wY wZ FinTwo.pauliX = (blochX w0 wX wY wZ : ℂ) • FinTwo.pauliX := by
  rw [pauliChannel_apply, blochX, pX_herm.eq, pY_herm.eq, pZ_herm.eq, FinTwo.pauliX_eq,
    FinTwo.pauliY_eq, FinTwo.pauliZ_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Complex.ofReal_sub, Complex.ofReal_add] <;> ring

theorem pauliChannel_pY (w0 wX wY wZ : ℝ) :
    pauliChannel w0 wX wY wZ FinTwo.pauliY = (blochY w0 wX wY wZ : ℂ) • FinTwo.pauliY := by
  rw [pauliChannel_apply, blochY, pX_herm.eq, pY_herm.eq, pZ_herm.eq, FinTwo.pauliX_eq,
    FinTwo.pauliY_eq, FinTwo.pauliZ_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Complex.ofReal_sub, Complex.ofReal_add] <;> ring

theorem pauliChannel_pZ (w0 wX wY wZ : ℝ) :
    pauliChannel w0 wX wY wZ FinTwo.pauliZ = (blochZ w0 wX wY wZ : ℂ) • FinTwo.pauliZ := by
  rw [pauliChannel_apply, blochZ, pX_herm.eq, pY_herm.eq, pZ_herm.eq, FinTwo.pauliX_eq,
    FinTwo.pauliY_eq, FinTwo.pauliZ_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Complex.ofReal_sub, Complex.ofReal_add] <;> ring

/-- **Characterization of the BGH depolarizing class among Pauli channels**: a Pauli channel
strictly contracts all three Bloch directions (`|λ_X| < 1 ∧ |λ_Y| < 1 ∧ |λ_Z| < 1`) if and only
if at least three of its four weights `w0, wX, wY, wZ` are strictly positive. -/
theorem blochContractive_iff_three_pos {w0 wX wY wZ : ℝ}
    (h0 : 0 ≤ w0) (hX : 0 ≤ wX) (hY : 0 ≤ wY) (hZ : 0 ≤ wZ)
    (hsum : w0 + wX + wY + wZ = 1) :
    (|blochX w0 wX wY wZ| < 1 ∧ |blochY w0 wX wY wZ| < 1 ∧ |blochZ w0 wX wY wZ| < 1) ↔
      ((0 < w0 ∧ 0 < wX ∧ 0 < wZ) ∨ (0 < wX ∧ 0 < w0 ∧ 0 < wY) ∨
        (0 < wY ∧ 0 < wZ ∧ 0 < wX) ∨ (0 < wZ ∧ 0 < wY ∧ 0 < w0)) := by
  simp only [blochX, blochY, blochZ, abs_lt]
  constructor
  · rintro ⟨⟨hX1, hX2⟩, ⟨hY1, hY2⟩, ⟨hZ1, hZ2⟩⟩
    rcases h0.eq_or_lt with rfl | h0'
    · right; right; left; exact ⟨by linarith, by linarith, by linarith⟩
    rcases hX.eq_or_lt with rfl | hX'
    · right; right; right; exact ⟨by linarith, by linarith, h0'⟩
    rcases hY.eq_or_lt with rfl | hY'
    · left; exact ⟨h0', hX', by linarith⟩
    · right; left; exact ⟨hX', h0', hY'⟩
  · rintro (⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩) <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Complete dephasing in the `X` basis: `E_X(ρ) = ½ ρ + ½ X ρ X`. -/
noncomputable def dephX : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  pauliChannel (1 / 2) (1 / 2) 0 0

/-- Complete dephasing in the `Z` basis: `E_Z(ρ) = ½ ρ + ½ Z ρ Z`. -/
noncomputable def dephZ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  pauliChannel (1 / 2) 0 0 (1 / 2)

/-- Equal mixture of `X`- and `Z`-dephasing: `M(ρ) = ½ ρ + ¼ X ρ X + ¼ Z ρ Z = ½(E_X + E_Z)(ρ)`.
-/
noncomputable def halfDephXZ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  pauliChannel (1 / 2) (1 / 4) 0 (1 / 4)

theorem halfDephXZ_eq (M : Matrix (Fin 2) (Fin 2) ℂ) :
    halfDephXZ M = (1 / 2 : ℝ) • dephX M + (1 / 2 : ℝ) • dephZ M := by
  simp only [halfDephXZ, dephX, dephZ, pauliChannel_apply]
  ext i j
  simp [Complex.real_smul]
  ring

theorem trace_dephX (M : Matrix (Fin 2) (Fin 2) ℂ) : (dephX M).trace = M.trace :=
  trace_pauliChannel (by norm_num) M

theorem trace_dephZ (M : Matrix (Fin 2) (Fin 2) ℂ) : (dephZ M).trace = M.trace :=
  trace_pauliChannel (by norm_num) M

theorem trace_halfDephXZ (M : Matrix (Fin 2) (Fin 2) ℂ) : (halfDephXZ M).trace = M.trace :=
  trace_pauliChannel (by norm_num) M

theorem isKrausCPTP_dephX : IsKrausCPTP dephX :=
  isKrausCPTP_pauliChannel (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem isKrausCPTP_dephZ : IsKrausCPTP dephZ :=
  isKrausCPTP_pauliChannel (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem isKrausCPTP_halfDephXZ : IsKrausCPTP halfDephXZ :=
  isKrausCPTP_pauliChannel (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end PauliChannel

/-! ### Berta–Christandl–Colbeck–Renes–Renner entropic uncertainty relation for qubit `X` and `Z` -/

section BertaEUR

variable {β : Type*}

/-- Action of `U ⊗ I_β` on `Fin 2 × β`. -/
noncomputable def kronLeft [DecidableEq β] (U : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 × β) (Fin 2 × β) ℂ :=
  U ⊗ₖ (1 : Matrix β β ℂ)

theorem kronLeft_mem_unitary [Fintype β] [DecidableEq β] {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
    kronLeft (β := β) U ∈ unitary (Matrix (Fin 2 × β) (Fin 2 × β) ℂ) :=
  Matrix.kronecker_mem_unitary hU (Submonoid.one_mem _)

theorem pX_mem_unitary : FinTwo.pauliX ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Matrix.mem_unitaryGroup_iff']
  exact FinTwo.pauliX_conjTranspose_mul_self

theorem pY_mem_unitary : FinTwo.pauliY ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Matrix.mem_unitaryGroup_iff']
  exact FinTwo.pauliY_conjTranspose_mul_self

theorem pZ_mem_unitary : FinTwo.pauliZ ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Matrix.mem_unitaryGroup_iff']
  exact FinTwo.pauliZ_conjTranspose_mul_self

theorem tensorMapId_conjMap [Fintype β] [DecidableEq β] (U : Matrix (Fin 2) (Fin 2) ℂ)
    (X : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) :
    tensorMapId (conjMap U) X = kronLeft U * X * (kronLeft U)ᴴ := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  have h1 : ∀ c d, (kronLeft (β := β) U * X) (a, b) (c, d) =
      ∑ u : Fin 2, U a u * X (u, b) (c, d) := fun c d => by
    simp [kronLeft, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  have h2 : (kronLeft (β := β) U * X * (kronLeft (β := β) U)ᴴ) (a, b) (a', b') =
      ∑ v : Fin 2, (kronLeft (β := β) U * X) (a, b) (v, b') * star (U a' v) := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronLeft, conjTranspose_apply,
      kroneckerMap_apply, Matrix.one_apply, star_mul']
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_eq_single b']
    · simp
    · intro d _ hd; simp [Ne.symm hd]
    · intro h; exact absurd (Finset.mem_univ b') h
  rw [h2]
  simp only [h1, tensorMapId_apply, conjMap_apply, bipartiteSlice, Matrix.mul_apply,
    conjTranspose_apply, Finset.sum_mul]

theorem tensorMapId_pauliChannel [Fintype β] [DecidableEq β]
    (w0 wX wY wZ : ℝ) (X : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) :
    tensorMapId (pauliChannel w0 wX wY wZ) X =
      w0 • X + wX • (kronLeft FinTwo.pauliX * X * (kronLeft FinTwo.pauliX)ᴴ) +
        wY • (kronLeft FinTwo.pauliY * X * (kronLeft FinTwo.pauliY)ᴴ) +
        wZ • (kronLeft FinTwo.pauliZ * X * (kronLeft FinTwo.pauliZ)ᴴ) := by
  have hsmul : ∀ (a : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ),
      tensorMapId ((a : ℂ) • S) X = a • tensorMapId S X := fun a S => by
    ext ⟨i, j⟩ ⟨i', j'⟩
    simp [tensorMapId_apply, Complex.real_smul]
  have hadd : ∀ (S T : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ),
      tensorMapId (S + T) X = tensorMapId S X + tensorMapId T X := fun S T => by
    ext ⟨i, j⟩ ⟨i', j'⟩
    simp [tensorMapId_apply]
  have hid : tensorMapId (LinearMap.id : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] _) X = X := by
    ext ⟨i, j⟩ ⟨i', j'⟩; simp [tensorMapId_apply]
  rw [pauliChannel, hadd, hadd, hadd, hsmul, hsmul, hsmul, hsmul, hid,
    tensorMapId_conjMap, tensorMapId_conjMap, tensorMapId_conjMap]

theorem tensorMapId_pauliChannel_posSemidef [Finite β]
    {w0 wX wY wZ : ℝ} (h0 : 0 ≤ w0) (hX : 0 ≤ wX) (hY : 0 ≤ wY) (hZ : 0 ≤ wZ)
    {τ : Matrix (Fin 2 × β) (Fin 2 × β) ℂ} (hτ : τ.PosSemidef) :
    (tensorMapId (pauliChannel w0 wX wY wZ) τ).PosSemidef := by
  classical
  have := Fintype.ofFinite β
  rw [tensorMapId_pauliChannel]
  exact (((hτ.smul h0).add ((hτ.mul_mul_conjTranspose_same _).smul hX)).add
    ((hτ.mul_mul_conjTranspose_same _).smul hY)).add
    ((hτ.mul_mul_conjTranspose_same _).smul hZ)

theorem tensorMapId_dephX [Fintype β] [DecidableEq β] (X : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) :
    tensorMapId dephX X =
      (1 / 2 : ℝ) • X + (1 / 2 : ℝ) • (kronLeft FinTwo.pauliX * X * (kronLeft FinTwo.pauliX)ᴴ) := by
  rw [dephX, tensorMapId_pauliChannel]; simp

theorem tensorMapId_dephZ [Fintype β] [DecidableEq β] (X : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) :
    tensorMapId dephZ X =
      (1 / 2 : ℝ) • X + (1 / 2 : ℝ) • (kronLeft FinTwo.pauliZ * X * (kronLeft FinTwo.pauliZ)ᴴ) := by
  rw [dephZ, tensorMapId_pauliChannel]; simp

theorem tensorMapId_halfDephXZ (X : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) :
    tensorMapId halfDephXZ X =
      (1 / 2 : ℝ) • tensorMapId dephX X + (1 / 2 : ℝ) • tensorMapId dephZ X := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp only [tensorMapId_apply, halfDephXZ_eq, Matrix.add_apply, Matrix.smul_apply,
    Complex.real_smul]

/-- Composing complete `Z`-dephasing and complete `X`-dephasing completely depolarizes the qubit:
`(E_X ∘ E_Z ⊗ id) X = (I / 2) ⊗ tr_A X`. -/
theorem tensorMapId_dephX_dephZ (X : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) :
    tensorMapId dephX (tensorMapId dephZ X) = Matrix.maximallyMixedOn
      (dA := 2) ⊗ₖ partialTraceLeft X := by
  have hcomp : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, dephX (dephZ M) = replaceMap 2 1 M := by
    intro M
    have hZ : ∀ i j : Fin 2, (FinTwo.pauliZ * M * FinTwo.pauliZ) i j = if i
        = j then M i j else -M i j := by
      rw [pZ_eq_diagonal]
      intro i j; fin_cases i <;> fin_cases j <;> simp
    have hX : ∀ N : Matrix (Fin 2) (Fin 2) ℂ, ∀ i j : Fin 2,
        (FinTwo.pauliX * N * FinTwo.pauliX) i j = N (1 - i) (1 - j) := by
      intro N i j
      simp only [Matrix.mul_apply, FinTwo.pauliX_eq, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp
    have hdephZ : ∀ i j : Fin 2, (dephZ M) i j = if i = j then M i j else 0 := by
      intro i j
      rw [dephZ, pauliChannel_apply, pZ_herm.eq]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hZ, Complex.ofReal_zero,
        zero_mul, add_zero, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      split_ifs <;> ring
    ext i j
    rw [dephX, pauliChannel_apply, pX_herm.eq, replaceMap_apply]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hX, hdephZ, trace, Matrix.diag,
      Fin.sum_univ_two, Matrix.one_apply, Complex.ofReal_zero, zero_mul, add_zero,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, sub_self, zero_add]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have h1 : tensorMapId dephX (tensorMapId dephZ X) = tensorMapId (replaceMap 2 1) X := by
    ext ⟨i, b⟩ ⟨j, b'⟩
    have hslice : bipartiteSlice (tensorMapId dephZ X) b b' = dephZ (bipartiteSlice X b b') := by
      ext u v; rfl
    simp only [tensorMapId_apply, hslice, hcomp]
  rw [h1, tensorMapId_replaceMap]
  simp only [sub_self, Complex.ofReal_zero, zero_smul, zero_add, Matrix.maximallyMixedOn]
  rw [smul_kronecker]
  congr 1
  push_cast; norm_num

theorem kronLeft_pZ_conj_dephZ [Fintype β] [DecidableEq β]
    (X : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) :
    kronLeft FinTwo.pauliZ * tensorMapId dephZ X * (kronLeft FinTwo.pauliZ)ᴴ
      = tensorMapId dephZ X := by
  rw [← tensorMapId_conjMap]
  have h : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, conjMap FinTwo.pauliZ (dephZ M) = dephZ M := by
    intro M
    rw [conjMap_apply, dephZ, pauliChannel_apply, pZ_herm.eq]
    simp only [Complex.ofReal_zero, zero_smul, add_zero, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    have hsq : FinTwo.pauliZ * (FinTwo.pauliZ * M * FinTwo.pauliZ) * FinTwo.pauliZ = M := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, FinTwo.pauliZ_mul_self, Matrix.one_mul,
        Matrix.mul_assoc, FinTwo.pauliZ_mul_self, Matrix.mul_one]
    rw [hsq, add_comm]
  ext ⟨i, b⟩ ⟨j, b'⟩
  have hslice : bipartiteSlice (tensorMapId dephZ X) b b' = dephZ (bipartiteSlice X b b') := by
    ext u v; rfl
  simp only [tensorMapId_apply, hslice, h]

theorem tensorMapId_dephZ_posDef [Finite β]
    {τ : Matrix (Fin 2 × β) (Fin 2 × β) ℂ} (hτ : τ.PosDef) :
    (tensorMapId dephZ τ).PosDef := by
  classical
  have := Fintype.ofFinite β
  rw [tensorMapId_dephZ]
  let UZ : unitary (Matrix (Fin 2 × β) (Fin 2 × β) ℂ) :=
    ⟨kronLeft FinTwo.pauliZ, kronLeft_mem_unitary pZ_mem_unitary⟩
  have h2 : (kronLeft FinTwo.pauliZ * τ * (kronLeft FinTwo.pauliZ)ᴴ).PosDef := by
    simpa [UZ, Unitary.coe_star, star_eq_conjTranspose] using posDef_conj_unitary hτ UZ
  exact (hτ.smul (by norm_num)).add (h2.smul (by norm_num))

theorem tensorMapId_dephX_posDef [Finite β]
    {τ : Matrix (Fin 2 × β) (Fin 2 × β) ℂ} (hτ : τ.PosDef) :
    (tensorMapId dephX τ).PosDef := by
  classical
  have := Fintype.ofFinite β
  rw [tensorMapId_dephX]
  let UX : unitary (Matrix (Fin 2 × β) (Fin 2 × β) ℂ) :=
    ⟨kronLeft FinTwo.pauliX, kronLeft_mem_unitary pX_mem_unitary⟩
  have h2 : (kronLeft FinTwo.pauliX * τ * (kronLeft FinTwo.pauliX)ᴴ).PosDef := by
    simpa [UX, Unitary.coe_star, star_eq_conjTranspose] using posDef_conj_unitary hτ UX
  exact (hτ.smul (by norm_num)).add (h2.smul (by norm_num))

/-- Pinching identity for `E_Z`: for positive definite `τ`,
`D(τ ‖ (E_Z ⊗ id) τ) = S((E_Z ⊗ id) τ) - S(τ)`. -/
theorem quantumRelativeEntropy_dephZ_eq_sub [Fintype β] [DecidableEq β]
    {τ : Matrix (Fin 2 × β) (Fin 2 × β) ℂ} (hτ : τ.PosDef) :
    quantumRelativeEntropy τ (tensorMapId dephZ τ) =
      stateEntropy (tensorMapId dephZ τ) - stateEntropy τ := by
  set σ := tensorMapId dephZ τ with hσdef
  have hσ : σ.PosDef := tensorMapId_dephZ_posDef hτ
  let UZ : unitary (Matrix (Fin 2 × β) (Fin 2 × β) ℂ) :=
    ⟨kronLeft FinTwo.pauliZ, kronLeft_mem_unitary pZ_mem_unitary⟩
  have hUZ_star : (UZ : Matrix (Fin 2 × β) (Fin 2 × β) ℂ)ᴴ = (UZ : _) := by
    change (kronLeft FinTwo.pauliZ)ᴴ = kronLeft FinTwo.pauliZ
    rw [kronLeft, conjTranspose_kronecker, conjTranspose_one, pZ_herm.eq]
  have hUZ_log : (kronLeft FinTwo.pauliZ) * CFC.log σ * (kronLeft FinTwo.pauliZ)ᴴ = CFC.log σ := by
    have h := Matrix.log_conj_unitary hσ.isHermitian UZ
    simpa [UZ, Unitary.coe_star, star_eq_conjTranspose, hσdef, kronLeft_pZ_conj_dephZ] using h.symm
  have hZ_tr : (kronLeft FinTwo.pauliZ * τ * (kronLeft FinTwo.pauliZ)ᴴ * CFC.log σ).trace
      = (τ * CFC.log σ).trace := by
    calc (kronLeft FinTwo.pauliZ * τ * (kronLeft FinTwo.pauliZ)ᴴ * CFC.log σ).trace
        = (kronLeft FinTwo.pauliZ * (τ * ((kronLeft FinTwo.pauliZ)ᴴ * CFC.log σ))).trace := by
          simp only [Matrix.mul_assoc]
      _ = (τ * ((kronLeft FinTwo.pauliZ)ᴴ * CFC.log σ) * kronLeft FinTwo.pauliZ).trace :=
        trace_mul_comm _ _
      _ = (τ * ((kronLeft FinTwo.pauliZ)ᴴ * CFC.log σ * kronLeft FinTwo.pauliZ)).trace := by
          simp only [Matrix.mul_assoc]
      _ = (τ * (kronLeft FinTwo.pauliZ * CFC.log σ * (kronLeft FinTwo.pauliZ)ᴴ)).trace := by
        rw [hUZ_star]
      _ = (τ * CFC.log σ).trace := by rw [hUZ_log]
  have hσ_eq : σ = (1 / 2 : ℝ) • τ + (1 / 2 : ℝ) • (kronLeft FinTwo.pauliZ * τ
      * (kronLeft FinTwo.pauliZ)ᴴ) := by
    rw [hσdef, tensorMapId_dephZ]
  have hcross : (σ * CFC.log σ).trace = (τ * CFC.log σ).trace := by
    conv_lhs => arg 1; arg 1; rw [hσ_eq]
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
      trace_add, trace_smul, trace_smul, hZ_tr, ← add_smul]
    norm_num
  rw [quantumRelativeEntropy_eq_neg_entropy_sub_trace_mul_log hτ.isHermitian,
    stateEntropy_eq hσ.isHermitian, stateEntropy_eq hτ.isHermitian,
    vonNeumannEntropy_eq_neg_trace_mul_log hσ.isHermitian, ← hcross]
  ring

/-- Data processing of quantum relative entropy under `E_X ⊗ id` on positive definite matrices:
a direct two-point application of joint convexity (`convexOn_quantumRelativeEntropy_index`) and
unitary invariance (`quantumRelativeEntropy_conj_unitary`). -/
theorem quantumRelativeEntropy_dephX_le [Fintype β] [DecidableEq β]
    {ρ σ : Matrix (Fin 2 × β) (Fin 2 × β) ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    quantumRelativeEntropy (tensorMapId dephX ρ) (tensorMapId dephX σ) ≤
      quantumRelativeEntropy ρ σ := by
  let UX : unitary (Matrix (Fin 2 × β) (Fin 2 × β) ℂ) :=
    ⟨kronLeft FinTwo.pauliX, kronLeft_mem_unitary pX_mem_unitary⟩
  have hρX : (kronLeft FinTwo.pauliX * ρ * (kronLeft FinTwo.pauliX)ᴴ).PosDef := by
    simpa [UX, Unitary.coe_star, star_eq_conjTranspose] using posDef_conj_unitary hρ UX
  have hσX : (kronLeft FinTwo.pauliX * σ * (kronLeft FinTwo.pauliX)ᴴ).PosDef := by
    simpa [UX, Unitary.coe_star, star_eq_conjTranspose] using posDef_conj_unitary hσ UX
  have hmem1 : (ρ, σ) ∈ posDefSetN (Fin 2 × β) ×ˢ posDefSetN (Fin 2 × β) := ⟨hρ, hσ⟩
  have hmem2 : (kronLeft FinTwo.pauliX * ρ * (kronLeft FinTwo.pauliX)ᴴ,
      kronLeft FinTwo.pauliX * σ * (kronLeft FinTwo.pauliX)ᴴ) ∈
      posDefSetN (Fin 2 × β) ×ˢ posDefSetN (Fin 2 × β) := ⟨hρX, hσX⟩
  have hconv := (convexOn_quantumRelativeEntropy_index (N := Fin 2 × β)).2
    hmem1 hmem2 (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (by norm_num)
  have hinv : quantumRelativeEntropy (kronLeft FinTwo.pauliX * ρ * (kronLeft FinTwo.pauliX)ᴴ)
      (kronLeft FinTwo.pauliX * σ * (kronLeft FinTwo.pauliX)ᴴ) = quantumRelativeEntropy ρ σ := by
    simpa [UX, Unitary.coe_star, star_eq_conjTranspose] using
      quantumRelativeEntropy_conj_unitary hρ.isHermitian hσ.isHermitian UX
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hconv
  rw [← tensorMapId_dephX, ← tensorMapId_dephX, hinv] at hconv
  linarith

theorem partialTraceLeft_posDef {τ : Matrix (Fin 2 × β) (Fin 2 × β) ℂ} (hτ : τ.PosDef) :
    (partialTraceLeft τ).PosDef := by
  have heq : partialTraceLeft τ =
      ∑ a : Fin 2, τ.submatrix (fun b : β => (a, b)) (fun b => (a, b)) := by
    ext b1 b2; simp [partialTraceLeft_apply, Matrix.sum_apply]
  rw [heq]
  exact Matrix.posDef_sum Finset.univ_nonempty fun a _ =>
    hτ.submatrix (fun b1 b2 h => (Prod.ext_iff.mp h).2)

theorem trace_mul_one_kronecker [Fintype β] (ω : Matrix (Fin 2 × β) (Fin 2 × β) ℂ)
    (B : Matrix β β ℂ) :
    (ω * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ B)).trace = (partialTraceLeft ω * B).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, partialTraceLeft_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b1 _ => ?_
  have hinner : ∀ a : Fin 2,
      ∑ c : Fin 2, ∑ b2 : β, ω (a, b1) (c, b2) * ((if c = a then 1 else 0) * B b2 b1) =
        ∑ b2 : β, ω (a, b1) (a, b2) * B b2 b1 := fun a => by
    rw [Finset.sum_eq_single a]
    · simp
    · intro c _ hca; simp [hca]
    · intro h; exact absurd (Finset.mem_univ a) h
  simp_rw [hinner]
  exact Finset.sum_comm

/-- Relative entropy of a positive definite state `ω` on `Fin 2 × β` against `(I/2) ⊗ ω_B`. -/
theorem quantumRelativeEntropy_siteMixed_kronecker [Fintype β] [DecidableEq β]
    {ω : Matrix (Fin 2 × β) (Fin 2 × β) ℂ} (hω : ω.PosDef) (hω1 : ω.trace = 1) :
    quantumRelativeEntropy ω (Matrix.maximallyMixedOn (dA := 2) ⊗ₖ partialTraceLeft ω) =
      Real.log 2 + stateEntropy (partialTraceLeft ω) - stateEntropy ω := by
  have hB : (partialTraceLeft ω).PosDef := partialTraceLeft_posDef hω
  have hS : (Matrix.maximallyMixedOn (dA := 2)).PosDef := by
    have hEq : Matrix.maximallyMixedOn (dA := 2) = (2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [Matrix.maximallyMixedOn, ← Complex.coe_smul]; push_cast; rfl
    rw [hEq]
    exact Matrix.PosDef.one.smul (by norm_num)
  have hlog2 : CFC.log (Matrix.maximallyMixedOn (dA := 2)) =
      ((-Real.log 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hsm : Matrix.maximallyMixedOn (dA := 2) = algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) (
        (2 : ℝ)⁻¹) := by
      rw [Algebra.algebraMap_eq_smul_one, Matrix.maximallyMixedOn,
        ← Complex.coe_smul]; push_cast; rfl
    rw [hsm, CFC.log_algebraMap, Real.log_inv, Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
  rw [quantumRelativeEntropy_eq_neg_entropy_sub_trace_mul_log hω.isHermitian,
    Matrix.log_kronecker hS hB, hlog2, smul_kronecker, one_kronecker_one,
    Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, trace_add, trace_smul, hω1,
    trace_mul_one_kronecker, Complex.add_re, smul_eq_mul, mul_one, Complex.ofReal_re,
    stateEntropy_eq hω.isHermitian, stateEntropy_eq hB.isHermitian,
    vonNeumannEntropy_eq_neg_trace_mul_log hB.isHermitian]
  ring

theorem partialTraceLeft_tensorMapId_gen
    {T : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hT : ∀ Y, (T Y).trace = Y.trace) (X : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) :
    partialTraceLeft (tensorMapId T X) = partialTraceLeft X := by
  ext b1 b2
  have h := hT (bipartiteSlice X b1 b2)
  simp only [trace, Matrix.diag] at h
  simpa [bipartiteSlice, partialTraceLeft_apply] using h

/-- **Berta–Christandl–Colbeck–Renes–Renner entropic uncertainty relation with quantum memory**
for qubit `X` and `Z` on positive definite density matrices:
`log 2 + S(τ_B) + S(τ) ≤ S((E_X ⊗ id) τ) + S((E_Z ⊗ id) τ)`. -/
theorem berta_eur_xz_posDef [Fintype β] [DecidableEq β]
    {τ : Matrix (Fin 2 × β) (Fin 2 × β) ℂ} (hτ : τ.PosDef) (hτ1 : τ.trace = 1) :
    Real.log 2 + stateEntropy (partialTraceLeft τ) + stateEntropy τ ≤
      stateEntropy (tensorMapId dephX τ) + stateEntropy (tensorMapId dephZ τ) := by
  have h1 := quantumRelativeEntropy_dephX_le hτ (tensorMapId_dephZ_posDef hτ)
  rw [quantumRelativeEntropy_dephZ_eq_sub hτ, tensorMapId_dephX_dephZ] at h1
  have hXpd := tensorMapId_dephX_posDef hτ
  have hXpt : partialTraceLeft (tensorMapId dephX τ) = partialTraceLeft τ :=
    partialTraceLeft_tensorMapId_gen trace_dephX τ
  have hXtr : (tensorMapId dephX τ).trace = 1 := by
    rw [← trace_partialTraceLeft, hXpt, trace_partialTraceLeft, hτ1]
  rw [← hXpt, quantumRelativeEntropy_siteMixed_kronecker hXpd hXtr, hXpt] at h1
  linarith

private theorem tendsto_stateEntropy_regPerturbAffine {κ : Type*} [Fintype κ] [DecidableEq κ]
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {M : Matrix κ κ ℂ} (hM : M.PosSemidef) :
    Tendsto (fun ε : ℝ => stateEntropy (regPerturbAffine a b ε M))
      (𝓝[>] 0) (𝓝 (stateEntropy M)) := by
  have h := (tendsto_re_trace_perturbAffine_mul_log_perturbAffine ha hb hM (fun _ hv => hv)).neg
  have hcongr : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      -(Matrix.trace (regPerturbAffine a b ε M * CFC.log (regPerturbAffine a b ε M))).re =
        stateEntropy (regPerturbAffine a b ε M) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hpd := regPerturbAffine_posDef ha hb hε hM
    rw [stateEntropy_eq hpd.isHermitian, vonNeumannEntropy_eq_neg_trace_mul_log hpd.isHermitian]
  rw [stateEntropy_eq hM.isHermitian, vonNeumannEntropy_eq_neg_trace_mul_log hM.isHermitian]
  exact h.congr' hcongr

private theorem tensorMapId_pauliChannel_regPerturbAffine [DecidableEq β]
    {w0 wX wY wZ : ℝ} (hsum : w0 + wX + wY + wZ = 1) (a b ε : ℝ)
    (τ : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) :
    tensorMapId (pauliChannel w0 wX wY wZ) (regPerturbAffine a b ε τ) =
      regPerturbAffine a b ε (tensorMapId (pauliChannel w0 wX wY wZ) τ) := by
  have h1 : tensorMapId (pauliChannel w0 wX wY wZ)
      (1 : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) = 1 := by
    ext ⟨i, b1⟩ ⟨j, b2⟩
    by_cases hb : b1 = b2
    · subst hb
      have hs : bipartiteSlice (1 : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) b1 b1 = 1 := by
        ext u v; simp [bipartiteSlice, Matrix.one_apply]
      simp [tensorMapId_apply, hs, pauliChannel_one _ _ _ _ hsum, Matrix.one_apply]
    · have hs : bipartiteSlice (1 : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) b1 b2 = 0 := by
        ext u v; simp [bipartiteSlice, hb]
      simp [tensorMapId_apply, hs, hb]
  ext ⟨i, b1⟩ ⟨j, b2⟩
  have hs : bipartiteSlice (regPerturbAffine a b ε τ) b1 b2 =
      (((1 + a * ε)⁻¹ : ℝ) : ℂ) • (bipartiteSlice τ b1 b2 +
        ((b * ε : ℝ) : ℂ) • bipartiteSlice (1 : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) b1 b2) := by
    ext u v
    simp only [bipartiteSlice, regPerturbAffine, Matrix.smul_apply, Matrix.add_apply,
      Complex.real_smul, smul_eq_mul]
  have h1s : pauliChannel w0 wX wY wZ
      (bipartiteSlice (1 : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) b1 b2) i j =
      (1 : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) (i, b1) (j, b2) := by
    have := congrFun (congrFun h1 (i, b1)) (j, b2)
    simpa [tensorMapId_apply] using this
  rw [tensorMapId_apply, hs, map_smul, map_add, map_smul]
  simp only [Matrix.smul_apply, Matrix.add_apply, h1s, regPerturbAffine, tensorMapId_apply,
    Complex.real_smul, smul_eq_mul]

private theorem partialTraceLeft_regPerturbAffine [DecidableEq β] (a ε : ℝ)
    (τ : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) :
    partialTraceLeft (regPerturbAffine a 1 ε τ) =
      regPerturbAffine a 2 ε (partialTraceLeft τ) := by
  ext b1 b2
  simp only [regPerturbAffine, partialTraceLeft_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.one_apply, Complex.real_smul, Fin.sum_univ_two, Prod.mk.injEq, true_and]
  by_cases hb : b1 = b2
  · subst hb; simp; ring
  · simp [hb]; ring

/-- **Berta–Christandl–Colbeck–Renes–Renner entropic uncertainty relation with quantum memory**
for qubit `X` and `Z` on arbitrary density matrices `τ` of `Fin 2 × β`:
`log 2 + S(τ_B) + S(τ) ≤ S((E_X ⊗ id) τ) + S((E_Z ⊗ id) τ)`. -/
theorem berta_eur_xz [Fintype β] [DecidableEq β] {τ : Matrix (Fin 2 × β) (Fin 2 × β) ℂ}
    (hτ : τ.PosSemidef) (hτ1 : τ.trace = 1) :
    Real.log 2 + stateEntropy (partialTraceLeft τ) + stateEntropy τ ≤
      stateEntropy (tensorMapId dephX τ) + stateEntropy (tensorMapId dephZ τ) := by
  by_cases hne : IsEmpty β
  · exfalso
    have : τ.trace = 0 := by simp [Matrix.trace]
    linarith [congrArg Complex.re (hτ1.symm.trans this)]
  have : Nonempty β := not_isEmpty_iff.mp hne
  set N : ℝ := (Fintype.card (Fin 2 × β) : ℝ) with hNdef
  have hNpos : 0 < N := by rw [hNdef]; exact_mod_cast Fintype.card_pos
  have htr : ∀ ε : ℝ, 0 < ε → (regPerturbAffine N 1 ε τ).trace = 1 := fun ε hε => by
    rw [regPerturbAffine, trace_smul, trace_add, trace_smul, trace_one, hτ1, Complex.real_smul,
      Complex.real_smul]
    have hdenom : (1 + (N : ℂ) * (ε : ℂ)) ≠ 0 := by
      have : (0 : ℝ) < 1 + N * ε := by positivity
      exact_mod_cast this.ne'
    simp only [hNdef, one_mul, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_mul]
    field_simp
    push_cast; ring
  have hLHS : Tendsto (fun ε : ℝ => Real.log 2 +
        stateEntropy (partialTraceLeft (regPerturbAffine N 1 ε τ)) +
        stateEntropy (regPerturbAffine N 1 ε τ))
      (𝓝[>] 0) (𝓝 (Real.log 2 + stateEntropy (partialTraceLeft τ) + stateEntropy τ)) := by
    have hB : Tendsto (fun ε : ℝ => stateEntropy (partialTraceLeft (regPerturbAffine N 1 ε τ)))
        (𝓝[>] 0) (𝓝 (stateEntropy (partialTraceLeft τ))) := by
      simp_rw [partialTraceLeft_regPerturbAffine]
      exact tendsto_stateEntropy_regPerturbAffine hNpos (by norm_num) hτ.partialTraceLeft
    exact (tendsto_const_nhds.add hB).add (tendsto_stateEntropy_regPerturbAffine hNpos one_pos hτ)
  have hRHS : Tendsto (fun ε : ℝ => stateEntropy (tensorMapId dephX (regPerturbAffine N 1 ε τ)) +
        stateEntropy (tensorMapId dephZ (regPerturbAffine N 1 ε τ)))
      (𝓝[>] 0) (𝓝 (stateEntropy (tensorMapId dephX τ) + stateEntropy (tensorMapId dephZ τ))) := by
    have hX : Tendsto (fun ε : ℝ => stateEntropy (tensorMapId dephX (regPerturbAffine N 1 ε τ)))
        (𝓝[>] 0) (𝓝 (stateEntropy (tensorMapId dephX τ))) := by
      rw [dephX]
      simp_rw [tensorMapId_pauliChannel_regPerturbAffine
        (by norm_num : (1 / 2 : ℝ) + 1 / 2 + 0 + 0 = 1)]
      exact tendsto_stateEntropy_regPerturbAffine hNpos one_pos
        (tensorMapId_pauliChannel_posSemidef (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) hτ)
    have hZ : Tendsto (fun ε : ℝ => stateEntropy (tensorMapId dephZ (regPerturbAffine N 1 ε τ)))
        (𝓝[>] 0) (𝓝 (stateEntropy (tensorMapId dephZ τ))) := by
      rw [dephZ]
      simp_rw [tensorMapId_pauliChannel_regPerturbAffine
        (by norm_num : (1 / 2 : ℝ) + 0 + 0 + 1 / 2 = 1)]
      exact tendsto_stateEntropy_regPerturbAffine hNpos one_pos
        (tensorMapId_pauliChannel_posSemidef (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) hτ)
    exact hX.add hZ
  refine le_of_tendsto_of_tendsto hLHS hRHS ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact berta_eur_xz_posDef (regPerturbAffine_posDef hNpos one_pos hε hτ) (htr ε hε)

/-- Single-site entropy production for `M = ½ (E_X + E_Z)`:
`S((M ⊗ id) τ) - S(τ) ≥ ½ (log 2 - S(A | B)_τ)`. -/
theorem stateEntropy_halfDephXZ_ge [Fintype β] [DecidableEq β]
    {τ : Matrix (Fin 2 × β) (Fin 2 × β) ℂ} (hτ : τ.PosSemidef) (hτ1 : τ.trace = 1) :
    stateEntropy τ + (1 / 2 : ℝ) * (Real.log 2 - condEntropy τ) ≤
      stateEntropy (tensorMapId halfDephXZ τ) := by
  have hX : (tensorMapId dephX τ).PosSemidef :=
    tensorMapId_pauliChannel_posSemidef (by norm_num) (by norm_num) (by norm_num) (by norm_num) hτ
  have hZ : (tensorMapId dephZ τ).PosSemidef :=
    tensorMapId_pauliChannel_posSemidef (by norm_num) (by norm_num) (by norm_num) (by norm_num) hτ
  have hX1 : (tensorMapId dephX τ).trace = 1 := by
    rw [← trace_partialTraceLeft, partialTraceLeft_tensorMapId_gen trace_dephX τ,
      trace_partialTraceLeft, hτ1]
  have hZ1 : (tensorMapId dephZ τ).trace = 1 := by
    rw [← trace_partialTraceLeft, partialTraceLeft_tensorMapId_gen trace_dephZ τ,
      trace_partialTraceLeft, hτ1]
  have hconc := stateEntropy_mixture_ge (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hX hZ hX1 hZ1
  have heq : tensorMapId halfDephXZ τ =
      (1 - (1 / 2 : ℝ)) • tensorMapId dephX τ + (1 / 2 : ℝ) • tensorMapId dephZ τ := by
    rw [tensorMapId_halfDephXZ]; norm_num
  rw [← heq] at hconc
  have heur := berta_eur_xz hτ hτ1
  unfold condEntropy
  linarith

end BertaEUR

/-! ### Single-site entropy contraction for all three-nonzero-weight Pauli channels -/

section SingleSite

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- A Pauli channel is a mixture of unitary conjugations, so it never decreases von Neumann
entropy. -/
theorem stateEntropy_le_tensorMapId_pauliChannel {w0 wX wY wZ : ℝ}
    (h0 : 0 ≤ w0) (hX : 0 ≤ wX) (hY : 0 ≤ wY) (hZ : 0 ≤ wZ)
    (hsum : w0 + wX + wY + wZ = 1)
    {τ : Matrix (Fin 2 × β) (Fin 2 × β) ℂ} (hτ : τ.PosSemidef) (hτ1 : τ.trace = 1) :
    stateEntropy τ ≤ stateEntropy (tensorMapId (pauliChannel w0 wX wY wZ) τ) := by
  have hU : ∀ U : Matrix (Fin 2) (Fin 2) ℂ, Uᴴ * U = 1 →
      (kronLeft (β := β) U)ᴴ * kronLeft U = 1 := fun U hU => by
    rw [kronLeft, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hU,
      Matrix.one_mul, one_kronecker_one]
  have hUX := hU FinTwo.pauliX FinTwo.pauliX_conjTranspose_mul_self
  have hUY := hU FinTwo.pauliY FinTwo.pauliY_conjTranspose_mul_self
  have hUZ := hU FinTwo.pauliZ FinTwo.pauliZ_conjTranspose_mul_self
  set τX := kronLeft FinTwo.pauliX * τ * (kronLeft FinTwo.pauliX)ᴴ
  set τY := kronLeft FinTwo.pauliY * τ * (kronLeft FinTwo.pauliY)ᴴ
  set τZ := kronLeft FinTwo.pauliZ * τ * (kronLeft FinTwo.pauliZ)ᴴ
  have hτX : τX.PosSemidef := hτ.mul_mul_conjTranspose_same _
  have hτY : τY.PosSemidef := hτ.mul_mul_conjTranspose_same _
  have hτZ : τZ.PosSemidef := hτ.mul_mul_conjTranspose_same _
  have hτX1 : τX.trace = 1 := by rw [trace_mul_cycle, hUX, Matrix.one_mul, hτ1]
  have hτY1 : τY.trace = 1 := by rw [trace_mul_cycle, hUY, Matrix.one_mul, hτ1]
  have hτZ1 : τZ.trace = 1 := by rw [trace_mul_cycle, hUZ, Matrix.one_mul, hτ1]
  have hSX : stateEntropy τX = stateEntropy τ := stateEntropy_unitary_conj hUX hτ.isHermitian
  have hSY : stateEntropy τY = stateEntropy τ := stateEntropy_unitary_conj hUY hτ.isHermitian
  have hSZ : stateEntropy τZ = stateEntropy τ := stateEntropy_unitary_conj hUZ hτ.isHermitian
  have hmix2 : ∀ {a b : ℝ} {A B : Matrix (Fin 2 × β) (Fin 2 × β) ℂ},
      0 ≤ a → 0 ≤ b → 0 < a + b →
      A.PosSemidef → B.PosSemidef → A.trace = 1 → B.trace = 1 →
      stateEntropy τ ≤ stateEntropy A → stateEntropy τ ≤ stateEntropy B →
      stateEntropy τ ≤ stateEntropy ((a / (a + b)) • A + (b / (a + b)) • B) := by
    intro a b A B ha hb hab hA hB hA1 hB1 hSA hSB
    have hq0 : 0 ≤ b / (a + b) := div_nonneg hb hab.le
    have hq1 : b / (a + b) ≤ 1 := (div_le_one hab).mpr (by linarith)
    have h1q : 1 - b / (a + b) = a / (a + b) := by field_simp; ring
    have hc := stateEntropy_mixture_ge hq0 hq1 hA hB hA1 hB1
    rw [h1q] at hc
    have hsum' : a / (a + b) + b / (a + b) = 1 := by field_simp
    have h1 := mul_le_mul_of_nonneg_left hSA (div_nonneg ha hab.le)
    have h2 := mul_le_mul_of_nonneg_left hSB hq0
    calc stateEntropy τ = (a / (a + b) + b / (a + b)) * stateEntropy τ := by rw [hsum', one_mul]
      _ = a / (a + b) * stateEntropy τ + b / (a + b) * stateEntropy τ := by ring
      _ ≤ a / (a + b) * stateEntropy A + b / (a + b) * stateEntropy B := add_le_add h1 h2
      _ ≤ stateEntropy ((a / (a + b)) • A + (b / (a + b)) • B) := hc
  rw [tensorMapId_pauliChannel]
  set p := w0 + wX
  set q := wY + wZ
  have hp0 : 0 ≤ p := add_nonneg h0 hX
  have hq0 : 0 ≤ q := add_nonneg hY hZ
  by_cases hp : p = 0
  · have hw0 : w0 = 0 := by linarith
    have hwX : wX = 0 := by linarith
    have hEq : w0 • τ + wX • τX + wY • τY + wZ • τZ = (1 - wZ) • τY + wZ • τZ := by
      rw [hw0, hwX, zero_smul, zero_smul, zero_add, zero_add, show wY = 1 - wZ by linarith]
    rw [hEq]
    have hc := stateEntropy_mixture_ge hZ (by linarith : wZ ≤ 1) hτY hτZ hτY1 hτZ1
    rw [hSY, hSZ] at hc; linarith
  by_cases hq : q = 0
  · have hwY : wY = 0 := by linarith
    have hwZ : wZ = 0 := by linarith
    have hEq : w0 • τ + wX • τX + wY • τY + wZ • τZ = (1 - wX) • τ + wX • τX := by
      rw [hwY, hwZ, zero_smul, zero_smul, add_zero, add_zero, show w0 = 1 - wX by linarith]
    rw [hEq]
    have hc := stateEntropy_mixture_ge hX (by linarith : wX ≤ 1) hτ hτX hτ1 hτX1
    rw [hSX] at hc; linarith
  have hppos : 0 < p := hp0.lt_of_ne' hp
  have hqpos : 0 < q := hq0.lt_of_ne' hq
  set A := (w0 / p) • τ + (wX / p) • τX
  set B := (wY / q) • τY + (wZ / q) • τZ
  have hA : A.PosSemidef :=
    (hτ.smul (div_nonneg h0 hppos.le)).add (hτX.smul (div_nonneg hX hppos.le))
  have hB : B.PosSemidef :=
    (hτY.smul (div_nonneg hY hqpos.le)).add (hτZ.smul (div_nonneg hZ hqpos.le))
  have hA1 : A.trace = 1 := by
    simp only [A, trace_add, trace_smul, hτ1, hτX1, Complex.real_smul, mul_one]
    have : w0 / p + wX / p = 1 := by field_simp; ring
    exact_mod_cast this
  have hB1 : B.trace = 1 := by
    simp only [B, trace_add, trace_smul, hτY1, hτZ1, Complex.real_smul, mul_one]
    have : wY / q + wZ / q = 1 := by field_simp; ring
    exact_mod_cast this
  have hSA : stateEntropy τ ≤ stateEntropy A :=
    hmix2 h0 hX hppos hτ hτX hτ1 hτX1 le_rfl (by rw [hSX])
  have hSB : stateEntropy τ ≤ stateEntropy B :=
    hmix2 hY hZ hqpos hτY hτZ hτY1 hτZ1 (by rw [hSY]) (by rw [hSZ])
  have hcomb : w0 • τ + wX • τX + wY • τY + wZ • τZ = (1 - q) • A + q • B := by
    have hp1 : 1 - q = p := by linarith
    rw [hp1, show p • A = w0 • τ + wX • τX by
      simp only [A, smul_add, smul_smul, mul_div_cancel₀ _ hppos.ne'],
      show q • B = wY • τY + wZ • τZ by
        simp only [B, smul_add, smul_smul, mul_div_cancel₀ _ hqpos.ne']]
    abel
  rw [hcomb]
  have hc := stateEntropy_mixture_ge hq0 (by linarith : q ≤ 1) hA hB hA1 hB1
  nlinarith

/-- **Single-site entropy contraction for Pauli channels with `w0, wX, wZ > 0`** (even when
`wY = 0`, resolving `docs/paper-gaps/bgh13_depolarizing_class.tex`; Theorem `thm:qubit`(4) of
`docs/new-results/bgh-dephasing.tex`): with `c = min(w0, 2 wX, 2 wZ)`,
`S((P ⊗ id) τ) ≥ S(τ) + c (log 2 - S(A | B)_τ)`. -/
theorem stateEntropy_pauliChannel_ge_wY {w0 wX wY wZ : ℝ}
    (h0 : 0 ≤ w0) (hX : 0 ≤ wX) (hY : 0 ≤ wY) (hZ : 0 ≤ wZ)
    (hsum : w0 + wX + wY + wZ = 1)
    {τ : Matrix (Fin 2 × β) (Fin 2 × β) ℂ} (hτ : τ.PosSemidef) (hτ1 : τ.trace = 1) :
    stateEntropy τ + min w0 (min (2 * wX) (2 * wZ)) * (Real.log 2 - condEntropy τ) ≤
      stateEntropy (tensorMapId (pauliChannel w0 wX wY wZ) τ) := by
  set c := min w0 (min (2 * wX) (2 * wZ)) with hcdef
  set s := 2 * c with hsdef
  have hc0 : 0 ≤ c := le_min h0 (le_min (by linarith) (by linarith))
  have hcw0 : c ≤ w0 := min_le_left _ _
  have hcwX : c ≤ 2 * wX := (min_le_right _ _).trans (min_le_left _ _)
  have hcwZ : c ≤ 2 * wZ := (min_le_right _ _).trans (min_le_right _ _)
  have hs0 : 0 ≤ s := by linarith
  have hs1 : s ≤ 1 := by linarith
  by_cases hs : s = 1
  · have hw0 : w0 = 1 / 2 := by linarith
    have hwX : wX = 1 / 4 := by linarith
    have hwZ : wZ = 1 / 4 := by linarith
    have hwY : wY = 0 := by linarith
    have hc_half : c = 1 / 2 := by linarith
    rw [hw0, hwX, hwY, hwZ, hc_half]
    exact stateEntropy_halfDephXZ_ge hτ hτ1
  have h1s : 0 < 1 - s := (sub_nonneg.mpr hs1).lt_of_ne' (sub_ne_zero.mpr (Ne.symm hs))
  set w0' := (w0 - s / 2) / (1 - s)
  set wX' := (wX - s / 4) / (1 - s)
  set wY' := wY / (1 - s)
  set wZ' := (wZ - s / 4) / (1 - s)
  have hw0' : 0 ≤ w0' := div_nonneg (by linarith) h1s.le
  have hwX' : 0 ≤ wX' := div_nonneg (by linarith) h1s.le
  have hwY' : 0 ≤ wY' := div_nonneg hY h1s.le
  have hwZ' : 0 ≤ wZ' := div_nonneg (by linarith) h1s.le
  have hsum' : w0' + wX' + wY' + wZ' = 1 := by
    simp only [w0', wX', wY', wZ']
    field_simp [h1s.ne']
    linarith
  have hsplit : tensorMapId (pauliChannel w0 wX wY wZ) τ =
      (1 - s) • tensorMapId (pauliChannel w0' wX' wY' wZ') τ +
        s • tensorMapId halfDephXZ τ := by
    have e0 : (1 - s) * w0' + s * (1 / 2) = w0 := by
      simp only [w0']; field_simp [h1s.ne']; ring
    have eX : (1 - s) * wX' + s * (1 / 4) = wX := by
      simp only [wX']; field_simp [h1s.ne']; ring
    have eY : (1 - s) * wY' + s * 0 = wY := by
      simp only [wY']; field_simp [h1s.ne']; ring
    have eZ : (1 - s) * wZ' + s * (1 / 4) = wZ := by
      simp only [wZ']; field_simp [h1s.ne']; ring
    have e0C : ((1 - s : ℝ) : ℂ) * (w0' : ℂ) + (s : ℂ) * (1 / 2 : ℂ) = (w0 : ℂ) := by
      have := congrArg (Complex.ofReal) e0; simpa using this
    have eXC : ((1 - s : ℝ) : ℂ) * (wX' : ℂ) + (s : ℂ) * (1 / 4 : ℂ) = (wX : ℂ) := by
      have := congrArg (Complex.ofReal) eX; simpa using this
    have eYC : ((1 - s : ℝ) : ℂ) * (wY' : ℂ) + (s : ℂ) * (0 : ℂ) = (wY : ℂ) := by
      have := congrArg (Complex.ofReal) eY; simpa using this
    have eZC : ((1 - s : ℝ) : ℂ) * (wZ' : ℂ) + (s : ℂ) * (1 / 4 : ℂ) = (wZ : ℂ) := by
      have := congrArg (Complex.ofReal) eZ; simpa using this
    ext ⟨i, b1⟩ ⟨j, b2⟩
    simp only [tensorMapId_apply, pauliChannel_apply, halfDephXZ, Matrix.add_apply,
      Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat, Complex.ofReal_zero]
    linear_combination
      -(bipartiteSlice τ b1 b2 i j) * e0C
      -((FinTwo.pauliX * bipartiteSlice τ b1 b2 * FinTwo.pauliXᴴ) i j) * eXC
      -((FinTwo.pauliY * bipartiteSlice τ b1 b2 * FinTwo.pauliYᴴ) i j) * eYC
      -((FinTwo.pauliZ * bipartiteSlice τ b1 b2 * FinTwo.pauliZᴴ) i j) * eZC
  have hP' : (tensorMapId (pauliChannel w0' wX' wY' wZ') τ).PosSemidef :=
    tensorMapId_pauliChannel_posSemidef hw0' hwX' hwY' hwZ' hτ
  have hM : (tensorMapId halfDephXZ τ).PosSemidef :=
    tensorMapId_pauliChannel_posSemidef (by norm_num) (by norm_num) (by norm_num) (by norm_num) hτ
  have hP'1 : (tensorMapId (pauliChannel w0' wX' wY' wZ') τ).trace = 1 := by
    rw [← trace_partialTraceLeft,
      partialTraceLeft_tensorMapId_gen (trace_pauliChannel hsum') τ,
      trace_partialTraceLeft, hτ1]
  have hM1 : (tensorMapId halfDephXZ τ).trace = 1 := by
    rw [← trace_partialTraceLeft, partialTraceLeft_tensorMapId_gen trace_halfDephXZ τ,
      trace_partialTraceLeft, hτ1]
  have hconc := stateEntropy_mixture_ge hs0 hs1 hP' hM hP'1 hM1
  rw [← hsplit] at hconc
  have h1 := stateEntropy_le_tensorMapId_pauliChannel hw0' hwX' hwY' hwZ' hsum' hτ hτ1
  have h2 := stateEntropy_halfDephXZ_ge hτ hτ1
  nlinarith

private theorem pX_mul_pY : FinTwo.pauliX * FinTwo.pauliY = Complex.I • FinTwo.pauliZ := by
  rw [FinTwo.pauliX_eq, FinTwo.pauliY_eq, FinTwo.pauliZ_eq]; ext i j; fin_cases i <;> fin_cases j
    <;> simp
private theorem pY_mul_pX : FinTwo.pauliY * FinTwo.pauliX = (-Complex.I) • FinTwo.pauliZ := by
  rw [FinTwo.pauliX_eq, FinTwo.pauliY_eq, FinTwo.pauliZ_eq]; ext i j; fin_cases i <;> fin_cases j
    <;> simp
private theorem pX_mul_pZ : FinTwo.pauliX * FinTwo.pauliZ = (-Complex.I) • FinTwo.pauliY := by
  rw [FinTwo.pauliX_eq, FinTwo.pauliY_eq, FinTwo.pauliZ_eq]; ext i j; fin_cases i <;> fin_cases j
    <;> simp
private theorem pZ_mul_pX : FinTwo.pauliZ * FinTwo.pauliX = Complex.I • FinTwo.pauliY := by
  rw [FinTwo.pauliX_eq, FinTwo.pauliY_eq, FinTwo.pauliZ_eq]; ext i j; fin_cases i <;> fin_cases j
    <;> simp
private theorem pY_mul_pZ : FinTwo.pauliY * FinTwo.pauliZ = Complex.I • FinTwo.pauliX := by
  rw [FinTwo.pauliX_eq, FinTwo.pauliY_eq, FinTwo.pauliZ_eq]; ext i j; fin_cases i <;> fin_cases j
    <;> simp
private theorem pZ_mul_pY : FinTwo.pauliZ * FinTwo.pauliY = (-Complex.I) • FinTwo.pauliX := by
  rw [FinTwo.pauliX_eq, FinTwo.pauliY_eq, FinTwo.pauliZ_eq]; ext i j; fin_cases i <;> fin_cases j
    <;> simp

private theorem conj_pauliChannel_pX (w0 wX wY wZ : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    conjMap FinTwo.pauliX (pauliChannel w0 wX wY wZ M) = pauliChannel wX w0 wZ wY M := by
  rw [conjMap_apply, pauliChannel_apply, pauliChannel_apply,
    pX_herm.eq, pY_herm.eq, pZ_herm.eq]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hXX : FinTwo.pauliX * (FinTwo.pauliX * M * FinTwo.pauliX) * FinTwo.pauliX = M := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, FinTwo.pauliX_mul_self, Matrix.one_mul,
      Matrix.mul_assoc, FinTwo.pauliX_mul_self, Matrix.mul_one]
  have hXY : FinTwo.pauliX * (FinTwo.pauliY * M * FinTwo.pauliY) * FinTwo.pauliX
      = FinTwo.pauliZ * M * FinTwo.pauliZ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, pX_mul_pY,
      Matrix.mul_assoc (Complex.I • FinTwo.pauliZ * M), pY_mul_pX, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul]; simp
  have hXZ : FinTwo.pauliX * (FinTwo.pauliZ * M * FinTwo.pauliZ) * FinTwo.pauliX
      = FinTwo.pauliY * M * FinTwo.pauliY := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, pX_mul_pZ,
      Matrix.mul_assoc ((-Complex.I) • FinTwo.pauliY * M), pZ_mul_pX, Matrix.smul_mul,
        Matrix.mul_smul,
      Matrix.smul_mul, smul_smul]; simp
  rw [hXX, hXY, hXZ]; abel

private theorem conj_pauliChannel_pY (w0 wX wY wZ : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    conjMap FinTwo.pauliY (pauliChannel w0 wX wY wZ M) = pauliChannel wY wZ w0 wX M := by
  rw [conjMap_apply, pauliChannel_apply, pauliChannel_apply,
    pX_herm.eq, pY_herm.eq, pZ_herm.eq]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hYY : FinTwo.pauliY * (FinTwo.pauliY * M * FinTwo.pauliY) * FinTwo.pauliY = M := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, FinTwo.pauliY_mul_self, Matrix.one_mul,
      Matrix.mul_assoc, FinTwo.pauliY_mul_self, Matrix.mul_one]
  have hYX : FinTwo.pauliY * (FinTwo.pauliX * M * FinTwo.pauliX) * FinTwo.pauliY
      = FinTwo.pauliZ * M * FinTwo.pauliZ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, pY_mul_pX,
      Matrix.mul_assoc ((-Complex.I) • FinTwo.pauliZ * M), pX_mul_pY, Matrix.smul_mul,
        Matrix.mul_smul,
      Matrix.smul_mul, smul_smul]; simp
  have hYZ : FinTwo.pauliY * (FinTwo.pauliZ * M * FinTwo.pauliZ) * FinTwo.pauliY
      = FinTwo.pauliX * M * FinTwo.pauliX := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, pY_mul_pZ,
      Matrix.mul_assoc (Complex.I • FinTwo.pauliX * M), pZ_mul_pY, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul]; simp
  rw [hYY, hYX, hYZ]; abel

private theorem conj_pauliChannel_pZ (w0 wX wY wZ : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    conjMap FinTwo.pauliZ (pauliChannel w0 wX wY wZ M) = pauliChannel wZ wY wX w0 M := by
  rw [conjMap_apply, pauliChannel_apply, pauliChannel_apply,
    pX_herm.eq, pY_herm.eq, pZ_herm.eq]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hZZ : FinTwo.pauliZ * (FinTwo.pauliZ * M * FinTwo.pauliZ) * FinTwo.pauliZ = M := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, FinTwo.pauliZ_mul_self, Matrix.one_mul,
      Matrix.mul_assoc, FinTwo.pauliZ_mul_self, Matrix.mul_one]
  have hZX : FinTwo.pauliZ * (FinTwo.pauliX * M * FinTwo.pauliX) * FinTwo.pauliZ
      = FinTwo.pauliY * M * FinTwo.pauliY := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, pZ_mul_pX,
      Matrix.mul_assoc (Complex.I • FinTwo.pauliY * M), pX_mul_pZ, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul]; simp
  have hZY : FinTwo.pauliZ * (FinTwo.pauliY * M * FinTwo.pauliY) * FinTwo.pauliZ
      = FinTwo.pauliX * M * FinTwo.pauliX := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, pZ_mul_pY,
      Matrix.mul_assoc ((-Complex.I) • FinTwo.pauliX * M), pY_mul_pZ, Matrix.smul_mul,
        Matrix.mul_smul,
      Matrix.smul_mul, smul_smul]; simp
  rw [hZZ, hZX, hZY]; abel

private theorem stateEntropy_tensorMapId_pauliChannel_perm
    {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : Uᴴ * U = 1)
    {w0 wX wY wZ w0' wX' wY' wZ' : ℝ}
    (hconj : ∀ M, conjMap U (pauliChannel w0 wX wY wZ M) = pauliChannel w0' wX' wY' wZ' M)
    {τ : Matrix (Fin 2 × β) (Fin 2 × β) ℂ} (hτ : τ.PosSemidef)
    (h0 : 0 ≤ w0) (hX : 0 ≤ wX) (hY : 0 ≤ wY) (hZ : 0 ≤ wZ) :
    stateEntropy (tensorMapId (pauliChannel w0 wX wY wZ) τ) =
      stateEntropy (tensorMapId (pauliChannel w0' wX' wY' wZ') τ) := by
  have h1 : tensorMapId (pauliChannel w0' wX' wY' wZ') τ =
      kronLeft U * tensorMapId (pauliChannel w0 wX wY wZ) τ * (kronLeft U)ᴴ := by
    rw [← tensorMapId_conjMap]
    ext ⟨i, b1⟩ ⟨j, b2⟩
    have hslice : bipartiteSlice (tensorMapId (pauliChannel w0 wX wY wZ) τ) b1 b2 =
        pauliChannel w0 wX wY wZ (bipartiteSlice τ b1 b2) := by ext u v; rfl
    simp only [tensorMapId_apply, hslice, hconj]
  have hKU : (kronLeft (β := β) U)ᴴ * kronLeft U = 1 := by
    rw [kronLeft, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hU,
      Matrix.one_mul, one_kronecker_one]
  have hH : (tensorMapId (pauliChannel w0 wX wY wZ) τ).IsHermitian :=
    (tensorMapId_pauliChannel_posSemidef h0 hX hY hZ hτ).isHermitian
  rw [h1, stateEntropy_unitary_conj hKU hH]

/-- Symmetric contraction rate covering every Pauli channel with at least three nonzero weights
(whichever weight vanishes):
`max(min(w0, 2 wX, 2 wZ), min(wX, 2 w0, 2 wY), min(wY, 2 wZ, 2 wX), min(wZ, 2 wY, 2 w0))`. -/
def depolClassRate (w0 wX wY wZ : ℝ) : ℝ :=
  max (min w0 (min (2 * wX) (2 * wZ)))
    (max (min wX (min (2 * w0) (2 * wY)))
      (max (min wY (min (2 * wZ) (2 * wX)))
        (min wZ (min (2 * wY) (2 * w0)))))

theorem depolClassRate_nonneg {w0 wX wY wZ : ℝ}
    (h0 : 0 ≤ w0) (hX : 0 ≤ wX) (_hY : 0 ≤ wY) (hZ : 0 ≤ wZ) :
    0 ≤ depolClassRate w0 wX wY wZ :=
  le_trans (le_min h0 (le_min (by linarith) (by linarith))) (le_max_left _ _)

theorem depolClassRate_le_one {w0 wX wY wZ : ℝ}
    (h0 : 0 ≤ w0) (hX : 0 ≤ wX) (hY : 0 ≤ wY) (hZ : 0 ≤ wZ)
    (hsum : w0 + wX + wY + wZ = 1) :
    depolClassRate w0 wX wY wZ ≤ 1 := by
  unfold depolClassRate
  refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_left _ _).trans (by linarith)

/-- `depolClassRate w0 wX wY wZ > 0` for every Pauli channel in the BGH depolarizing class
(`|λ_X| < 1 ∧ |λ_Y| < 1 ∧ |λ_Z| < 1`). -/
theorem depolClassRate_pos_of_blochContractive {w0 wX wY wZ : ℝ}
    (h0 : 0 ≤ w0) (hX : 0 ≤ wX) (hY : 0 ≤ wY) (hZ : 0 ≤ wZ)
    (hsum : w0 + wX + wY + wZ = 1)
    (hB : |blochX w0 wX wY wZ| < 1 ∧ |blochY w0 wX wY wZ| < 1 ∧ |blochZ w0 wX wY wZ| < 1) :
    0 < depolClassRate w0 wX wY wZ := by
  rw [blochContractive_iff_three_pos h0 hX hY hZ hsum] at hB
  unfold depolClassRate
  rcases hB with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact lt_of_lt_of_le (lt_min a (lt_min (by linarith) (by linarith))) (le_max_left _ _)
  · exact lt_of_lt_of_le (lt_min a (lt_min (by linarith) (by linarith)))
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact lt_of_lt_of_le (lt_min a (lt_min (by linarith) (by linarith)))
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  · exact lt_of_lt_of_le (lt_min a (lt_min (by linarith) (by linarith)))
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))

/-- **Universal single-site entropy contraction for all depolarizing-class Pauli channels**:
`S((P ⊗ id) τ) ≥ S(τ) + depolClassRate(w) · (log 2 - S(A | B)_τ)`. -/
theorem stateEntropy_pauliChannel_ge_depolClassRate {w0 wX wY wZ : ℝ}
    (h0 : 0 ≤ w0) (hX : 0 ≤ wX) (hY : 0 ≤ wY) (hZ : 0 ≤ wZ)
    (hsum : w0 + wX + wY + wZ = 1)
    {τ : Matrix (Fin 2 × β) (Fin 2 × β) ℂ} (hτ : τ.PosSemidef) (hτ1 : τ.trace = 1) :
    stateEntropy τ + depolClassRate w0 wX wY wZ * (Real.log 2 - condEntropy τ) ≤
      stateEntropy (tensorMapId (pauliChannel w0 wX wY wZ) τ) := by
  have h1 := stateEntropy_pauliChannel_ge_wY h0 hX hY hZ hsum hτ hτ1
  have h2 : stateEntropy τ + min wX (min (2 * w0) (2 * wY)) * (Real.log 2 - condEntropy τ) ≤
      stateEntropy (tensorMapId (pauliChannel w0 wX wY wZ) τ) := by
    rw [stateEntropy_tensorMapId_pauliChannel_perm FinTwo.pauliX_conjTranspose_mul_self
      (conj_pauliChannel_pX w0 wX wY wZ)
      hτ h0 hX hY hZ]
    exact stateEntropy_pauliChannel_ge_wY hX h0 hZ hY (by linarith) hτ hτ1
  have h3 : stateEntropy τ + min wY (min (2 * wZ) (2 * wX)) * (Real.log 2 - condEntropy τ) ≤
      stateEntropy (tensorMapId (pauliChannel w0 wX wY wZ) τ) := by
    rw [stateEntropy_tensorMapId_pauliChannel_perm FinTwo.pauliY_conjTranspose_mul_self
      (conj_pauliChannel_pY w0 wX wY wZ)
      hτ h0 hX hY hZ]
    exact stateEntropy_pauliChannel_ge_wY hY hZ h0 hX (by linarith) hτ hτ1
  have h4 : stateEntropy τ + min wZ (min (2 * wY) (2 * w0)) * (Real.log 2 - condEntropy τ) ≤
      stateEntropy (tensorMapId (pauliChannel w0 wX wY wZ) τ) := by
    rw [stateEntropy_tensorMapId_pauliChannel_perm FinTwo.pauliZ_conjTranspose_mul_self
      (conj_pauliChannel_pZ w0 wX wY wZ)
      hτ h0 hX hY hZ]
    exact stateEntropy_pauliChannel_ge_wY hZ hY hX h0 (by linarith) hτ hτ1
  unfold depolClassRate
  rcases le_total (min w0 (min (2 * wX) (2 * wZ)))
      (max (min wX (min (2 * w0) (2 * wY)))
        (max (min wY (min (2 * wZ) (2 * wX))) (min wZ (min (2 * wY) (2 * w0))))) with h12 | h12
  · rw [max_eq_right h12]
    rcases le_total (min wX (min (2 * w0) (2 * wY)))
        (max (min wY (min (2 * wZ) (2 * wX))) (min wZ (min (2 * wY) (2 * w0)))) with h23 | h23
    · rw [max_eq_right h23]
      rcases le_total (min wY (min (2 * wZ) (2 * wX)))
          (min wZ (min (2 * wY) (2 * w0))) with h34 | h34
      · rw [max_eq_right h34]; exact h4
      · rw [max_eq_left h34]; exact h3
    · rw [max_eq_left h23]; exact h2
  · rw [max_eq_left h12]; exact h1

end SingleSite

/-! ### Multi-qubit Pauli noise, exponential deficit decay, and `O(log n / c)` storage bound -/

section MultiQubit

/-- The `n`-fold tensor power of `pauliChannel w0 wX wY wZ` on `Fin (2 ^ n)`. -/
noncomputable def pauliAll (w0 wX wY wZ : ℝ) : (n : ℕ) →
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | 0 => LinearMap.id
  | n + 1 => equivReindexMap (regEquiv 2 n) ∘ₗ
      (idTensorMapLM (pauliAll w0 wX wY wZ n) ∘ₗ tensorMapIdLM (pauliChannel w0 wX wY wZ)) ∘ₗ
        equivReindexMap (regEquiv 2 n).symm

theorem pauliAll_zero (w0 wX wY wZ : ℝ) (ρ : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℂ) :
    pauliAll w0 wX wY wZ 0 ρ = ρ := rfl

theorem pauliAll_succ (w0 wX wY wZ : ℝ) (n : ℕ)
    (ρ : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ) :
    pauliAll w0 wX wY wZ (n + 1) ρ =
      (idTensorMap (pauliAll w0 wX wY wZ n)
        (tensorMapId (pauliChannel w0 wX wY wZ)
          (ρ.submatrix (regEquiv 2 n) (regEquiv 2 n)))).submatrix
        (regEquiv 2 n).symm (regEquiv 2 n).symm := rfl

theorem isKrausCPTP_pauliAll {w0 wX wY wZ : ℝ}
    (h0 : 0 ≤ w0) (hX : 0 ≤ wX) (hY : 0 ≤ wY) (hZ : 0 ≤ wZ)
    (hsum : w0 + wX + wY + wZ = 1) :
    ∀ n, IsKrausCPTP (pauliAll w0 wX wY wZ n)
  | 0 => isKrausCPTP_id
  | n + 1 => isKrausCPTP_comp
      (isKrausCPTP_comp (equivReindexMap_isKrausCPTP _)
        (isKrausCPTP_comp
          (tensorMapIdLM_isKrausCPTP (isKrausCPTP_pauliChannel h0 hX hY hZ hsum))
          (idTensorMapLM_isKrausCPTP (isKrausCPTP_pauliAll h0 hX hY hZ hsum n))))
      (equivReindexMap_isKrausCPTP _)

/-- Reindexing `Fin 2 × (Fin r × Fin (2 ^ n)) ≃ Fin r × Fin (2 ^ (n + 1))` peeling off the first
qubit of the register while keeping the untouched reference `Fin r` inside the conditioning
system. -/
def peelEquiv (r n : ℕ) : Fin 2 × (Fin r × Fin (2 ^ n)) ≃ Fin r × Fin (2 ^ (n + 1)) :=
  { toFun := fun p => (p.2.1, regEquiv 2 n (p.1, p.2.2))
    invFun := fun q => ((regEquiv 2 n).symm q.2 |>.1, (q.1, (regEquiv 2 n).symm q.2 |>.2))
    left_inv := fun ⟨a, ⟨ref, rest⟩⟩ => by simp
    right_inv := fun ⟨ref, x⟩ => by simp }

private theorem partialTraceRight_partialTraceLeft_peelEquiv (r n : ℕ)
    (ρ : Matrix (Fin r × Fin (2 ^ (n + 1))) (Fin r × Fin (2 ^ (n + 1))) ℂ) :
    partialTraceRight (partialTraceLeft (ρ.submatrix (peelEquiv r n) (peelEquiv r n))) =
      partialTraceRight ρ := by
  ext r1 r2
  simp only [partialTraceRight_apply, partialTraceLeft_apply, submatrix_apply, peelEquiv,
    Equiv.coe_fn_mk]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type', ← (regEquiv 2 n).sum_comp]

private theorem idTensorMap_pauliAll_succ_peelEquiv (w0 wX wY wZ : ℝ) (r n : ℕ)
    (ρ : Matrix (Fin r × Fin (2 ^ (n + 1))) (Fin r × Fin (2 ^ (n + 1))) ℂ) :
    (idTensorMap (pauliAll w0 wX wY wZ (n + 1)) ρ).submatrix (peelEquiv r n) (peelEquiv r n) =
      idTensorMap (idTensorMapLM (pauliAll w0 wX wY wZ n))
        (tensorMapId (pauliChannel w0 wX wY wZ)
          (ρ.submatrix (peelEquiv r n) (peelEquiv r n))) := by
  ext ⟨a, ⟨r1, u⟩⟩ ⟨b, ⟨r2, v⟩⟩
  set B : Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ :=
    (bipartiteBlock ρ r1 r2).submatrix (regEquiv 2 n) (regEquiv 2 n) with hBdef
  have h3 : bipartiteBlock (bipartiteBlock
      (tensorMapId (pauliChannel w0 wX wY wZ) (ρ.submatrix (peelEquiv r n) (peelEquiv r n))) a b)
      r1 r2 = bipartiteBlock (tensorMapId (pauliChannel w0 wX wY wZ) B) a b := by
    ext u' v'
    have hslice : bipartiteSlice (ρ.submatrix (peelEquiv r n) (peelEquiv r n))
        (r1, u') (r2, v') = bipartiteSlice B u' v' := by
      ext i j; rfl
    simp only [bipartiteBlock_apply, tensorMapId_apply, hslice]
  have hLHS : ((idTensorMap (pauliAll w0 wX wY wZ (n + 1)) ρ).submatrix
      (peelEquiv r n) (peelEquiv r n)) (a, (r1, u)) (b, (r2, v)) =
      pauliAll w0 wX wY wZ n
        (bipartiteBlock (tensorMapId (pauliChannel w0 wX wY wZ) B) a b) u v := by
    simp only [submatrix_apply, peelEquiv, Equiv.coe_fn_mk, idTensorMap_apply, pauliAll_succ,
      Equiv.symm_apply_apply]
    rfl
  have hRHS : (idTensorMap (idTensorMapLM (pauliAll w0 wX wY wZ n))
      (tensorMapId (pauliChannel w0 wX wY wZ)
        (ρ.submatrix (peelEquiv r n) (peelEquiv r n)))) (a, (r1, u)) (b, (r2, v)) =
      pauliAll w0 wX wY wZ n
        (bipartiteBlock (bipartiteBlock
          (tensorMapId (pauliChannel w0 wX wY wZ)
            (ρ.submatrix (peelEquiv r n) (peelEquiv r n))) a b) r1 r2) u v := rfl
  rw [hLHS, hRHS, h3]

/-- **Multi-qubit entropy production for any single-site contraction rate `c`** (with untouched
reference `Fin r`): if a single-qubit Pauli channel `P` satisfies the single-site contraction
inequality with rate `c`, then on `n` qubits with reference `R`,
`(1 - c) S(RC) + c (n log 2 + S(R)) ≤ S((id_R ⊗ P^{⊗ n}) ρ)`. -/
theorem entropy_pauliAll_ge_of_rate {w0 wX wY wZ c : ℝ}
    (h0 : 0 ≤ w0) (hX : 0 ≤ wX) (hY : 0 ≤ wY) (hZ : 0 ≤ wZ)
    (hsum : w0 + wX + wY + wZ = 1)
    (hsite : ∀ {β : Type} [Fintype β] [DecidableEq β]
      {τ : Matrix (Fin 2 × β) (Fin 2 × β) ℂ}, τ.PosSemidef → τ.trace = 1 →
        stateEntropy τ + c * (Real.log 2 - condEntropy τ) ≤
          stateEntropy (tensorMapId (pauliChannel w0 wX wY wZ) τ))
    {r : ℕ} :
    ∀ (n : ℕ) (ρ : Matrix (Fin r × Fin (2 ^ n)) (Fin r × Fin (2 ^ n)) ℂ),
      ρ.PosSemidef → ρ.trace = 1 →
      (1 - c) * stateEntropy ρ + c * (n * Real.log 2 + stateEntropy (partialTraceRight ρ)) ≤
        stateEntropy (idTensorMap (pauliAll w0 wX wY wZ n) ρ)
  | 0, ρ, hρ, _ => by
    have h0' : idTensorMap (pauliAll w0 wX wY wZ 0) ρ = ρ := by
      ext ⟨a, x⟩ ⟨b, y⟩; rfl
    have heq : partialTraceRight ρ = ρ.submatrix (fun a : Fin r => (a, (0 : Fin (2 ^ 0))))
        (fun b : Fin r => (b, (0 : Fin (2 ^ 0)))) := by
      ext a b
      simp [partialTraceRight_apply]
    let e0 : Fin r ≃ Fin r × Fin (2 ^ 0) :=
      { toFun := fun a => (a, 0)
        invFun := Prod.fst
        left_inv := fun _ => rfl
        right_inv := fun ⟨a, x⟩ => Prod.ext rfl (Fin.ext (by omega)) }
    have hS : stateEntropy (partialTraceRight ρ) = stateEntropy ρ := by
      rw [heq]
      exact stateEntropy_submatrix_equiv e0 hρ.isHermitian
    rw [h0', hS, Nat.cast_zero, zero_mul, zero_add]
    linarith
  | n + 1, ρ, hρ, hρ1 => by
    let e := peelEquiv r n
    set ρ' := ρ.submatrix e e with hρ'def
    have hρ' : ρ'.PosSemidef := hρ.submatrix e
    have hρ'1 : ρ'.trace = 1 := by rw [hρ'def, Matrix.trace_submatrix_equiv, hρ1]
    have hPn : IsKrausCPTP (pauliAll w0 wX wY wZ n) :=
      isKrausCPTP_pauliAll h0 hX hY hZ hsum n
    have hT : IsKrausCPTP (idTensorMapLM (δ := Fin r) (pauliAll w0 wX wY wZ n)) :=
      idTensorMapLM_isKrausCPTP hPn
    set σ := tensorMapId (pauliChannel w0 wX wY wZ) ρ' with hσdef
    have hσ : σ.PosSemidef := tensorMapId_pauliChannel_posSemidef h0 hX hY hZ hρ'
    have hσB : partialTraceLeft σ = partialTraceLeft ρ' :=
      partialTraceLeft_tensorMapId_gen (trace_pauliChannel hsum) ρ'
    have hσ1 : σ.trace = 1 := by
      rw [← trace_partialTraceLeft, hσB, trace_partialTraceLeft, hρ'1]
    have h1 := hsite hρ' hρ'1
    have h2 := condEntropy_le_idTensorMap_gen hT hσ hσ1
    have hB : (partialTraceLeft ρ').PosSemidef := hρ'.partialTraceLeft
    have hB1 : (partialTraceLeft ρ').trace = 1 := by rw [trace_partialTraceLeft, hρ'1]
    have hih := entropy_pauliAll_ge_of_rate h0 hX hY hZ hsum hsite n (partialTraceLeft ρ') hB hB1
    have hptR : partialTraceRight (partialTraceLeft ρ') = partialTraceRight ρ :=
      partialTraceRight_partialTraceLeft_peelEquiv r n ρ
    rw [hptR] at hih
    have hptT : partialTraceLeft (idTensorMap (idTensorMapLM (pauliAll w0 wX wY wZ n)) σ) =
        idTensorMap (pauliAll w0 wX wY wZ n) (partialTraceLeft ρ') := by
      rw [_root_.partialTraceLeft_idTensorMap, hσB]; rfl
    have hTσH : (idTensorMap (pauliAll w0 wX wY wZ (n + 1)) ρ).IsHermitian :=
      ((idTensorMapLM_isKrausCPTP (isKrausCPTP_pauliAll h0 hX hY hZ hsum (n + 1))).map_posSemidef
        hρ).isHermitian
    have hsubEq : stateEntropy (idTensorMap (idTensorMapLM (pauliAll w0 wX wY wZ n)) σ) =
        stateEntropy (idTensorMap (pauliAll w0 wX wY wZ (n + 1)) ρ) := by
      rw [hσdef, hρ'def, ← idTensorMap_pauliAll_succ_peelEquiv]
      exact stateEntropy_submatrix_equiv e hTσH
    have hSρ' : stateEntropy ρ' = stateEntropy ρ :=
      stateEntropy_submatrix_equiv e hρ.isHermitian
    unfold condEntropy at h1 h2
    rw [hptT, hσB] at h2
    rw [← hsubEq, ← hSρ']
    push_cast
    linarith

/-- The entropy deficit with untouched reference `R`:
`Δ(ρ) = n log 2 + S(R)_ρ - S(RC)_ρ`. -/
noncomputable def deficit {r : ℕ} (n : ℕ)
    (ρ : Matrix (Fin r × Fin (2 ^ n)) (Fin r × Fin (2 ^ n)) ℂ) : ℝ :=
  n * Real.log 2 + stateEntropy (partialTraceRight ρ) - stateEntropy ρ

/-- The BGH closed-system protocol under arbitrary Pauli noise `pauliAll w0 wX wY wZ n` on `n`
qubits with untouched reference `Fin r`: at step `t`, apply arbitrary unitary `U t` on the `n`
qubits and then `P^{⊗ n}`. -/
noncomputable def pauliEvolve {r n : ℕ} (w0 wX wY wZ : ℝ)
    (U : ℕ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (ρ₀ : Matrix (Fin r × Fin (2 ^ n)) (Fin r × Fin (2 ^ n)) ℂ) :
    ℕ → Matrix (Fin r × Fin (2 ^ n)) (Fin r × Fin (2 ^ n)) ℂ
  | 0 => ρ₀
  | t + 1 =>
    idTensorMap (pauliAll w0 wX wY wZ n)
      (idTensorMap (singleKrausMap (U t)) (pauliEvolve w0 wX wY wZ U ρ₀ t))

theorem pauliEvolve_state {r n : ℕ} {w0 wX wY wZ : ℝ}
    (h0 : 0 ≤ w0) (hX : 0 ≤ wX) (hY : 0 ≤ wY) (hZ : 0 ≤ wZ)
    (hsum : w0 + wX + wY + wZ = 1)
    {U : ℕ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hU : ∀ t, (U t)ᴴ * U t = 1)
    {ρ₀ : Matrix (Fin r × Fin (2 ^ n)) (Fin r × Fin (2 ^ n)) ℂ}
    (hρ₀ : ρ₀.PosSemidef) (hρ₀1 : ρ₀.trace = 1) :
    ∀ t, (pauliEvolve w0 wX wY wZ U ρ₀ t).PosSemidef ∧
      (pauliEvolve w0 wX wY wZ U ρ₀ t).trace = 1 ∧
      partialTraceRight (pauliEvolve w0 wX wY wZ U ρ₀ t) = partialTraceRight ρ₀
  | 0 => ⟨hρ₀, hρ₀1, rfl⟩
  | t + 1 => by
    obtain ⟨h1, h2, h3⟩ := pauliEvolve_state h0 hX hY hZ hsum hU hρ₀ hρ₀1 t
    have hUt := idTensorMapLM_isKrausCPTP (δ := Fin r) (singleKrausMap_isKrausCPTP _ (hU t))
    have hPn := idTensorMapLM_isKrausCPTP (δ := Fin r) (isKrausCPTP_pauliAll h0 hX hY hZ hsum n)
    have hmid : (idTensorMap (singleKrausMap (U t)) (pauliEvolve w0 wX wY wZ U ρ₀ t)).PosSemidef :=
      hUt.map_posSemidef h1
    have hmid1 :
        (idTensorMap (singleKrausMap (U t)) (pauliEvolve w0 wX wY wZ U ρ₀ t)).trace = 1 := by
      change (idTensorMapLM (δ := Fin r) (singleKrausMap (U t))
        (pauliEvolve w0 wX wY wZ U ρ₀ t)).trace = 1
      rw [hUt.trace_map, h2]
    have hmidR : partialTraceRight
        (idTensorMap (singleKrausMap (U t)) (pauliEvolve w0 wX wY wZ U ρ₀ t)) =
        partialTraceRight ρ₀ := by
      rw [EntropyFresh.partialTraceRight_idTensorMap
        (fun Y => (singleKrausMap_isKrausCPTP _ (hU t)).trace_map Y), h3]
    refine ⟨hPn.map_posSemidef hmid, ?_, ?_⟩
    · change (idTensorMapLM (δ := Fin r) (pauliAll w0 wX wY wZ n)
        (idTensorMap (singleKrausMap (U t)) (pauliEvolve w0 wX wY wZ U ρ₀ t))).trace = 1
      rw [hPn.trace_map, hmid1]
    · change partialTraceRight (idTensorMap (pauliAll w0 wX wY wZ n)
        (idTensorMap (singleKrausMap (U t)) (pauliEvolve w0 wX wY wZ U ρ₀ t))) =
        partialTraceRight ρ₀
      rw [EntropyFresh.partialTraceRight_idTensorMap
        (fun Y => (isKrausCPTP_pauliAll h0 hX hY hZ hsum n).trace_map Y), hmidR]

private theorem stateEntropy_idTensorMap_unitary {r m : ℕ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : Uᴴ * U = 1) {ρ : Matrix (Fin r × Fin m) (Fin r × Fin m) ℂ} (hρ : ρ.IsHermitian) :
    stateEntropy (idTensorMap (singleKrausMap U) ρ) = stateEntropy ρ := by
  have h1 : idTensorMap (singleKrausMap U) ρ =
      ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ U) * ρ * ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ U)ᴴ := by
    ext ⟨a, x⟩ ⟨b, y⟩
    have hL : ∀ c d, (((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ U) * ρ) (a, x) (c, d) =
        ∑ u : Fin m, U x u * ρ (a, u) (c, d) := fun c d => by
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
    have hR : (((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ U) * ρ *
        ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ U)ᴴ) (a, x) (b, y) =
        ∑ v : Fin m, (((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ U) * ρ) (a, x) (b, v) * star (U y v) := by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply,
        kroneckerMap_apply, Matrix.one_apply, star_mul']
      rw [Finset.sum_eq_single b]
      · simp
      · intro c _ hc; simp [Ne.symm hc]
      · intro h; exact absurd (Finset.mem_univ b) h
    have hLHS : idTensorMap (singleKrausMap U) ρ (a, x) (b, y) =
        (U * bipartiteBlock ρ a b * Uᴴ) x y := rfl
    rw [hLHS, hR]
    simp only [hL, Matrix.mul_apply, bipartiteBlock_apply, conjTranspose_apply, Finset.sum_mul]
  have hV : ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ U)ᴴ * ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ U) = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hU, Matrix.one_mul,
      one_kronecker_one]
  rw [h1]
  exact stateEntropy_unitary_conj hV hρ

/-- Exponential entropy-deficit decay for any single-site contraction rate `c ≤ 1`. -/
theorem deficit_pauliEvolve_le_of_rate {r n : ℕ} {w0 wX wY wZ c : ℝ}
    (h0 : 0 ≤ w0) (hX : 0 ≤ wX) (hY : 0 ≤ wY) (hZ : 0 ≤ wZ)
    (hsum : w0 + wX + wY + wZ = 1) (hc1 : c ≤ 1)
    (hsite : ∀ {β : Type} [Fintype β] [DecidableEq β]
      {τ : Matrix (Fin 2 × β) (Fin 2 × β) ℂ}, τ.PosSemidef → τ.trace = 1 →
        stateEntropy τ + c * (Real.log 2 - condEntropy τ) ≤
          stateEntropy (tensorMapId (pauliChannel w0 wX wY wZ) τ))
    {U : ℕ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hU : ∀ t, (U t)ᴴ * U t = 1)
    {ρ₀ : Matrix (Fin r × Fin (2 ^ n)) (Fin r × Fin (2 ^ n)) ℂ}
    (hρ₀ : ρ₀.PosSemidef) (hρ₀1 : ρ₀.trace = 1) (t : ℕ) :
    deficit n (pauliEvolve w0 wX wY wZ U ρ₀ t) ≤ (1 - c) ^ t * deficit n ρ₀ := by
  induction t with
  | zero => simp [pauliEvolve]
  | succ t ih =>
    obtain ⟨h1, h2, h3⟩ := pauliEvolve_state h0 hX hY hZ hsum hU hρ₀ hρ₀1 t
    have hUt := idTensorMapLM_isKrausCPTP (δ := Fin r) (singleKrausMap_isKrausCPTP _ (hU t))
    set σ := idTensorMap (singleKrausMap (U t)) (pauliEvolve w0 wX wY wZ U ρ₀ t)
    have hσ : σ.PosSemidef := hUt.map_posSemidef h1
    have hσ1 : σ.trace = 1 := by
      change (idTensorMapLM (δ := Fin r) (singleKrausMap (U t))
        (pauliEvolve w0 wX wY wZ U ρ₀ t)).trace = 1
      rw [hUt.trace_map, h2]
    have hσR : partialTraceRight σ = partialTraceRight (pauliEvolve w0 wX wY wZ U ρ₀ t) :=
      EntropyFresh.partialTraceRight_idTensorMap
        (fun Y => (singleKrausMap_isKrausCPTP _ (hU t)).trace_map Y) _
    have hstep := entropy_pauliAll_ge_of_rate h0 hX hY hZ hsum hsite n σ hσ hσ1
    have hSσ : stateEntropy σ = stateEntropy (pauliEvolve w0 wX wY wZ U ρ₀ t) :=
      stateEntropy_idTensorMap_unitary (hU t) h1.isHermitian
    have hnextR : partialTraceRight (pauliEvolve w0 wX wY wZ U ρ₀ (t + 1)) =
        partialTraceRight (pauliEvolve w0 wX wY wZ U ρ₀ t) := by
      have h' := (pauliEvolve_state h0 hX hY hZ hsum hU hρ₀ hρ₀1 (t + 1)).2.2
      rw [h', h3]
    have hdec : deficit n (pauliEvolve w0 wX wY wZ U ρ₀ (t + 1)) ≤
        (1 - c) * deficit n (pauliEvolve w0 wX wY wZ U ρ₀ t) := by
      unfold deficit
      rw [hnextR]
      rw [hSσ, hσR] at hstep
      change _ - stateEntropy (idTensorMap (pauliAll w0 wX wY wZ n) σ) ≤ _
      linarith
    calc deficit n (pauliEvolve w0 wX wY wZ U ρ₀ (t + 1))
        ≤ (1 - c) * deficit n (pauliEvolve w0 wX wY wZ U ρ₀ t) := hdec
      _ ≤ (1 - c) * ((1 - c) ^ t * deficit n ρ₀) :=
          mul_le_mul_of_nonneg_left ih (by linarith)
      _ = (1 - c) ^ (t + 1) * deficit n ρ₀ := by ring

/-- **Exponential entropy-deficit decay for arbitrary three-nonzero-weight Pauli channels**
(resolving `docs/paper-gaps/bgh13_depolarizing_class.tex`; Theorem `thm:qubit`(4) of
`docs/new-results/bgh-dephasing.tex`): with `c = depolClassRate w0 wX wY wZ` (which is strictly
positive for every Pauli channel in the depolarizing class, including `wY = 0` with
`w0, wX, wZ > 0`),
`Δ(ρ_t) ≤ (1 - c)^t Δ(ρ_0)`. -/
theorem deficit_pauliEvolve_le {r n : ℕ} {w0 wX wY wZ : ℝ}
    (h0 : 0 ≤ w0) (hX : 0 ≤ wX) (hY : 0 ≤ wY) (hZ : 0 ≤ wZ)
    (hsum : w0 + wX + wY + wZ = 1)
    {U : ℕ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hU : ∀ t, (U t)ᴴ * U t = 1)
    {ρ₀ : Matrix (Fin r × Fin (2 ^ n)) (Fin r × Fin (2 ^ n)) ℂ}
    (hρ₀ : ρ₀.PosSemidef) (hρ₀1 : ρ₀.trace = 1) (t : ℕ) :
    deficit n (pauliEvolve w0 wX wY wZ U ρ₀ t) ≤
      (1 - depolClassRate w0 wX wY wZ) ^ t * deficit n ρ₀ :=
  deficit_pauliEvolve_le_of_rate h0 hX hY hZ hsum (depolClassRate_le_one h0 hX hY hZ hsum)
    (fun hτ hτ1 => stateEntropy_pauliChannel_ge_depolClassRate h0 hX hY hZ hsum hτ hτ1)
    hU hρ₀ hρ₀1 t

/-- Explicit specialization to the case `wY = 0`, `w0, wX, wZ > 0` with `c = min(w0, 2 wX, 2 wZ)`
(matching `docs/paper-gaps/bgh13_depolarizing_class.tex` verbatim). -/
theorem deficit_pauliEvolve_le_wY {r n : ℕ} {w0 wX wY wZ : ℝ}
    (h0 : 0 ≤ w0) (hX : 0 ≤ wX) (hY : 0 ≤ wY) (hZ : 0 ≤ wZ)
    (hsum : w0 + wX + wY + wZ = 1)
    {U : ℕ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hU : ∀ t, (U t)ᴴ * U t = 1)
    {ρ₀ : Matrix (Fin r × Fin (2 ^ n)) (Fin r × Fin (2 ^ n)) ℂ}
    (hρ₀ : ρ₀.PosSemidef) (hρ₀1 : ρ₀.trace = 1) (t : ℕ) :
    deficit n (pauliEvolve w0 wX wY wZ U ρ₀ t) ≤
      (1 - min w0 (min (2 * wX) (2 * wZ))) ^ t * deficit n ρ₀ :=
  deficit_pauliEvolve_le_of_rate h0 hX hY hZ hsum
    ((min_le_left _ _).trans (by linarith))
    (fun hτ hτ1 => stateEntropy_pauliChannel_ge_wY h0 hX hY hZ hsum hτ hτ1)
    hU hρ₀ hρ₀1 t

/-- **`O(log n / c)` storage-time upper bound for every Pauli channel in the BGH depolarizing
class** (resolving `docs/paper-gaps/bgh13_depolarizing_class.tex`; Theorem `thm:qubit`(4) of
`docs/new-results/bgh-dephasing.tex`):

Suppose an `n`-qubit closed system with an untouched reference `R` (`S(R)_{ρ_0} ≥ log 2`) undergoes
arbitrary unitaries `U_t` followed by a Pauli channel `P` with `c = depolClassRate w0 wX wY wZ > 0`
(in particular, any channel with `|λ_X|, |λ_Y|, |λ_Z| < 1`, including `wY = 0` and
`w0, wX, wZ > 0`). If after `T` steps and any decoding channel `Dec : C → Q`, the decoded coherent
information `I_c(R ⟩ Q) = S(Q) - S(RQ)` is strictly positive, then
`T < log(n + 1) / c`. -/
theorem storage_time_lt_log_div {r n q : ℕ} {w0 wX wY wZ : ℝ}
    (h0 : 0 ≤ w0) (hX : 0 ≤ wX) (hY : 0 ≤ wY) (hZ : 0 ≤ wZ)
    (hsum : w0 + wX + wY + wZ = 1)
    (hc : 0 < depolClassRate w0 wX wY wZ)
    {U : ℕ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hU : ∀ t, (U t)ᴴ * U t = 1)
    {ρ₀ : Matrix (Fin r × Fin (2 ^ n)) (Fin r × Fin (2 ^ n)) ℂ}
    (hρ₀ : ρ₀.PosSemidef) (hρ₀1 : ρ₀.trace = 1)
    (hSR : Real.log 2 ≤ stateEntropy (partialTraceRight ρ₀))
    {Dec : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin q) (Fin q) ℂ}
    (hDec : IsKrausCPTP Dec) {T : ℕ}
    (hIc : 0 < coherentInfo (idTensorMap Dec (pauliEvolve w0 wX wY wZ U ρ₀ T))) :
    (T : ℝ) < Real.log (n + 1) / depolClassRate w0 wX wY wZ := by
  set c := depolClassRate w0 wX wY wZ
  set ρT := pauliEvolve w0 wX wY wZ U ρ₀ T
  obtain ⟨hρT, hρT1, hρTR⟩ := pauliEvolve_state h0 hX hY hZ hsum hU hρ₀ hρ₀1 T
  have hIcT : 0 < coherentInfo ρT :=
    lt_of_lt_of_le hIc (coherentInfo_idTensorMap_le hDec hρT hρT1)
  have hSC : stateEntropy (partialTraceLeft ρT) ≤ n * Real.log 2 := by
    rw [stateEntropy_eq hρT.partialTraceLeft.isHermitian]
    have := Entropy.vonNeumannEntropy_le_log_card hρT.partialTraceLeft
      (by rw [trace_partialTraceLeft, hρT1])
    rwa [Fintype.card_fin, Nat.cast_pow, Real.log_pow] at this
  have hSR_pos : 0 < stateEntropy (partialTraceRight ρ₀) :=
    lt_of_lt_of_le (Real.log_pos (by norm_num)) hSR
  have hS0_nn : 0 ≤ stateEntropy ρ₀ := stateEntropy_nonneg hρ₀ hρ₀1
  have hdefT_gt : stateEntropy (partialTraceRight ρ₀) < deficit n ρT := by
    unfold deficit
    rw [hρTR]
    unfold coherentInfo at hIcT
    linarith
  have hdef0_le : deficit n ρ₀ ≤ n * Real.log 2 + stateEntropy (partialTraceRight ρ₀) := by
    unfold deficit; linarith
  have hdec := deficit_pauliEvolve_le h0 hX hY hZ hsum hU hρ₀ hρ₀1 T
  have h1c_nn : 0 ≤ 1 - c := sub_nonneg.mpr (depolClassRate_le_one h0 hX hY hZ hsum)
  have hbound : stateEntropy (partialTraceRight ρ₀) <
      (1 - c) ^ T * (n * Real.log 2 + stateEntropy (partialTraceRight ρ₀)) := by
    have hpow : (1 - c) ^ T * deficit n ρ₀ ≤
        (1 - c) ^ T * (n * Real.log 2 + stateEntropy (partialTraceRight ρ₀)) :=
      mul_le_mul_of_nonneg_left hdef0_le (pow_nonneg h1c_nn T)
    linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hdenom_pos : 0 < n * Real.log 2 + stateEntropy (partialTraceRight ρ₀) := by
    have : 0 ≤ (n : ℝ) * Real.log 2 :=
      mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by norm_num))
    linarith
  have hratio : ((n : ℝ) + 1)⁻¹ ≤
      stateEntropy (partialTraceRight ρ₀) /
        (n * Real.log 2 + stateEntropy (partialTraceRight ρ₀)) := by
    rw [inv_eq_one_div, div_le_div_iff₀ hn1_pos hdenom_pos, one_mul]
    have hmul : (n : ℝ) * Real.log 2 ≤ (n : ℝ) * stateEntropy (partialTraceRight ρ₀) :=
      mul_le_mul_of_nonneg_left hSR (Nat.cast_nonneg n)
    linarith
  have hpow_gt : ((n : ℝ) + 1)⁻¹ < (1 - c) ^ T := by
    have hdiv : stateEntropy (partialTraceRight ρ₀) /
        (n * Real.log 2 + stateEntropy (partialTraceRight ρ₀)) < (1 - c) ^ T :=
      (div_lt_iff₀ hdenom_pos).mpr (by linarith)
    exact lt_of_le_of_lt hratio hdiv
  have hexp : (1 - c) ^ T ≤ Real.exp (-(c * (T : ℝ))) := by
    have h1 : 1 - c ≤ Real.exp (-c) := by linarith [Real.add_one_le_exp (-c)]
    calc (1 - c) ^ T ≤ (Real.exp (-c)) ^ T := pow_le_pow_left₀ h1c_nn h1 T
      _ = Real.exp ((T : ℝ) * (-c)) := (Real.exp_natCast_mul T (-c)).symm
      _ = Real.exp (-(c * (T : ℝ))) := by ring_nf
  have hlt_exp : ((n : ℝ) + 1)⁻¹ < Real.exp (-(c * (T : ℝ))) := lt_of_lt_of_le hpow_gt hexp
  have hlog_lt : Real.log (((n : ℝ) + 1)⁻¹) < -(c * (T : ℝ)) := by
    have h := Real.log_lt_log (inv_pos.mpr hn1_pos) hlt_exp
    rwa [Real.log_exp] at h
  rw [Real.log_inv] at hlog_lt
  rw [lt_div_iff₀ hc]
  linarith

/-- Corollary for every Pauli channel strictly contracting all three Bloch directions
(`|λ_X|, |λ_Y|, |λ_Z| < 1`), including three-nonzero-weight channels where
`min(wX, wY, wZ) = 0`: `T < log(n + 1) / depolClassRate w0 wX wY wZ`. -/
theorem storage_time_lt_log_div_of_blochContractive {r n q : ℕ} {w0 wX wY wZ : ℝ}
    (h0 : 0 ≤ w0) (hX : 0 ≤ wX) (hY : 0 ≤ wY) (hZ : 0 ≤ wZ)
    (hsum : w0 + wX + wY + wZ = 1)
    (hB : |blochX w0 wX wY wZ| < 1 ∧ |blochY w0 wX wY wZ| < 1 ∧ |blochZ w0 wX wY wZ| < 1)
    {U : ℕ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hU : ∀ t, (U t)ᴴ * U t = 1)
    {ρ₀ : Matrix (Fin r × Fin (2 ^ n)) (Fin r × Fin (2 ^ n)) ℂ}
    (hρ₀ : ρ₀.PosSemidef) (hρ₀1 : ρ₀.trace = 1)
    (hSR : Real.log 2 ≤ stateEntropy (partialTraceRight ρ₀))
    {Dec : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin q) (Fin q) ℂ}
    (hDec : IsKrausCPTP Dec) {T : ℕ}
    (hIc : 0 < coherentInfo (idTensorMap Dec (pauliEvolve w0 wX wY wZ U ρ₀ T))) :
    (T : ℝ) < Real.log (n + 1) / depolClassRate w0 wX wY wZ :=
  storage_time_lt_log_div h0 hX hY hZ hsum
    (depolClassRate_pos_of_blochContractive h0 hX hY hZ hsum hB)
    hU hρ₀ hρ₀1 hSR hDec hIc

end MultiQubit

/-! ### Complete classification of single-qubit Pauli channels (Theorem `thm:qubit`) -/

section PauliClassification

/-- Single-qubit Hadamard gate `H = (1/√2) !![1, 1; 1, -1]`. -/
noncomputable def hadamard : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • !![1, 1; 1, -1]

theorem hadamard_unitary : hadamardᴴ * hadamard = 1 := by
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h2 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ +
      (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 := by
    rw [hsq]; norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamard, Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_ofReal, h2]

theorem phaseS_unitary : (Matrix.diagPhase Complex.I)ᴴ * (Matrix.diagPhase Complex.I) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.diagPhase, Matrix.mul_apply, Fin.sum_univ_two]

theorem hadamard_conj_pZ : hadamard * FinTwo.pauliZ * hadamardᴴ = FinTwo.pauliX := by
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h2 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ +
      (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 := by
    rw [hsq]; norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamard, FinTwo.pauliZ_eq, FinTwo.pauliX_eq, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.conj_ofReal, h2]

theorem phaseS_hadamard_conj_pZ : ((Matrix.diagPhase Complex.I) * hadamard) * FinTwo.pauliZ
    * ((Matrix.diagPhase Complex.I) * hadamard)ᴴ = FinTwo.pauliY := by
  have hSH : ((Matrix.diagPhase Complex.I) * hadamard) * FinTwo.pauliZ
      * ((Matrix.diagPhase Complex.I)
      * hadamard)ᴴ = (Matrix.diagPhase Complex.I) * FinTwo.pauliX * (Matrix.diagPhase Complex.I)ᴴ :=
        by
    calc ((Matrix.diagPhase Complex.I) * hadamard) * FinTwo.pauliZ * ((Matrix.diagPhase Complex.I)
      * hadamard)ᴴ
        = (Matrix.diagPhase Complex.I) * (hadamard * FinTwo.pauliZ * hadamardᴴ)
          * (Matrix.diagPhase Complex.I)ᴴ := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = (Matrix.diagPhase Complex.I) * FinTwo.pauliX * (Matrix.diagPhase Complex.I)ᴴ := by
        rw [hadamard_conj_pZ]
  rw [hSH]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.diagPhase, FinTwo.pauliX_eq, FinTwo.pauliY_eq, Matrix.mul_apply, Fin.sum_univ_two]

theorem qdeph_eq_pauliChannel (w : ℝ) :
    qdeph (1 - 2 * w) = pauliChannel (1 - w) 0 0 w := by
  apply LinearMap.ext; intro X
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qdeph, coef, pauliChannel_apply, pZ_eq_diagonal] <;> ring

private theorem conjMap_comp_qdeph {V W σa σb : Matrix (Fin 2) (Fin 2) ℂ}
    {c₁ c₂ : ℂ} (hc₁ : c₁ * star c₁ = 1) (hc₂ : c₂ * star c₂ = 1)
    (hVW : V * W = c₁ • σa) (hVZW : V * FinTwo.pauliZ * W = c₂ • σb) (w : ℝ)
      (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (conjMap V ∘ₗ qdeph (1 - 2 * w) ∘ₗ conjMap W) X =
      ((1 - w : ℝ) : ℂ) • (σa * X * σaᴴ) + (w : ℂ) • (σb * X * σbᴴ) := by
  simp only [LinearMap.comp_apply, qdeph_eq_pauliChannel, pauliChannel_apply, conjMap_apply,
    Complex.ofReal_zero, zero_smul, add_zero, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  have h1 : V * (W * X * Wᴴ) * Vᴴ = σa * X * σaᴴ := by
    have heq : V * (W * X * Wᴴ) * Vᴴ = (V * W) * X * (V * W)ᴴ := by
      rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [heq, hVW, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, mul_comm (star c₁), hc₁, one_smul]
  have h2 : V * (FinTwo.pauliZ * (W * X * Wᴴ) * FinTwo.pauliZᴴ) * Vᴴ = σb * X * σbᴴ := by
    have heq : V * (FinTwo.pauliZ * (W * X * Wᴴ) * FinTwo.pauliZᴴ) * Vᴴ
        = (V * FinTwo.pauliZ * W) * X * (V * FinTwo.pauliZ * W)ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [heq, hVZW, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, mul_comm (star c₂), hc₂, one_smul]
  rw [h1, h2]

/-- The canonical dephasing weight `(1 - min(|λ_X|, |λ_Y|, |λ_Z|)) / 2` of a Pauli channel.
When a Pauli channel has exactly two nonzero weights `w_a, w_b` (`w_a + w_b = 1`), this equals
`min w_a w_b ∈ (0, 1/2]`. -/
noncomputable def dephasingWeight (w0 wX wY wZ : ℝ) : ℝ :=
  (1 - min |blochX w0 wX wY wZ| (min |blochY w0 wX wY wZ| |blochZ w0 wX wY wZ|)) / 2

/-- Predicate asserting that a Pauli channel has exactly one nonzero weight (i.e. is unitary). -/
def IsOneWeightPauli (w0 wX wY wZ : ℝ) : Prop :=
  (w0 = 1 ∧ wX = 0 ∧ wY = 0 ∧ wZ = 0) ∨
  (w0 = 0 ∧ wX = 1 ∧ wY = 0 ∧ wZ = 0) ∨
  (w0 = 0 ∧ wX = 0 ∧ wY = 1 ∧ wZ = 0) ∨
  (w0 = 0 ∧ wX = 0 ∧ wY = 0 ∧ wZ = 1)

/-- Predicate asserting that a Pauli channel has exactly two nonzero weights. -/
def IsTwoWeightPauli (w0 wX wY wZ : ℝ) : Prop :=
  (0 < w0 ∧ 0 < wZ ∧ wX = 0 ∧ wY = 0) ∨
  (0 < w0 ∧ 0 < wX ∧ wY = 0 ∧ wZ = 0) ∨
  (0 < w0 ∧ 0 < wY ∧ wX = 0 ∧ wZ = 0) ∨
  (0 < wX ∧ 0 < wY ∧ w0 = 0 ∧ wZ = 0) ∨
  (0 < wX ∧ 0 < wZ ∧ w0 = 0 ∧ wY = 0) ∨
  (0 < wY ∧ 0 < wZ ∧ w0 = 0 ∧ wX = 0)

/-- Every Pauli channel has either 1, 2, or ≥ 3 nonzero weights (the last being the
Bloch-contractive depolarizing class). -/
theorem pauli_weight_trichotomy {w0 wX wY wZ : ℝ}
    (h0 : 0 ≤ w0) (hX : 0 ≤ wX) (hY : 0 ≤ wY) (hZ : 0 ≤ wZ)
    (hsum : w0 + wX + wY + wZ = 1) :
    IsOneWeightPauli w0 wX wY wZ ∨
    IsTwoWeightPauli w0 wX wY wZ ∨
    (|blochX w0 wX wY wZ| < 1 ∧ |blochY w0 wX wY wZ| < 1 ∧ |blochZ w0 wX wY wZ| < 1) := by
  rw [blochContractive_iff_three_pos h0 hX hY hZ hsum]
  rcases h0.eq_or_lt with rfl | h0' <;> rcases hX.eq_or_lt with rfl | hX' <;>
    rcases hY.eq_or_lt with rfl | hY' <;> rcases hZ.eq_or_lt with rfl | hZ'
  · linarith
  · left; right; right; right; exact ⟨rfl, rfl, rfl, by linarith⟩
  · left; right; right; left; exact ⟨rfl, rfl, by linarith, rfl⟩
  · right; left; right; right; right; right; right; exact ⟨hY', hZ', rfl, rfl⟩
  · left; right; left; exact ⟨rfl, by linarith, rfl, rfl⟩
  · right; left; right; right; right; right; left; exact ⟨hX', hZ', rfl, rfl⟩
  · right; left; right; right; right; left; exact ⟨hX', hY', rfl, rfl⟩
  · right; right; right; right; left; exact ⟨hY', hZ', hX'⟩
  · left; left; exact ⟨by linarith, rfl, rfl, rfl⟩
  · right; left; left; exact ⟨h0', hZ', rfl, rfl⟩
  · right; left; right; right; left; exact ⟨h0', hY', rfl, rfl⟩
  · right; right; right; right; right; exact ⟨hZ', hY', h0'⟩
  · right; left; right; left; exact ⟨h0', hX', rfl, rfl⟩
  · right; right; left; exact ⟨h0', hX', hZ'⟩
  · right; right; right; left; exact ⟨hX', h0', hY'⟩
  · right; right; left; exact ⟨h0', hX', hZ'⟩

private theorem dephasingWeight_two_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    (1 - |a - b|) / 2 = min a b ∧ 0 < min a b ∧ min a b ≤ 1 / 2 := by
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (by linarith), min_eq_left h]
    exact ⟨by linarith, ha, by linarith⟩
  · rw [abs_of_nonneg (by linarith), min_eq_right h]
    exact ⟨by linarith, hb, by linarith⟩

theorem dephasingWeight_bounds_of_two {w0 wX wY wZ : ℝ}
    (hsum : w0 + wX + wY + wZ = 1) (htwo : IsTwoWeightPauli w0 wX wY wZ) :
    0 < dephasingWeight w0 wX wY wZ ∧ dephasingWeight w0 wX wY wZ ≤ 1 / 2 := by
  unfold dephasingWeight blochX blochY blochZ
  rcases htwo with ⟨ha, hb, rfl, rfl⟩ | ⟨ha, hb, rfl, rfl⟩ | ⟨ha, hb, rfl, rfl⟩ |
    ⟨ha, hb, rfl, rfl⟩ | ⟨ha, hb, rfl, rfl⟩ | ⟨ha, hb, rfl, rfl⟩
  · have hab : w0 + wZ = 1 := by linarith
    have hlt : |w0 - wZ| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have h := dephasingWeight_two_eq ha hb hab
    have heq : min |w0 + 0 - 0 - wZ| (min |w0 - 0 + 0 - wZ| |w0 - 0 - 0 + wZ|) = |w0 - wZ| := by
      simp [hab, min_eq_left hlt]
    rw [heq, h.1]; exact ⟨h.2.1, h.2.2⟩
  · have hab : w0 + wX = 1 := by linarith
    have hlt : |w0 - wX| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have h := dephasingWeight_two_eq ha hb hab
    have heq : min |w0 + wX - 0 - 0| (min |w0 - wX + 0 - 0| |w0 - wX - 0 + 0|) = |w0 - wX| := by
      simp [hab, min_eq_right hlt]
    rw [heq, h.1]; exact ⟨h.2.1, h.2.2⟩
  · have hab : w0 + wY = 1 := by linarith
    have hlt : |w0 - wY| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have h := dephasingWeight_two_eq ha hb hab
    have heq : min |w0 + 0 - wY - 0| (min |w0 - 0 + wY - 0| |w0 - 0 - wY + 0|) = |w0 - wY| := by
      simp [hab, min_eq_right hlt]
    rw [heq, h.1]; exact ⟨h.2.1, h.2.2⟩
  · have hab : wX + wY = 1 := by linarith
    have hlt : |wX - wY| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have h := dephasingWeight_two_eq ha hb hab
    have h1 : |0 - wX - wY + 0| = 1 := by
      rw [show 0 - wX - wY + 0 = -(wX + wY) by ring, abs_neg, hab, abs_one]
    have h2 : |0 - wX + wY - 0| = |wX - wY| := by
      rw [show 0 - wX + wY - 0 = -(wX - wY) by ring, abs_neg]
    have h3 : |0 + wX - wY - 0| = |wX - wY| := by simp
    rw [h1, h2, h3, min_eq_left hlt, min_self, h.1]; exact ⟨h.2.1, h.2.2⟩
  · have hab : wX + wZ = 1 := by linarith
    have hlt : |wX - wZ| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have h := dephasingWeight_two_eq ha hb hab
    have h1 : |0 - wX + 0 - wZ| = 1 := by
      rw [show 0 - wX + 0 - wZ = -(wX + wZ) by ring, abs_neg, hab, abs_one]
    have h2 : |0 - wX - 0 + wZ| = |wX - wZ| := by
      rw [show 0 - wX - 0 + wZ = -(wX - wZ) by ring, abs_neg]
    have h3 : |0 + wX - 0 - wZ| = |wX - wZ| := by simp
    rw [h1, h2, h3, min_eq_right hlt, min_self, h.1]; exact ⟨h.2.1, h.2.2⟩
  · have hab : wY + wZ = 1 := by linarith
    have hlt : |wY - wZ| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have h := dephasingWeight_two_eq ha hb hab
    have h1 : |0 + 0 - wY - wZ| = 1 := by
      rw [show 0 + 0 - wY - wZ = -(wY + wZ) by ring, abs_neg, hab, abs_one]
    have h2 : |0 - 0 - wY + wZ| = |wY - wZ| := by
      rw [show 0 - 0 - wY + wZ = -(wY - wZ) by ring, abs_neg]
    have h3 : |0 - 0 + wY - wZ| = |wY - wZ| := by simp
    rw [h1, h2, h3, min_self, min_eq_right hlt, h.1]; exact ⟨h.2.1, h.2.2⟩

private theorem exists_unitary_conj_qdeph_pair {σa σb U : Matrix (Fin 2) (Fin 2) ℂ}
    {c₂ : ℂ} (hσa : σaᴴ * σa = 1) (hU : Uᴴ * U = 1)
    (hc₂ : c₂ * star c₂ = 1) (hact : σa * (U * FinTwo.pauliZ * Uᴴ) = c₂ • σb) (w : ℝ) :
    ∃ (V W : Matrix (Fin 2) (Fin 2) ℂ), Vᴴ * V = 1 ∧ Wᴴ * W = 1 ∧
      (∀ X : Matrix (Fin 2) (Fin 2) ℂ,
        (conjMap V ∘ₗ qdeph (1 - 2 * w) ∘ₗ conjMap W) X =
          ((1 - w : ℝ) : ℂ) • (σa * X * σaᴴ) + (w : ℂ) • (σb * X * σbᴴ)) := by
  have hUU : U * Uᴴ = 1 := mul_eq_one_comm.1 hU
  refine ⟨σa * U, Uᴴ, ?_, ?_, fun X => ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc σaᴴ, hσa,
      Matrix.one_mul, hU]
  · rw [Matrix.conjTranspose_conjTranspose, hUU]
  · refine conjMap_comp_qdeph (c₁ := 1) (c₂ := c₂) (by simp) hc₂ ?_ ?_ w X
    · rw [Matrix.mul_assoc, hUU, Matrix.mul_one, one_smul]
    · calc σa * U * FinTwo.pauliZ * Uᴴ
          = σa * (U * FinTwo.pauliZ * Uᴴ) := by simp only [Matrix.mul_assoc]
        _ = c₂ • σb := hact

/-- Every two-nonzero-weight Pauli channel is unitarily equivalent to `qdeph (1 - 2 * w_min)`
where `w_min = dephasingWeight w0 wX wY wZ` is the smaller of its two nonzero weights. -/
theorem exists_unitary_conj_qdeph_of_two_pos {w0 wX wY wZ : ℝ}
    (hsum : w0 + wX + wY + wZ = 1) (htwo : IsTwoWeightPauli w0 wX wY wZ) :
    ∃ (V W : Matrix (Fin 2) (Fin 2) ℂ), Vᴴ * V = 1 ∧ Wᴴ * W = 1 ∧
      pauliChannel w0 wX wY wZ =
        conjMap V ∘ₗ qdeph (1 - 2 * dephasingWeight w0 wX wY wZ) ∘ₗ conjMap W := by
  have hSH : ((Matrix.diagPhase Complex.I) * hadamard)ᴴ * ((Matrix.diagPhase Complex.I) * hadamard)
      = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Matrix.diagPhase Complex.I)ᴴ, phaseS_unitary,
      Matrix.one_mul, hadamard_unitary]
  have hI : (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * 1 = 1 := by simp
  have hpXY : FinTwo.pauliX * FinTwo.pauliY = Complex.I • FinTwo.pauliZ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [FinTwo.pauliX_eq, FinTwo.pauliY_eq, FinTwo.pauliZ_eq, Matrix.mul_apply,
        Fin.sum_univ_two]
  have hpYX : FinTwo.pauliY * FinTwo.pauliX = (-Complex.I) • FinTwo.pauliZ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [FinTwo.pauliX_eq, FinTwo.pauliY_eq, FinTwo.pauliZ_eq, Matrix.mul_apply,
        Fin.sum_univ_two]
  have hpXZ : FinTwo.pauliX * FinTwo.pauliZ = (-Complex.I) • FinTwo.pauliY := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [FinTwo.pauliX_eq, FinTwo.pauliY_eq, FinTwo.pauliZ_eq, Matrix.mul_apply,
        Fin.sum_univ_two]
  have hpZX : FinTwo.pauliZ * FinTwo.pauliX = Complex.I • FinTwo.pauliY := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [FinTwo.pauliX_eq, FinTwo.pauliY_eq, FinTwo.pauliZ_eq, Matrix.mul_apply,
        Fin.sum_univ_two]
  have hpYZ : FinTwo.pauliY * FinTwo.pauliZ = Complex.I • FinTwo.pauliX := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [FinTwo.pauliX_eq, FinTwo.pauliY_eq, FinTwo.pauliZ_eq, Matrix.mul_apply,
        Fin.sum_univ_two]
  have hpZY : FinTwo.pauliZ * FinTwo.pauliY = (-Complex.I) • FinTwo.pauliX := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [FinTwo.pauliX_eq, FinTwo.pauliY_eq, FinTwo.pauliZ_eq, Matrix.mul_apply,
        Fin.sum_univ_two]
  have hcI : Complex.I * star Complex.I = 1 := by simp
  have hcmI : (-Complex.I) * star (-Complex.I) = 1 := by simp
  rcases htwo with ⟨ha, hb, rfl, rfl⟩ | ⟨ha, hb, rfl, rfl⟩ | ⟨ha, hb, rfl, rfl⟩ |
    ⟨ha, hb, rfl, rfl⟩ | ⟨ha, hb, rfl, rfl⟩ | ⟨ha, hb, rfl, rfl⟩
  · -- w0, wZ
    have hab : w0 + wZ = 1 := by linarith
    have hw : dephasingWeight w0 0 0 wZ = min w0 wZ := by
      unfold dephasingWeight blochX blochY blochZ
      have hlt : |w0 - wZ| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      simpa [hab, min_eq_left hlt] using (dephasingWeight_two_eq ha hb hab).1
    rw [hw]
    rcases le_total wZ w0 with h | h
    · rw [min_eq_right h]
      obtain ⟨V, W, hV, hW, heq⟩ := exists_unitary_conj_qdeph_pair (σa := 1) (σb :=
          FinTwo.pauliZ) (U := 1)
        (c₂ := 1) hI hI (by simp) (by simp) wZ
      refine ⟨V, W, hV, hW, LinearMap.ext fun X => ?_⟩
      rw [heq X, pauliChannel_apply, show (1 - wZ : ℝ) = w0 by linarith]
      simp
    · rw [min_eq_left h]
      obtain ⟨V, W, hV, hW, heq⟩ := exists_unitary_conj_qdeph_pair (σa := FinTwo.pauliZ) (σb :=
          1) (U := 1)
        (c₂ := 1) FinTwo.pauliZ_conjTranspose_mul_self hI (by simp)
        (by simp [FinTwo.pauliZ_mul_self]) w0
      refine ⟨V, W, hV, hW, LinearMap.ext fun X => ?_⟩
      rw [heq X, pauliChannel_apply, show (1 - w0 : ℝ) = wZ by linarith]
      simp [add_comm]
  · -- w0, wX
    have hab : w0 + wX = 1 := by linarith
    have hw : dephasingWeight w0 wX 0 0 = min w0 wX := by
      unfold dephasingWeight blochX blochY blochZ
      have hlt : |w0 - wX| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      simpa [hab, min_eq_right hlt] using (dephasingWeight_two_eq ha hb hab).1
    rw [hw]
    rcases le_total wX w0 with h | h
    · rw [min_eq_right h]
      obtain ⟨V, W, hV, hW, heq⟩ := exists_unitary_conj_qdeph_pair (σa := 1) (σb := FinTwo.pauliX)
        (U := hadamard) (c₂ := 1) hI hadamard_unitary (by simp)
        (by rw [Matrix.one_mul, hadamard_conj_pZ, one_smul]) wX
      refine ⟨V, W, hV, hW, LinearMap.ext fun X => ?_⟩
      rw [heq X, pauliChannel_apply, show (1 - wX : ℝ) = w0 by linarith]
      simp
    · rw [min_eq_left h]
      obtain ⟨V, W, hV, hW, heq⟩ := exists_unitary_conj_qdeph_pair (σa := FinTwo.pauliX) (σb := 1)
        (U := hadamard) (c₂ := 1) FinTwo.pauliX_conjTranspose_mul_self hadamard_unitary (by simp)
        (by rw [hadamard_conj_pZ, FinTwo.pauliX_mul_self, one_smul]) w0
      refine ⟨V, W, hV, hW, LinearMap.ext fun X => ?_⟩
      rw [heq X, pauliChannel_apply, show (1 - w0 : ℝ) = wX by linarith]
      simp [add_comm]
  · -- w0, wY
    have hab : w0 + wY = 1 := by linarith
    have hw : dephasingWeight w0 0 wY 0 = min w0 wY := by
      unfold dephasingWeight blochX blochY blochZ
      have hlt : |w0 - wY| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      simpa [hab, min_eq_right hlt, min_eq_left hlt] using (dephasingWeight_two_eq ha hb hab).1
    rw [hw]
    rcases le_total wY w0 with h | h
    · rw [min_eq_right h]
      obtain ⟨V, W, hV, hW, heq⟩ := exists_unitary_conj_qdeph_pair (σa := 1) (σb := FinTwo.pauliY)
        (U := (Matrix.diagPhase Complex.I) * hadamard) (c₂ := 1) hI hSH (by simp)
        (by rw [Matrix.one_mul, phaseS_hadamard_conj_pZ, one_smul]) wY
      refine ⟨V, W, hV, hW, LinearMap.ext fun X => ?_⟩
      rw [heq X, pauliChannel_apply, show (1 - wY : ℝ) = w0 by linarith]
      simp
    · rw [min_eq_left h]
      obtain ⟨V, W, hV, hW, heq⟩ := exists_unitary_conj_qdeph_pair (σa := FinTwo.pauliY) (σb := 1)
        (U := (Matrix.diagPhase Complex.I) * hadamard) (c₂ := 1)
        FinTwo.pauliY_conjTranspose_mul_self hSH (by simp)
        (by rw [phaseS_hadamard_conj_pZ, FinTwo.pauliY_mul_self, one_smul]) w0
      refine ⟨V, W, hV, hW, LinearMap.ext fun X => ?_⟩
      rw [heq X, pauliChannel_apply, show (1 - w0 : ℝ) = wY by linarith]
      simp [add_comm]
  · -- wX, wY
    have hab : wX + wY = 1 := by linarith
    have hw : dephasingWeight 0 wX wY 0 = min wX wY := by
      unfold dephasingWeight blochX blochY blochZ
      have hlt : |wX - wY| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      have h1 : |0 - wX - wY + 0| = 1 := by
        rw [show 0 - wX - wY + 0 = -(wX + wY) by ring, abs_neg, hab, abs_one]
      have h2 : |0 - wX + wY - 0| = |wX - wY| := by
        rw [show 0 - wX + wY - 0 = -(wX - wY) by ring, abs_neg]
      have h3 : |0 + wX - wY - 0| = |wX - wY| := by simp
      rw [h1, h2, h3, min_eq_left hlt, min_self]
      exact (dephasingWeight_two_eq ha hb hab).1
    rw [hw]
    rcases le_total wY wX with h | h
    · rw [min_eq_right h]
      obtain ⟨V, W, hV, hW, heq⟩ := exists_unitary_conj_qdeph_pair (σa := FinTwo.pauliX) (σb :=
          FinTwo.pauliY) (U := 1)
        (c₂ := -Complex.I) FinTwo.pauliX_conjTranspose_mul_self hI hcmI (by simpa using hpXZ) wY
      refine ⟨V, W, hV, hW, LinearMap.ext fun X => ?_⟩
      rw [heq X, pauliChannel_apply, show (1 - wY : ℝ) = wX by linarith]
      simp
    · rw [min_eq_left h]
      obtain ⟨V, W, hV, hW, heq⟩ := exists_unitary_conj_qdeph_pair (σa := FinTwo.pauliY) (σb :=
          FinTwo.pauliX) (U := 1)
        (c₂ := Complex.I) FinTwo.pauliY_conjTranspose_mul_self hI hcI (by simpa using hpYZ) wX
      refine ⟨V, W, hV, hW, LinearMap.ext fun X => ?_⟩
      rw [heq X, pauliChannel_apply, show (1 - wX : ℝ) = wY by linarith]
      simp [add_comm]
  · -- wX, wZ
    have hab : wX + wZ = 1 := by linarith
    have hw : dephasingWeight 0 wX 0 wZ = min wX wZ := by
      unfold dephasingWeight blochX blochY blochZ
      have hlt : |wX - wZ| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      have h1 : |0 - wX + 0 - wZ| = 1 := by
        rw [show 0 - wX + 0 - wZ = -(wX + wZ) by ring, abs_neg, hab, abs_one]
      have h2 : |0 - wX - 0 + wZ| = |wX - wZ| := by
        rw [show 0 - wX - 0 + wZ = -(wX - wZ) by ring, abs_neg]
      have h3 : |0 + wX - 0 - wZ| = |wX - wZ| := by simp
      rw [h1, h2, h3, min_eq_right hlt, min_self]
      exact (dephasingWeight_two_eq ha hb hab).1
    rw [hw]
    rcases le_total wZ wX with h | h
    · rw [min_eq_right h]
      obtain ⟨V, W, hV, hW, heq⟩ := exists_unitary_conj_qdeph_pair (σa := FinTwo.pauliX) (σb :=
          FinTwo.pauliZ)
        (U := (Matrix.diagPhase Complex.I) * hadamard) (c₂ := Complex.I)
          FinTwo.pauliX_conjTranspose_mul_self hSH hcI
        (by rw [phaseS_hadamard_conj_pZ, hpXY]) wZ
      refine ⟨V, W, hV, hW, LinearMap.ext fun X => ?_⟩
      rw [heq X, pauliChannel_apply, show (1 - wZ : ℝ) = wX by linarith]
      simp
    · rw [min_eq_left h]
      obtain ⟨V, W, hV, hW, heq⟩ := exists_unitary_conj_qdeph_pair (σa := FinTwo.pauliZ) (σb :=
          FinTwo.pauliX)
        (U := (Matrix.diagPhase Complex.I) * hadamard) (c₂ := -Complex.I)
          FinTwo.pauliZ_conjTranspose_mul_self hSH hcmI
        (by rw [phaseS_hadamard_conj_pZ, hpZY]) wX
      refine ⟨V, W, hV, hW, LinearMap.ext fun X => ?_⟩
      rw [heq X, pauliChannel_apply, show (1 - wX : ℝ) = wZ by linarith]
      simp [add_comm]
  · -- wY, wZ
    have hab : wY + wZ = 1 := by linarith
    have hw : dephasingWeight 0 0 wY wZ = min wY wZ := by
      unfold dephasingWeight blochX blochY blochZ
      have hlt : |wY - wZ| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      have h1 : |0 + 0 - wY - wZ| = 1 := by
        rw [show 0 + 0 - wY - wZ = -(wY + wZ) by ring, abs_neg, hab, abs_one]
      have h2 : |0 - 0 - wY + wZ| = |wY - wZ| := by
        rw [show 0 - 0 - wY + wZ = -(wY - wZ) by ring, abs_neg]
      have h3 : |0 - 0 + wY - wZ| = |wY - wZ| := by simp
      rw [h1, h2, h3, min_self, min_eq_right hlt]
      exact (dephasingWeight_two_eq ha hb hab).1
    rw [hw]
    rcases le_total wZ wY with h | h
    · rw [min_eq_right h]
      obtain ⟨V, W, hV, hW, heq⟩ := exists_unitary_conj_qdeph_pair (σa := FinTwo.pauliY) (σb :=
          FinTwo.pauliZ)
        (U := hadamard) (c₂ := -Complex.I) FinTwo.pauliY_conjTranspose_mul_self
        hadamard_unitary hcmI
        (by rw [hadamard_conj_pZ, hpYX]) wZ
      refine ⟨V, W, hV, hW, LinearMap.ext fun X => ?_⟩
      rw [heq X, pauliChannel_apply, show (1 - wZ : ℝ) = wY by linarith]
      simp
    · rw [min_eq_left h]
      obtain ⟨V, W, hV, hW, heq⟩ := exists_unitary_conj_qdeph_pair (σa := FinTwo.pauliZ) (σb :=
          FinTwo.pauliY)
        (U := hadamard) (c₂ := Complex.I) FinTwo.pauliZ_conjTranspose_mul_self hadamard_unitary hcI
        (by rw [hadamard_conj_pZ, hpZX]) wY
      refine ⟨V, W, hV, hW, LinearMap.ext fun X => ?_⟩
      rw [heq X, pauliChannel_apply, show (1 - wY : ℝ) = wZ by linarith]
      simp [add_comm]

/-- The `n`-fold tensor power of a single-qubit matrix `U` on `Fin (2 ^ n)`. -/
noncomputable def unitaryPow (U : Matrix (Fin 2) (Fin 2) ℂ) :
    (n : ℕ) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | 0 => 1
  | n + 1 => (U ⊗ₖ unitaryPow U n).submatrix (regEquiv 2 n).symm (regEquiv 2 n).symm

theorem unitaryPow_unitary {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : Uᴴ * U = 1) :
    ∀ n, (unitaryPow U n)ᴴ * unitaryPow U n = 1
  | 0 => by simp [unitaryPow]
  | n + 1 => by
    rw [unitaryPow, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU, unitaryPow_unitary hU n,
      Matrix.one_kronecker_one]
    ext i j
    simp [Matrix.one_apply]

private theorem singleKrausMap_kron {α β : Type*} [Fintype α] [Fintype β]
    (U : Matrix α α ℂ) (V : Matrix β β ℂ) (X : Matrix (α × β) (α × β) ℂ) :
    singleKrausMap (U ⊗ₖ V) X =
      idTensorMap (singleKrausMap V) (tensorMapId (singleKrausMap U) X) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [singleKrausMap_apply, idTensorMap_apply, tensorMapId_apply, bipartiteBlock_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    star_mul']
  calc ∑ c : α, ∑ d : β,
        (∑ c' : α, ∑ d' : β, U a c' * V b d' * X (c', d') (c, d)) *
          (star (U a' c) * star (V b' d))
      = ∑ c : α, ∑ d : β, ∑ c' : α, ∑ d' : β,
          U a c' * V b d' * X (c', d') (c, d) * (star (U a' c) * star (V b' d)) := by
        simp_rw [Finset.sum_mul]
    _ = ∑ d : β, ∑ d' : β, ∑ c : α, ∑ c' : α,
          V b d' * (U a c' * X (c', d') (c, d) * star (U a' c)) * star (V b' d) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        calc ∑ c : α, ∑ c' : α, ∑ d' : β,
              U a c' * V b d' * X (c', d') (c, d) * (star (U a' c) * star (V b' d))
            = ∑ c : α, ∑ d' : β, ∑ c' : α,
                U a c' * V b d' * X (c', d') (c, d) * (star (U a' c) * star (V b' d)) := by
              refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
          _ = ∑ d' : β, ∑ c : α, ∑ c' : α,
                U a c' * V b d' * X (c', d') (c, d) * (star (U a' c) * star (V b' d)) :=
              Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun d' _ => Finset.sum_congr rfl fun c _ =>
                Finset.sum_congr rfl fun c' _ => by ring
    _ = ∑ d : β,
          (∑ d' : β, V b d' *
            (∑ c : α, (∑ c' : α, U a c' * X (c', d') (c, d)) * star (U a' c))) *
            star (V b' d) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun d' _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]

private theorem singleKrausMap_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (U : Matrix α α ℂ) (X : Matrix β β ℂ) :
    singleKrausMap (U.submatrix e.symm e.symm) X =
      (singleKrausMap U (X.submatrix e e)).submatrix e.symm e.symm := by
  ext i j
  simp only [singleKrausMap_apply, Matrix.submatrix_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  rw [← Equiv.sum_comp e (fun k => (∑ l : β, U (e.symm i) (e.symm l) * X l k) *
    star (U (e.symm j) (e.symm k)))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Equiv.sum_comp e (fun l => U (e.symm i) (e.symm l) * X l (e k))]
  simp

private theorem idTensorMap_tensorMapId_comm {α β : Type*} [Finite α] [Finite β]
    (S : Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ) (T : Matrix β β ℂ →ₗ[ℂ] Matrix β β ℂ)
    (X : Matrix (α × β) (α × β) ℂ) :
    idTensorMap T (tensorMapId S X) = tensorMapId S (idTensorMap T X) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have : Fintype β := Fintype.ofFinite β
  have h1 : ∀ M : Matrix (α × β) (α × β) ℂ,
      M = ∑ a₁ : α, ∑ a₂ : α, ∑ b₁ : β, ∑ b₂ : β,
        M (a₁, b₁) (a₂, b₂) • (Matrix.single a₁ a₂ (1 : ℂ) ⊗ₖ Matrix.single b₁ b₂ (1 : ℂ)) := by
    intro M
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.single_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single a']
      · rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single b']
          · simp
          · intro x _ hx; simp [hx]
          · simp
        · intro x _ hx; simp [hx]
        · simp
      · intro x _ hx; simp [hx]
      · simp
    · intro x _ hx; simp [hx]
    · simp
  have hbasis : ∀ (a₁ a₂ : α) (b₁ b₂ : β),
      idTensorMap T (tensorMapId S
        (Matrix.single a₁ a₂ (1 : ℂ) ⊗ₖ Matrix.single b₁ b₂ (1 : ℂ))) =
        tensorMapId S (idTensorMap T
          (Matrix.single a₁ a₂ (1 : ℂ) ⊗ₖ Matrix.single b₁ b₂ (1 : ℂ))) := by
    intro a₁ a₂ b₁ b₂
    have hL : tensorMapId S (Matrix.single a₁ a₂ (1 : ℂ) ⊗ₖ Matrix.single b₁ b₂ (1 : ℂ)) =
        S (Matrix.single a₁ a₂ 1) ⊗ₖ Matrix.single b₁ b₂ 1 := by
      ext ⟨a, b⟩ ⟨a', b'⟩
      simp only [tensorMapId_apply, Matrix.kroneckerMap_apply, Matrix.single_apply]
      by_cases hb : b₁ = b ∧ b₂ = b'
      · rcases hb with ⟨rfl, rfl⟩
        have hblk : (Matrix.single a₁ a₂ (1 : ℂ) ⊗ₖ
            Matrix.single b₁ b₂ (1 : ℂ)).bipartiteSlice b₁ b₂ = Matrix.single a₁ a₂ 1 := by
          ext x y; simp [bipartiteSlice_apply, Matrix.single_apply]
        rw [hblk]; simp
      · have hblk : (Matrix.single a₁ a₂ (1 : ℂ) ⊗ₖ
            Matrix.single b₁ b₂ (1 : ℂ)).bipartiteSlice b b' = 0 := by
          ext x y; simp [bipartiteSlice_apply, Matrix.single_apply, hb]
        rw [hblk, map_zero]; simp [hb]
    have hR : idTensorMap T (Matrix.single a₁ a₂ (1 : ℂ) ⊗ₖ Matrix.single b₁ b₂ (1 : ℂ)) =
        Matrix.single a₁ a₂ 1 ⊗ₖ T (Matrix.single b₁ b₂ 1) := by
      ext ⟨a, b⟩ ⟨a', b'⟩
      simp only [idTensorMap_apply, Matrix.kroneckerMap_apply, Matrix.single_apply]
      by_cases ha : a₁ = a ∧ a₂ = a'
      · rcases ha with ⟨rfl, rfl⟩
        have hblk : bipartiteBlock (Matrix.single a₁ a₂ (1 : ℂ) ⊗ₖ
            Matrix.single b₁ b₂ (1 : ℂ)) a₁ a₂ = Matrix.single b₁ b₂ 1 := by
          ext x y; simp [bipartiteBlock_apply, Matrix.single_apply]
        rw [hblk]; simp
      · have hblk : bipartiteBlock (Matrix.single a₁ a₂ (1 : ℂ) ⊗ₖ
            Matrix.single b₁ b₂ (1 : ℂ)) a a' = 0 := by
          ext x y; simp [bipartiteBlock_apply, Matrix.single_apply, ha]
        rw [hblk, map_zero]; simp [ha]
    rw [hL, hR]
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [idTensorMap_apply, tensorMapId_apply]
    have hblk1 : bipartiteBlock (S (Matrix.single a₁ a₂ 1) ⊗ₖ Matrix.single b₁ b₂ 1) a a' =
        S (Matrix.single a₁ a₂ 1) a a' • Matrix.single b₁ b₂ 1 := by
      ext x y; simp [bipartiteBlock_apply]
    have hblk2 : (Matrix.single a₁ a₂ 1 ⊗ₖ T (Matrix.single b₁ b₂ 1)).bipartiteSlice b b' =
        T (Matrix.single b₁ b₂ 1) b b' • Matrix.single a₁ a₂ 1 := by
      ext x y; simp [bipartiteSlice_apply, mul_comm]
    rw [hblk1, hblk2, map_smul, map_smul]
    simp [mul_comm]
  conv_lhs => rw [h1 X]
  conv_rhs => rw [h1 X]
  simp only [show ∀ M, idTensorMap T M = idTensorMapLM T M from fun _ => rfl,
    show ∀ M, tensorMapId S M = tensorMapIdLM S M from fun _ => rfl,
    map_sum, map_smul]
  refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ =>
    Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
  congr 1
  exact hbasis a₁ a₂ b₁ b₂

theorem pauliAll_eq_conj_dephN {w0 wX wY wZ c : ℝ} {V W : Matrix (Fin 2) (Fin 2) ℂ}
    (hP : pauliChannel w0 wX wY wZ = conjMap V ∘ₗ qdeph c ∘ₗ conjMap W) :
    ∀ n, pauliAll w0 wX wY wZ n =
      singleKrausMap (unitaryPow V n) ∘ₗ dephN c n ∘ₗ singleKrausMap (unitaryPow W n)
  | 0 => by
    apply LinearMap.ext; intro X
    ext i j
    simp [pauliAll, dephN, wt, unitaryPow, singleKrausMap_apply]
  | n + 1 => by
    have ih := pauliAll_eq_conj_dephN hP n
    apply LinearMap.ext; intro X
    rw [pauliAll_succ, LinearMap.comp_apply, LinearMap.comp_apply,
      unitaryPow, unitaryPow, singleKrausMap_submatrix_equiv, singleKrausMap_submatrix_equiv,
      dephN_succ]
    simp only [LinearMap.comp_apply, equivReindexMap, LinearEquiv.coe_toLinearMap,
      Matrix.coe_reindexLinearEquiv, Matrix.reindex_apply]
    congr 1
    simp only [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Equiv.self_comp_symm,
      Matrix.submatrix_id_id, singleKrausMap_kron, ih, hP, idTensorMapLM_apply, tensorMapIdLM_apply]
    have hcompT : ∀ (A B : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
        (Y : Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ),
        tensorMapId (A ∘ₗ B) Y = tensorMapId A (tensorMapId B Y) := by
      intro A B Y; ext ⟨a, b⟩ ⟨a', b'⟩; rfl
    have hcompI : ∀ (A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ]
        Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
        (Y : Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ),
        idTensorMap (A ∘ₗ B) Y = idTensorMap A (idTensorMap B Y) := by
      intro A B Y; ext ⟨a, b⟩ ⟨a', b'⟩; rfl
    have hcV : conjMap V = singleKrausMap V := LinearMap.ext fun _ => rfl
    have hcW : conjMap W = singleKrausMap W := LinearMap.ext fun _ => rfl
    rw [hcV, hcW, hcompT, hcompT, hcompI, hcompI]
    set Y := X.submatrix (regEquiv 2 n) (regEquiv 2 n)
    rw [idTensorMap_tensorMapId_comm (singleKrausMap V) (singleKrausMap (unitaryPow W n)),
      idTensorMap_tensorMapId_comm (qdeph c) (singleKrausMap (unitaryPow W n)),
      idTensorMap_tensorMapId_comm (singleKrausMap V) (dephN c n)]

theorem pauliAll_eq_singleKrausMap {w0 wX wY wZ : ℝ} {V : Matrix (Fin 2) (Fin 2) ℂ}
    (hP : pauliChannel w0 wX wY wZ = conjMap V) :
    ∀ n, pauliAll w0 wX wY wZ n = singleKrausMap (unitaryPow V n) := by
  intro n
  have hpow1 : ∀ m, unitaryPow 1 m = 1 := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      rw [unitaryPow, ih, Matrix.one_kronecker_one]
      ext i j; simp [Matrix.one_apply]
  have hq1 : qdeph 1 = LinearMap.id := by
    apply LinearMap.ext; intro X; ext i j; fin_cases i <;> fin_cases j <;> simp [qdeph, coef]
  have hdn1 : dephN 1 n = LinearMap.id := by
    apply LinearMap.ext; intro X; ext i j
    have hwt : ∀ m (x y : Fin (2 ^ m)), wt 1 m x y = 1 := by
      intro m; induction m with
      | zero => intro _ _; rfl
      | succ m ih => intro x y; simp [wt, coef, ih]
    simp [dephN, hwt]
  have hP' : pauliChannel w0 wX wY wZ = conjMap V ∘ₗ qdeph 1 ∘ₗ conjMap 1 := by
    rw [hP, hq1]; apply LinearMap.ext; intro X; simp [conjMap_apply]
  have h1 := pauliAll_eq_conj_dephN hP' n
  rw [h1, hdn1, hpow1 n]
  apply LinearMap.ext; intro X
  simp [singleKrausMap_apply]

/-- **Theorem `thm:qubit`(1)** (one nonzero weight, unitary channel): for any 1-weight Pauli channel
on `n` qubits, there exist unitaries `U_t = (σ^{⊗ n})ᴴ` that invert the noise at every step,
keeping `ρ_T = ρ_0` for all `T : ℕ` (indefinite storage). -/
theorem storage_forever_one_weight_pauli {r n : ℕ} {w0 wX wY wZ : ℝ}
    (hone : IsOneWeightPauli w0 wX wY wZ) :
    ∃ U : ℕ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
      (∀ t, (U t)ᴴ * U t = 1) ∧
      ∀ (ρ₀ : Matrix (Fin r × Fin (2 ^ n)) (Fin r × Fin (2 ^ n)) ℂ) (T : ℕ),
        pauliEvolve w0 wX wY wZ U ρ₀ T = ρ₀ := by
  have hex : ∃ σ : Matrix (Fin 2) (Fin 2) ℂ, σᴴ * σ = 1 ∧ pauliChannel w0 wX wY wZ = conjMap σ := by
    rcases hone with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨1, by simp, LinearMap.ext fun X => by simp [pauliChannel_apply, conjMap_apply]⟩
    · exact ⟨FinTwo.pauliX, FinTwo.pauliX_conjTranspose_mul_self,
        LinearMap.ext fun X => by simp [pauliChannel_apply, conjMap_apply]⟩
    · exact ⟨FinTwo.pauliY, FinTwo.pauliY_conjTranspose_mul_self,
        LinearMap.ext fun X => by simp [pauliChannel_apply, conjMap_apply]⟩
    · exact ⟨FinTwo.pauliZ, FinTwo.pauliZ_conjTranspose_mul_self,
        LinearMap.ext fun X => by simp [pauliChannel_apply, conjMap_apply]⟩
  obtain ⟨σ, hσ, hP⟩ := hex
  let Vn := unitaryPow σ n
  have hVn : Vnᴴ * Vn = 1 := unitaryPow_unitary hσ n
  have hVn' : Vn * Vnᴴ = 1 := mul_eq_one_comm.1 hVn
  refine ⟨fun _ => Vnᴴ, fun _ => by rw [Matrix.conjTranspose_conjTranspose, hVn'], fun ρ₀ T => ?_⟩
  induction T with
  | zero => rfl
  | succ t ih =>
    rw [pauliEvolve, ih, pauliAll_eq_singleKrausMap hP n]
    ext ⟨a, x⟩ ⟨b, y⟩
    simp only [idTensorMap_apply, singleKrausMap_apply]
    have hblk : bipartiteBlock (idTensorMap (singleKrausMap Vnᴴ) ρ₀) a b =
        Vnᴴ * bipartiteBlock ρ₀ a b * Vn := by
      ext u v; simp [bipartiteBlock_apply, idTensorMap_apply, singleKrausMap_apply]
    rw [hblk]
    have hsimp : Vn * (Vnᴴ * bipartiteBlock ρ₀ a b * Vn) * Vnᴴ = bipartiteBlock ρ₀ a b := by
      calc Vn * (Vnᴴ * bipartiteBlock ρ₀ a b * Vn) * Vnᴴ
          = (Vn * Vnᴴ) * bipartiteBlock ρ₀ a b * (Vn * Vnᴴ) := by simp only [Matrix.mul_assoc]
        _ = bipartiteBlock ρ₀ a b := by rw [hVn', Matrix.one_mul, Matrix.mul_one]
    rw [hsimp]; rfl

/-- **Theorem `thm:qubit`(2)** (two nonzero weights, `docs/new-results/bgh-dephasing.tex` with the
Lean-proved constant `2 w_min`): every two-nonzero-weight Pauli channel is unitarily equivalent to
dephasing at rate `w_min = dephasingWeight w0 wX wY wZ ∈ (0, 1/2]`, and therefore obeys the linear
storage bound `(1 + 2 w_min T) I_c(R ⟩ Q) ≤ n log 2 - S(ρ₀)`. -/
theorem storage_bound_two_weight_pauli {r n q : ℕ} {w0 wX wY wZ : ℝ}
    (hsum : w0 + wX + wY + wZ = 1) (htwo : IsTwoWeightPauli w0 wX wY wZ)
    {U : ℕ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hU : ∀ t, (U t)ᴴ * U t = 1)
    {ρ₀ : Matrix (Fin r × Fin (2 ^ n)) (Fin r × Fin (2 ^ n)) ℂ}
    (hρ₀ : ρ₀.PosSemidef) (hρ₀1 : ρ₀.trace = 1)
    (T : ℕ)
    {Dec : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin q) (Fin q) ℂ}
    (hDec : IsKrausCPTP Dec) :
    (1 + 2 * dephasingWeight w0 wX wY wZ * T) *
      coherentInfo (idTensorMap Dec (pauliEvolve w0 wX wY wZ U ρ₀ T)) ≤
      n * Real.log 2 - stateEntropy ρ₀ := by
  set p := dephasingWeight w0 wX wY wZ
  obtain ⟨hp0, hp1⟩ := dephasingWeight_bounds_of_two hsum htwo
  obtain ⟨V, W, hV, hW, hP⟩ := exists_unitary_conj_qdeph_of_two_pos hsum htwo
  let Vn := unitaryPow V n
  let Wn := unitaryPow W n
  have hVn : Vnᴴ * Vn = 1 := unitaryPow_unitary hV n
  have hWn : Wnᴴ * Wn = 1 := unitaryPow_unitary hW n
  have hPall : pauliAll w0 wX wY wZ n =
      singleKrausMap Vn ∘ₗ dephN (1 - 2 * p) n ∘ₗ singleKrausMap Wn :=
    pauliAll_eq_conj_dephN hP n
  let U' : ℕ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
    | 0 => Wn * U 0
    | t + 1 => Wn * U (t + 1) * Vn
  have hU' : ∀ t, (U' t)ᴴ * U' t = 1 := by
    intro t; cases t with
    | zero =>
      simp only [U', Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Wnᴴ, hWn, Matrix.one_mul, hU 0]
    | succ t =>
      calc (Wn * U (t + 1) * Vn)ᴴ * (Wn * U (t + 1) * Vn)
          = Vnᴴ * ((U (t + 1))ᴴ * (Wnᴴ * Wn) * U (t + 1)) * Vn := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hWn, Matrix.mul_one, hU (t + 1), Matrix.mul_one, hVn]
  have hidComp : ∀ {m : ℕ} (A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ]
      Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
      (X : Matrix (Fin m × Fin (2 ^ n)) (Fin m × Fin (2 ^ n)) ℂ),
      idTensorMap (A ∘ₗ B) X = idTensorMap A (idTensorMap B X) := fun _ _ _ => rfl
  have hskComp : ∀ (A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
      singleKrausMap A ∘ₗ singleKrausMap B = singleKrausMap (A * B) := fun A B => by
    apply LinearMap.ext; intro X
    simp [singleKrausMap_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hrel : ∀ t, pauliEvolve w0 wX wY wZ U ρ₀ (t + 1) =
      idTensorMap (singleKrausMap Vn) (storageState (fun _ => 1 - 2 * p) U' ρ₀ (t + 1)) := by
    intro t; induction t with
    | zero =>
      rw [pauliEvolve, pauliEvolve, storageState, storageState, hPall, hidComp, hidComp,
        ← hidComp (singleKrausMap Wn), hskComp]
    | succ t ih =>
      rw [pauliEvolve, ih, storageState, hPall, hidComp, hidComp,
        ← hidComp (singleKrausMap Wn), hskComp, ← hidComp (singleKrausMap (Wn * U (t + 1))),
        hskComp]
      rfl
  cases T with
  | zero =>
    simpa [pauliEvolve, storageState] using
      storage_bound_const hp0.le hp1 hU' hρ₀ hρ₀1 0 hDec
  | succ t =>
    rw [hrel t]
    have hDec' : IsKrausCPTP (Dec ∘ₗ singleKrausMap Vn) :=
      isKrausCPTP_comp (singleKrausMap_isKrausCPTP Vn hVn) hDec
    have heq : idTensorMap Dec (idTensorMap (singleKrausMap Vn)
        (storageState (fun _ => 1 - 2 * p) U' ρ₀ (t + 1))) =
        idTensorMap (Dec ∘ₗ singleKrausMap Vn) (storageState (fun _ => 1 - 2 * p) U' ρ₀ (t + 1)) :=
      rfl
    rw [heq]
    exact storage_bound_const hp0.le hp1 hU' hρ₀ hρ₀1 (t + 1) hDec'

/-- **Complete classification of Pauli-channel storage** (Theorem `thm:qubit` of
`docs/new-results/bgh-dephasing.tex`): every single-qubit Pauli channel
`P(ρ) = w0 ρ + wX X ρ X + wY Y ρ Y + wZ Z ρ Z` (`w_j ≥ 0`, `∑ w_j = 1`) falls into one of three
regimes:
1. One nonzero weight (unitary): indefinite storage (`∃ U_t`, `pauliEvolve = ρ₀` for all `T`);
2. Two nonzero weights: linear-in-`n` bound `(1 + 2 w_min T) I_c ≤ n log 2 - S(ρ₀)` with
   `w_min = dephasingWeight w0 wX wY wZ ∈ (0, 1/2]`;
3. Three or four nonzero weights (depolarizing class): logarithmic bound
   `T < log(n + 1) / depolClassRate w0 wX wY wZ` whenever `S(R)_{ρ₀} ≥ log 2` and `I_c > 0`. -/
theorem pauliChannel_classification {w0 wX wY wZ : ℝ}
    (h0 : 0 ≤ w0) (hX : 0 ≤ wX) (hY : 0 ≤ wY) (hZ : 0 ≤ wZ)
    (hsum : w0 + wX + wY + wZ = 1) :
    (IsOneWeightPauli w0 wX wY wZ ∧
      ∀ (r n : ℕ), ∃ U : ℕ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
        (∀ t, (U t)ᴴ * U t = 1) ∧
        ∀ (ρ₀ : Matrix (Fin r × Fin (2 ^ n)) (Fin r × Fin (2 ^ n)) ℂ) (T : ℕ),
          pauliEvolve w0 wX wY wZ U ρ₀ T = ρ₀) ∨
    (IsTwoWeightPauli w0 wX wY wZ ∧
      0 < dephasingWeight w0 wX wY wZ ∧ dephasingWeight w0 wX wY wZ ≤ 1 / 2 ∧
      ∀ {r n q : ℕ} {U : ℕ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
        (_ : ∀ t, (U t)ᴴ * U t = 1)
        {ρ₀ : Matrix (Fin r × Fin (2 ^ n)) (Fin r × Fin (2 ^ n)) ℂ}
        (_ : ρ₀.PosSemidef) (_ : ρ₀.trace = 1) (T : ℕ)
        {Dec : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin q) (Fin q) ℂ}
        (_ : IsKrausCPTP Dec),
        (1 + 2 * dephasingWeight w0 wX wY wZ * T) *
          coherentInfo (idTensorMap Dec (pauliEvolve w0 wX wY wZ U ρ₀ T)) ≤
          n * Real.log 2 - stateEntropy ρ₀) ∨
    ((|blochX w0 wX wY wZ| < 1 ∧ |blochY w0 wX wY wZ| < 1 ∧ |blochZ w0 wX wY wZ| < 1) ∧
      0 < depolClassRate w0 wX wY wZ ∧
      ∀ {r n q : ℕ} {U : ℕ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
        (_ : ∀ t, (U t)ᴴ * U t = 1)
        {ρ₀ : Matrix (Fin r × Fin (2 ^ n)) (Fin r × Fin (2 ^ n)) ℂ}
        (_ : ρ₀.PosSemidef) (_ : ρ₀.trace = 1)
        (_ : Real.log 2 ≤ stateEntropy (partialTraceRight ρ₀))
        {Dec : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin q) (Fin q) ℂ}
        (_ : IsKrausCPTP Dec) {T : ℕ}
        (_ : 0 < coherentInfo (idTensorMap Dec (pauliEvolve w0 wX wY wZ U ρ₀ T))),
        (T : ℝ) < Real.log (n + 1) / depolClassRate w0 wX wY wZ) := by
  rcases pauli_weight_trichotomy h0 hX hY hZ hsum with hone | htwo | hB
  · left
    exact ⟨hone, fun _ _ => storage_forever_one_weight_pauli hone⟩
  · right; left
    obtain ⟨hp0, hp1⟩ := dephasingWeight_bounds_of_two hsum htwo
    exact ⟨htwo, hp0, hp1, fun {_ _ _ _} hU {_} hρ₀ hρ₀1 T {_} hDec =>
      storage_bound_two_weight_pauli hsum htwo hU hρ₀ hρ₀1 T hDec⟩
  · right; right
    exact ⟨hB, depolClassRate_pos_of_blochContractive h0 hX hY hZ hsum hB,
      fun {_ _ _ _} hU {_} hρ₀ hρ₀1 hSR {_} hDec {_} hIc =>
        storage_time_lt_log_div_of_blochContractive h0 hX hY hZ hsum hB hU hρ₀ hρ₀1 hSR hDec hIc⟩

end PauliClassification

end PauliThreeWeightDecay
