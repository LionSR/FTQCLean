/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.DephasingStorage
import FTQCLean.ForMathlib.Combinatorics.BinomialEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import QICLean.Entropy.Conditional.PureEntropy
import QICLean.Entropy.VonNeumann.EntropySubadditivity

/-!
# Unital operations, coherence budget, and fidelity / space-time bounds under dephasing

This file extends `FTQCLean.FT.Assumptions.DephasingStorage` with five results from
`docs/new-results/bgh-dephasing.tex` (strengthening Ben-Or, Gottesman and Hassidim,
*Quantum refrigerator*, arXiv:1301.1995):

1. **Entropy monotonicity of unital channels (`stateEntropy_le_of_unital`)**: for every unital
   quantum channel `Φ` (`IsKrausCPTP Φ`, `Φ 1 = 1`) and density matrix `ρ`,
   `stateEntropy ρ ≤ stateEntropy (Φ ρ)`. Proved via the doubly stochastic transition matrix
   `P j i = ⟨v_j, Φ(|u_i⟩⟨u_i|) v_j⟩` between the eigenbases of `ρ` and `Φ ρ` and concavity of
   `Real.negMulLog`.
2. **Storage bound with arbitrary unital operations (Proposition `prop:unital`(a))**:
   `storageStateUnital`, `storage_bound_unital`, `storage_bound_unital_const`,
   `storage_time_bound_unital`. Replacing the unitaries `U t` of `storageState` by arbitrary unital
   channels `Φ t` on `C` preserves `(1 + 2 p T) I_c(R⟩Q) ≤ n log 2 - S(ρ₀)`.
3. **Coherence budget (Proposition `prop:budget`, R5)**:
   `coherence_budget_unital`, `coherence_budget_unital_const`, `coherence_budget`. The cumulative
   Z-basis relative entropy of coherence `∑_{t < T} (1 - c t) (S(E σ_t) - S(σ_t))` is bounded by
   `S(ρ_T) - S(ρ₀) ≤ n log 2 + S(R)_{ρ₀} - S(ρ₀)`.
4. **Araki–Lieb, pinching bound, fidelity form, and space-time volume (Corollaries `cor:fid`,
   `cor:ab`, R1–R2)**:
   * `stateEntropy_partialTraceRight_sub_le` and `coherentInfo_ge_entropy_sub_two_mul`: Araki–Lieb
     (`S(R) - S(RQ) ≤ S(Q)`, hence `I_c(R⟩Q) ≥ S(R) - 2 S(RQ)`), from QICLean's
     `ConditionalMovement.QuantumSSA.entropy_triangle`.
   * `stateEntropy_le_binEntropy_add_mul_log`: pinching with `{|ψ⟩⟨ψ|, 1 - |ψ⟩⟨ψ|}` gives
     `S(ω) ≤ binEntropy F + (1 - F) log (D - 1)` for `F = ⟨ψ, ω ψ⟩` and `D = card κ ≥ 2`.
   * `storage_fidelity_bound_unital`: if `S(R)_{ρ₀} = m log 2` and the decoded state `ω` on
     `Fin (2^m) × Fin (2^m)` has fidelity `≥ 1 - ε` (`0 ≤ ε ≤ 1 - 1 / 4^m`), then
     `I_c(R⟩Q)_ω ≥ m log 2 - 2 (binEntropy ε + ε log (4^m - 1))` and
     `(1 + 2 p T) (m - δ_m(ε)) ≤ n`, where
     `δ_m(ε) = (2 binEntropy ε + 2 ε log (4^m - 1)) / log 2`.
   * `spacetime_volume_bound`: for `ε ≤ 1 / 20`, `δ_m(ε) / m ≤ 4 / 5` uniformly in `m ≥ 1`, hence
     `m (1 + 2 p T) ≤ 5 n`, settling `a + b ≤ 1` (`m T = O(n / p)`).
5. **Hilbert–Schmidt gap in BGH Theorem 5.2 (Remark `rem:hs`)**: `hilbertSchmidt_gap_example`
   constructs for every `m : ℕ` (`n = m + 1` qubits) the state `ρ = Φ⁺_{RQ} ⊗ (I / 2^m)` and the
   separable product state `σ = (I / 4)_{RQ} ⊗ (I / 2^m)` with exact Hilbert–Schmidt distance
   `‖ρ - σ‖₂ = (√3 / 2) 2^{-m/2}`, while tracing out the `m` auxiliary qubits recovers `Φ⁺` with
   entanglement fidelity `1` and coherent information `log 2`.

The constant is `2 p` (the elementary Lean proof); replacing `2 p` by the sharp `4 p (1 - p)`
requires the Gao–Zhao complete entropy contraction theorem and is not formalized here.
-/

open Matrix Finset
open scoped Matrix ComplexOrder Kronecker

namespace DephasingStorage

open EntropyFresh

/-! ### Bridge to QICLean's `ConditionalMovement.QuantumSSA` -/

section Bridge

variable {α β κ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype κ] [DecidableEq κ]

theorem stateEntropy_eq_traceEntropy {A : Matrix κ κ ℂ} (hA : A.IsHermitian) :
    stateEntropy A = ConditionalMovement.QuantumSSA.traceEntropy A := by
  rw [stateEntropy_eq hA, ConditionalMovement.QuantumSSA.traceEntropy_spectral A hA]
  rfl

omit [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem ptrL_eq_partialTraceLeft (A : Matrix (α × β) (α × β) ℂ) :
    ConditionalMovement.QuantumSSA.ptrL A = partialTraceLeft A := by
  ext i j; rfl

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
theorem ptrR_eq_partialTraceRight (A : Matrix (α × β) (α × β) ℂ) :
    ConditionalMovement.QuantumSSA.ptrR A = partialTraceRight A := by
  ext i j; rfl

/-- Subadditivity of `stateEntropy`: `S(AB) ≤ S(A) + S(B)` for any density matrix on `α × β`. -/
theorem stateEntropy_subadditive [Nonempty α] [Nonempty β]
    {ρ : Matrix (α × β) (α × β) ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    stateEntropy ρ ≤ stateEntropy (partialTraceRight ρ) + stateEntropy (partialTraceLeft ρ) := by
  have h := ConditionalMovement.QuantumSSA.entropy_subadditive hρ
  rw [hρ1, Complex.one_re, Real.negMulLog_one, add_zero, ptrR_eq_partialTraceRight,
    ptrL_eq_partialTraceLeft, ← stateEntropy_eq_traceEntropy hρ.isHermitian,
    ← stateEntropy_eq_traceEntropy hρ.partialTraceRight.isHermitian,
    ← stateEntropy_eq_traceEntropy hρ.partialTraceLeft.isHermitian] at h
  exact h

/-- **Araki–Lieb inequality**: `S(R) - S(RQ) ≤ S(Q)` for any density matrix `ω` on `R × Q`. -/
theorem stateEntropy_partialTraceRight_sub_le [Nonempty α] [Nonempty β]
    {ω : Matrix (α × β) (α × β) ℂ} (hω : ω.PosSemidef) (hω1 : ω.trace = 1) :
    stateEntropy (partialTraceRight ω) - stateEntropy ω ≤ stateEntropy (partialTraceLeft ω) := by
  let sw : β × α ≃ α × β := Equiv.prodComm β α
  have hsw : (ω.submatrix sw sw).PosSemidef := hω.submatrix sw
  have htr : (ω.submatrix sw sw).trace = 1 := by rw [Matrix.trace_submatrix_equiv, hω1]
  have h := ConditionalMovement.QuantumSSA.entropy_triangle hsw
  have hL : ConditionalMovement.QuantumSSA.ptrL (ω.submatrix sw sw) = partialTraceRight ω := by
    ext i j; rfl
  have hR : ConditionalMovement.QuantumSSA.ptrR (ω.submatrix sw sw) = partialTraceLeft ω := by
    ext i j; rfl
  rw [htr, Complex.one_re, Real.negMulLog_one, add_zero, hL, hR,
    ← stateEntropy_eq_traceEntropy hω.partialTraceRight.isHermitian,
    ← stateEntropy_eq_traceEntropy hω.partialTraceLeft.isHermitian,
    ← stateEntropy_eq_traceEntropy hsw.isHermitian,
    stateEntropy_submatrix_equiv sw hω.isHermitian] at h
  linarith

/-- Lower bound on coherent information from Araki–Lieb:
`I_c(R⟩Q)_ω ≥ S(R)_ω - 2 S(RQ)_ω`. -/
theorem coherentInfo_ge_entropy_sub_two_mul {α' β' : Type} [Fintype α'] [DecidableEq α']
    [Fintype β'] [DecidableEq β'] [Nonempty α'] [Nonempty β']
    {ω : Matrix (α' × β') (α' × β') ℂ} (hω : ω.PosSemidef) (hω1 : ω.trace = 1) :
    stateEntropy (partialTraceRight ω) - 2 * stateEntropy ω ≤ coherentInfo ω := by
  have hAL := stateEntropy_partialTraceRight_sub_le hω hω1
  rw [coherentInfo]
  linarith

end Bridge

/-! ### Entropy monotonicity of unital quantum channels -/

section UnitalEntropy

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

private theorem posSemidef_vecMulVec_self_star' {ι : Type*} [Finite ι] (u : ι → ℂ) :
    (vecMulVec u (star u)).PosSemidef := by
  have := Fintype.ofFinite ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, vecMulVec_apply, mul_comm]
  · simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.star_apply]
    have h : ∑ i, star (x i) * ∑ j, u i * star (u j) * x j =
        (∑ i, star (x i) * u i) * star (∑ j, star (x j) * u j) := by
      rw [Finset.sum_mul, star_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [star_mul', star_star]
      ring
    rw [h]
    change 0 ≤ (∑ i, star (x i) * u i) * starRingEnd ℂ (∑ j, star (x j) * u j)
    rw [Complex.mul_conj]
    exact RCLike.nonneg_iff.2 ⟨by simp [Complex.normSq_nonneg], by simp⟩

/-- **Unital quantum channels do not decrease von Neumann entropy**: for every trace-preserving
completely positive map `Φ` with `Φ 1 = 1` and every density matrix `ρ`,
`S(ρ) ≤ S(Φ ρ)`. -/
theorem stateEntropy_le_of_unital {Φ : Matrix κ κ ℂ →ₗ[ℂ] Matrix κ κ ℂ}
    (hΦ : IsKrausCPTP Φ) (hUnital : Φ 1 = 1) {ρ : Matrix κ κ ℂ} (hρ : ρ.PosSemidef) :
    stateEntropy ρ ≤ stateEntropy (Φ ρ) := by
  have hσ : (Φ ρ).PosSemidef := hΦ.map_posSemidef hρ
  set U : Matrix κ κ ℂ := (hρ.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ) with hUdef
  set V : Matrix κ κ ℂ := (hσ.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ) with hVdef
  have hU_mem := hρ.isHermitian.eigenvectorUnitary.property
  have hV_mem := hσ.isHermitian.eigenvectorUnitary.property
  have hUUH : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hU_mem
  have hUHU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hU_mem
  have hVVH : V * Vᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hV_mem
  have hVHV : Vᴴ * V = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hV_mem
  let u : κ → κ → ℂ := fun i a => U a i
  let v : κ → κ → ℂ := fun j a => V a j
  let E : κ → Matrix κ κ ℂ := fun i => vecMulVec (u i) (star (u i))
  have hE_psd : ∀ i, (E i).PosSemidef := fun i => posSemidef_vecMulVec_self_star' (u i)
  have hE_sum : ∑ i, E i = 1 := by
    ext a b
    have hab := congrArg (fun M : Matrix κ κ ℂ => M a b) hUUH
    simpa [E, u, Matrix.sum_apply, vecMulVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      using hab
  have hE_tr : ∀ i, (E i).trace = 1 := fun i => by
    have hii := congrArg (fun M : Matrix κ κ ℂ => M i i) hUHU
    simpa [E, u, Matrix.trace, Matrix.diag, vecMulVec_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, mul_comm] using hii
  have hρ_decomp : ρ = ∑ i, (hρ.isHermitian.eigenvalues i : ℂ) • E i := by
    have hsp := hρ.isHermitian.spectral_theorem
    have h1 : ρ = U * Matrix.diagonal (RCLike.ofReal ∘ hρ.isHermitian.eigenvalues) * Uᴴ := by
      simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, hUdef] using hsp
    ext a b
    have hab := congrArg (fun M : Matrix κ κ ℂ => M a b) h1
    rw [hab, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, E, u,
      vecMulVec_apply, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hσ_eig : ∀ j, star (v j) ⬝ᵥ (Φ ρ *ᵥ v j) = (hσ.isHermitian.eigenvalues j : ℂ) := fun j => by
    have hsp := hσ.isHermitian.spectral_theorem
    have hdiag : Vᴴ * Φ ρ * V = Matrix.diagonal (RCLike.ofReal ∘ hσ.isHermitian.eigenvalues) := by
      have h1 : Φ ρ = V * Matrix.diagonal (RCLike.ofReal ∘ hσ.isHermitian.eigenvalues) * Vᴴ := by
        simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, hVdef] using hsp
      calc Vᴴ * Φ ρ * V
          = Vᴴ * (V * Matrix.diagonal (RCLike.ofReal ∘ hσ.isHermitian.eigenvalues) * Vᴴ) * V := by
            rw [← h1]
        _ = (Vᴴ * V) * Matrix.diagonal (RCLike.ofReal ∘ hσ.isHermitian.eigenvalues) * (Vᴴ * V) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (RCLike.ofReal ∘ hσ.isHermitian.eigenvalues) := by
            rw [hVHV, Matrix.one_mul, Matrix.mul_one]
    have hjj := congrArg (fun M : Matrix κ κ ℂ => M j j) hdiag
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, ↓reduceIte,
      Function.comp_apply, RCLike.ofReal_eq_complex_ofReal] at hjj
    rw [← hjj, dotProduct]
    simp only [Matrix.mulVec, dotProduct, v, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have hquad_tr : ∀ M : Matrix κ κ ℂ, ∑ j, star (v j) ⬝ᵥ (M *ᵥ v j) = M.trace := fun M => by
    have h1 : (Vᴴ * M * V).trace = M.trace := by
      rw [Matrix.trace_mul_cycle, hVVH, Matrix.one_mul]
    rw [← h1, Matrix.trace]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct,
      Matrix.mulVec, v, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  let P : κ → κ → ℝ := fun j i => (star (v j) ⬝ᵥ (Φ (E i) *ᵥ v j)).re
  have hP_nonneg : ∀ j i, 0 ≤ P j i := fun j i =>
    (RCLike.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.1
      (hΦ.map_posSemidef (hE_psd i))).2 (v j))).1
  have hP_row : ∀ j, ∑ i, P j i = 1 := fun j => by
    have hC : ∑ i, star (v j) ⬝ᵥ (Φ (E i) *ᵥ v j) = 1 := by
      have h1 : ∑ i, star (v j) ⬝ᵥ (Φ (E i) *ᵥ v j) = star (v j) ⬝ᵥ (Φ (∑ i, E i) *ᵥ v j) := by
        rw [map_sum, Matrix.sum_mulVec, dotProduct_sum]
      rw [h1, hE_sum, hUnital, Matrix.one_mulVec]
      have hjj := congrArg (fun M : Matrix κ κ ℂ => M j j) hVHV
      simpa [dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, v] using hjj
    have hre := congrArg Complex.re hC
    simpa [P] using hre
  have hP_col : ∀ i, ∑ j, P j i = 1 := fun i => by
    have hC : ∑ j, star (v j) ⬝ᵥ (Φ (E i) *ᵥ v j) = 1 := by
      rw [hquad_tr, hΦ.trace_map, hE_tr i]
    have hre := congrArg Complex.re hC
    simpa [P] using hre
  have hP_eig : ∀ j, ∑ i, P j i * hρ.isHermitian.eigenvalues i =
      hσ.isHermitian.eigenvalues j := fun j => by
    have hC : ∑ i, (hρ.isHermitian.eigenvalues i : ℂ) * (star (v j) ⬝ᵥ (Φ (E i) *ᵥ v j)) =
        (hσ.isHermitian.eigenvalues j : ℂ) := by
      rw [← hσ_eig j]
      conv_rhs => rw [hρ_decomp]
      rw [map_sum, Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hre := congrArg Complex.re hC
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun i _ => by simp only [P]; ring
  rw [stateEntropy_eq hρ.isHermitian, stateEntropy_eq hσ.isHermitian, vonNeumannEntropy,
    vonNeumannEntropy]
  calc ∑ i, Real.negMulLog (hρ.isHermitian.eigenvalues i)
      = ∑ i, (∑ j, P j i) * Real.negMulLog (hρ.isHermitian.eigenvalues i) := by
        refine Finset.sum_congr rfl fun i _ => by rw [hP_col i, one_mul]
    _ = ∑ j, ∑ i, P j i * Real.negMulLog (hρ.isHermitian.eigenvalues i) := by
        simp_rw [Finset.sum_mul]
        exact Finset.sum_comm
    _ ≤ ∑ j, Real.negMulLog (hσ.isHermitian.eigenvalues j) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hj := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ)
          (w := fun i => P j i) (p := hρ.isHermitian.eigenvalues)
          (fun i _ => hP_nonneg j i) (hP_row j) (fun i _ => hρ.eigenvalues_nonneg i)
        simpa only [smul_eq_mul, hP_eig j] using hj

omit [Fintype κ] [DecidableEq κ] in
/-- If `Φ` is unital (`Φ 1 = 1`), then `id ⊗ Φ` is unital on `δ × α`. -/
theorem idTensorMap_one {δ α : Type*} [DecidableEq δ] [DecidableEq α]
    {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ} (hUnital : Φ 1 = 1) :
    idTensorMap (δ := δ) Φ 1 = 1 := by
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [idTensorMap_apply]
  by_cases hab : a = b
  · subst hab
    have hblk : bipartiteBlock (1 : Matrix (δ × α) (δ × α) ℂ) a a = 1 := by
      ext x y; simp [Matrix.one_apply]
    rw [hblk, hUnital]
    simp [Matrix.one_apply]
  · have hblk : bipartiteBlock (1 : Matrix (δ × α) (δ × α) ℂ) a b = 0 := by
      ext x y; simp [hab]
    rw [hblk, map_zero]
    simp [hab]

/-- Applying a unital channel `Φ` on the second factor cannot decrease the joint entropy. -/
theorem stateEntropy_le_idTensorMap_unital {δ α : Type*} [Fintype δ] [DecidableEq δ]
    [Fintype α] [DecidableEq α] {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ}
    (hΦ : IsKrausCPTP Φ) (hUnital : Φ 1 = 1)
    {ρ : Matrix (δ × α) (δ × α) ℂ} (hρ : ρ.PosSemidef) :
    stateEntropy ρ ≤ stateEntropy (idTensorMap Φ ρ) :=
  stateEntropy_le_of_unital (idTensorMapLM_isKrausCPTP hΦ) (idTensorMap_one hUnital) hρ

omit [Fintype κ] [DecidableEq κ] in
/-- Applying a trace-preserving channel `T` on the second factor leaves the marginal on the first
factor (the untouched reference `R`) unchanged. -/
theorem partialTraceRight_idTensorMap {δ α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    {T : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hT : IsKrausCPTP T)
    (ρ : Matrix (δ × α) (δ × α) ℂ) :
    partialTraceRight (idTensorMap T ρ) = partialTraceRight ρ := by
  ext a b
  rw [partialTraceRight_apply, partialTraceRight_apply]
  change (T (bipartiteBlock ρ a b)).trace = (bipartiteBlock ρ a b).trace
  exact hT.trace_map _

end UnitalEntropy

/-! ### Storage protocol with arbitrary unital operations and coherence budget -/

section UnitalStorage

/-- The storage protocol of Ben-Or, Gottesman and Hassidim with arbitrary unital channels `Φ t`
between the dephasing layers (Proposition `prop:unital`(a) of `bgh-dephasing.tex`). -/
noncomputable def storageStateUnital {r n : ℕ} (c : ℕ → ℝ)
    (Φ : ℕ → (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))
    (ρ₀ : Matrix (Fin r × Fin (2 ^ n)) (Fin r × Fin (2 ^ n)) ℂ) :
    ℕ → Matrix (Fin r × Fin (2 ^ n)) (Fin r × Fin (2 ^ n)) ℂ
  | 0 => ρ₀
  | t + 1 =>
    idTensorMap (dephN (c t) n) (idTensorMap (Φ t) (storageStateUnital c Φ ρ₀ t))

/-- The unitary protocol `storageState` is the special case `Φ t = singleKrausMap (U t)`. -/
theorem storageState_eq_unital {r n : ℕ} (c : ℕ → ℝ)
    (U : ℕ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (ρ₀ : Matrix (Fin r × Fin (2 ^ n)) (Fin r × Fin (2 ^ n)) ℂ) (t : ℕ) :
    storageState c U ρ₀ t = storageStateUnital c (fun k => singleKrausMap (U k)) ρ₀ t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [storageState, storageStateUnital, ih]

variable {r n : ℕ} {c : ℕ → ℝ}
  {Φ : ℕ → (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)}
  {ρ₀ : Matrix (Fin r × Fin (2 ^ n)) (Fin r × Fin (2 ^ n)) ℂ}

theorem storageStateUnital_state (hc0 : ∀ t, 0 ≤ c t) (hc1 : ∀ t, c t ≤ 1)
    (hΦ : ∀ t, IsKrausCPTP (Φ t)) (hρ₀ : ρ₀.PosSemidef) (hρ₀1 : ρ₀.trace = 1) :
    ∀ t, (storageStateUnital c Φ ρ₀ t).PosSemidef ∧ (storageStateUnital c Φ ρ₀ t).trace = 1
  | 0 => ⟨hρ₀, hρ₀1⟩
  | t + 1 => by
    obtain ⟨h1, h2⟩ := storageStateUnital_state hc0 hc1 hΦ hρ₀ hρ₀1 t
    have hD := isKrausCPTP_idTensorMapLM_dephN (by linarith [hc0 t]) (hc1 t) n (Fin r)
    have hV := idTensorMapLM_isKrausCPTP (δ := Fin r) (hΦ t)
    exact ⟨hD.map_posSemidef (hV.map_posSemidef h1), by
      change (idTensorMapLM (dephN (c t) n) (idTensorMapLM (Φ t) _)).trace = 1
      rw [hD.trace_map, hV.trace_map, h2]⟩

theorem partialTraceRight_storageStateUnital (hc0 : ∀ t, 0 ≤ c t) (hc1 : ∀ t, c t ≤ 1)
    (hΦ : ∀ t, IsKrausCPTP (Φ t)) (t : ℕ) :
    partialTraceRight (storageStateUnital c Φ ρ₀ t) = partialTraceRight ρ₀ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [storageStateUnital]
    rw [partialTraceRight_idTensorMap (isKrausCPTP_dephN (by linarith [hc0 t]) (hc1 t) n),
      partialTraceRight_idTensorMap (hΦ t), ih]

section UnitalSteps

variable (hc0 : ∀ t, 0 ≤ c t) (hc1 : ∀ t, c t ≤ 1)
  (hΦ : ∀ t, IsKrausCPTP (Φ t)) (hUnital : ∀ t, Φ t 1 = 1)
  (hρ₀ : ρ₀.PosSemidef) (hρ₀1 : ρ₀.trace = 1)
include hc0 hc1 hΦ hρ₀ hρ₀1

theorem storageMidUnital_state (t : ℕ) :
    (idTensorMap (Φ t) (storageStateUnital c Φ ρ₀ t)).PosSemidef ∧
      (idTensorMap (Φ t) (storageStateUnital c Φ ρ₀ t)).trace = 1 := by
  obtain ⟨h1, h2⟩ := storageStateUnital_state hc0 hc1 hΦ hρ₀ hρ₀1 t
  have hV := idTensorMapLM_isKrausCPTP (δ := Fin r) (hΦ t)
  exact ⟨hV.map_posSemidef h1, by
    change (idTensorMapLM (Φ t) _).trace = 1
    rw [hV.trace_map, h2]⟩

theorem coherentInfo_storageStateUnital_le_mid (t : ℕ) :
    ∀ s, coherentInfo (storageStateUnital c Φ ρ₀ (t + 1 + s)) ≤
      coherentInfo (idTensorMap (Φ t) (storageStateUnital c Φ ρ₀ t)) := by
  intro s
  induction s with
  | zero =>
    obtain ⟨h1, h2⟩ := storageMidUnital_state hc0 hc1 hΦ hρ₀ hρ₀1 t
    exact coherentInfo_idTensorMap_le (isKrausCPTP_dephN (by linarith [hc0 t]) (hc1 t) n) h1 h2
  | succ s ih =>
    obtain ⟨h1, h2⟩ := storageMidUnital_state hc0 hc1 hΦ hρ₀ hρ₀1 (t + 1 + s)
    obtain ⟨g1, g2⟩ := storageStateUnital_state hc0 hc1 hΦ hρ₀ hρ₀1 (t + 1 + s)
    have a1 := coherentInfo_idTensorMap_le
      (isKrausCPTP_dephN (by linarith [hc0 (t + 1 + s)]) (hc1 (t + 1 + s)) n) h1 h2
    have a2 := coherentInfo_idTensorMap_le (hΦ (t + 1 + s)) g1 g2
    have heq : t + 1 + (s + 1) = (t + 1 + s) + 1 := by ring
    rw [heq]
    exact a1.trans (a2.trans ih)

include hUnital

theorem stateEntropy_storageStateUnital_ge (T : ℕ) :
    stateEntropy ρ₀ + ∑ t ∈ Finset.range T, (1 - c t) *
        coherentInfo (idTensorMap (Φ t) (storageStateUnital c Φ ρ₀ t)) ≤
      stateEntropy (storageStateUnital c Φ ρ₀ T) := by
  induction T with
  | zero => simp [storageStateUnital]
  | succ T ih =>
    obtain ⟨h1, h2⟩ := storageMidUnital_state hc0 hc1 hΦ hρ₀ hρ₀1 T
    obtain ⟨g1, _⟩ := storageStateUnital_state hc0 hc1 hΦ hρ₀ hρ₀1 T
    have a := stateEntropy_add_coherentInfo_le (hc0 T) (hc1 T) h1 h2
    have hu := stateEntropy_le_idTensorMap_unital (hΦ T) (hUnital T) g1
    rw [Finset.sum_range_succ]
    change _ ≤ stateEntropy (idTensorMap (dephN (c T) n)
      (idTensorMap (Φ T) (storageStateUnital c Φ ρ₀ T)))
    linarith

/-- **Coherence budget (step sum)** (Proposition `prop:budget`, R5 of `bgh-dephasing.tex`):
writing `σ t = (id ⊗ Φ t)(ρ_t)`, the cumulative dephasing gain
`∑_{t < T} (1 - c t) (S(E σ_t) - S(σ_t))` (which equals `∑_{t < T} (1 - c t) D(σ_t ‖ E σ_t)`) is
at most `S(ρ_T) - S(ρ₀)`. -/
theorem coherence_budget_unital_le_entropy_diff (T : ℕ) :
    ∑ t ∈ Finset.range T, (1 - c t) *
        (stateEntropy (idTensorMap (dephN 0 n) (idTensorMap (Φ t) (storageStateUnital c Φ ρ₀ t))) -
          stateEntropy (idTensorMap (Φ t) (storageStateUnital c Φ ρ₀ t))) ≤
      stateEntropy (storageStateUnital c Φ ρ₀ T) - stateEntropy ρ₀ := by
  induction T with
  | zero => simp [storageStateUnital]
  | succ T ih =>
    obtain ⟨h1, h2⟩ := storageMidUnital_state hc0 hc1 hΦ hρ₀ hρ₀1 T
    obtain ⟨g1, _⟩ := storageStateUnital_state hc0 hc1 hΦ hρ₀ hρ₀1 T
    have hprod := entropy_dephN_ge (hc0 T) (hc1 T) n (Fin r) _ h1 h2
    have hu := stateEntropy_le_idTensorMap_unital (hΦ T) (hUnital T) g1
    rw [Finset.sum_range_succ]
    change _ ≤ stateEntropy (idTensorMap (dephN (c T) n)
      (idTensorMap (Φ T) (storageStateUnital c Φ ρ₀ T))) - stateEntropy ρ₀
    linarith

end UnitalSteps

/-- **Storage bound with arbitrary unital operations** (Proposition `prop:unital`(a) of
`docs/new-results/bgh-dephasing.tex`): replacing unitaries between the dephasing layers by
arbitrary unital CPTP channels `Φ t` on `C` preserves
`(1 + ∑_{t < T} (1 - c t)) I_c(R⟩Q) ≤ n log 2 - S(ρ₀)`. -/
theorem storage_bound_unital (hc0 : ∀ t, 0 ≤ c t) (hc1 : ∀ t, c t ≤ 1)
    (hΦ : ∀ t, IsKrausCPTP (Φ t)) (hUnital : ∀ t, Φ t 1 = 1)
    (hρ₀ : ρ₀.PosSemidef) (hρ₀1 : ρ₀.trace = 1) (T : ℕ) {dQ : ℕ}
    {Dec : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin dQ) (Fin dQ) ℂ}
    (hDec : IsKrausCPTP Dec) :
    (1 + ∑ t ∈ Finset.range T, (1 - c t)) *
        coherentInfo (idTensorMap Dec (storageStateUnital c Φ ρ₀ T)) ≤
      n * Real.log 2 - stateEntropy ρ₀ := by
  obtain ⟨g1, g2⟩ := storageStateUnital_state hc0 hc1 hΦ hρ₀ hρ₀1 T
  set I := coherentInfo (storageStateUnital c Φ ρ₀ T) with hI
  have hdec : coherentInfo (idTensorMap Dec (storageStateUnital c Φ ρ₀ T)) ≤ I :=
    coherentInfo_idTensorMap_le hDec g1 g2
  have hS := stateEntropy_storageStateUnital_ge hc0 hc1 hΦ hUnital hρ₀ hρ₀1 T
  have hmid : ∀ t ∈ Finset.range T, (1 - c t) * I ≤ (1 - c t) *
      coherentInfo (idTensorMap (Φ t) (storageStateUnital c Φ ρ₀ t)) := by
    intro t ht
    have htT : t + 1 + (T - t - 1) = T := by
      have := Finset.mem_range.mp ht; omega
    have h := coherentInfo_storageStateUnital_le_mid hc0 hc1 hΦ hρ₀ hρ₀1 t (T - t - 1)
    rw [htT] at h
    exact mul_le_mul_of_nonneg_left h (by linarith [hc1 t])
  have hsum := Finset.sum_le_sum hmid
  rw [← Finset.sum_mul] at hsum
  have hlog := stateEntropy_le_mul_log_two (Fintype.card_fin _) g1.partialTraceLeft
    (by rw [trace_partialTraceLeft, g2])
  have hIdef : I = stateEntropy (partialTraceLeft (storageStateUnital c Φ ρ₀ T)) -
      stateEntropy (storageStateUnital c Φ ρ₀ T) := rfl
  have hpos : 0 ≤ 1 + ∑ t ∈ Finset.range T, (1 - c t) := by
    have : 0 ≤ ∑ t ∈ Finset.range T, (1 - c t) :=
      Finset.sum_nonneg fun t _ => by linarith [hc1 t]
    linarith
  calc (1 + ∑ t ∈ Finset.range T, (1 - c t)) *
        coherentInfo (idTensorMap Dec (storageStateUnital c Φ ρ₀ T))
      ≤ (1 + ∑ t ∈ Finset.range T, (1 - c t)) * I := mul_le_mul_of_nonneg_left hdec hpos
    _ ≤ n * Real.log 2 - stateEntropy ρ₀ := by nlinarith

/-- **Storage bound with unital operations at constant dephasing probability `p ∈ [0, 1/2]`**:
`(1 + 2 p T) I_c(R⟩Q) ≤ n log 2 - S(ρ₀)`. -/
theorem storage_bound_unital_const {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (hΦ : ∀ t, IsKrausCPTP (Φ t)) (hUnital : ∀ t, Φ t 1 = 1)
    (hρ₀ : ρ₀.PosSemidef) (hρ₀1 : ρ₀.trace = 1) (T : ℕ) {dQ : ℕ}
    {Dec : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin dQ) (Fin dQ) ℂ}
    (hDec : IsKrausCPTP Dec) :
    (1 + 2 * p * T) *
        coherentInfo (idTensorMap Dec (storageStateUnital (fun _ => 1 - 2 * p) Φ ρ₀ T)) ≤
      n * Real.log 2 - stateEntropy ρ₀ := by
  have h := storage_bound_unital (c := fun _ => 1 - 2 * p) (fun _ => by linarith)
    (fun _ => by linarith) hΦ hUnital hρ₀ hρ₀1 T hDec
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  convert h using 2
  ring

/-- **Storage time bound with unital operations**: `I_c(R⟩Q) ≥ κ > 0` forces
`2 p T ≤ n log 2 / κ - 1`. -/
theorem storage_time_bound_unital {p κ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (hκ : 0 < κ)
    (hΦ : ∀ t, IsKrausCPTP (Φ t)) (hUnital : ∀ t, Φ t 1 = 1)
    (hρ₀ : ρ₀.PosSemidef) (hρ₀1 : ρ₀.trace = 1) (T : ℕ) {dQ : ℕ}
    {Dec : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin dQ) (Fin dQ) ℂ}
    (hDec : IsKrausCPTP Dec)
    (hI : κ ≤ coherentInfo (idTensorMap Dec (storageStateUnital (fun _ => 1 - 2 * p) Φ ρ₀ T))) :
    2 * p * T ≤ n * Real.log 2 / κ - 1 := by
  have h := storage_bound_unital_const hp0 hp1 hΦ hUnital hρ₀ hρ₀1 T hDec
  have hS : 0 ≤ stateEntropy ρ₀ := stateEntropy_nonneg hρ₀ hρ₀1
  have hT : 0 ≤ 2 * p * (T : ℝ) := by positivity
  rw [le_sub_iff_add_le, le_div_iff₀ hκ]
  nlinarith

/-- **Coherence budget (full form)** (Proposition `prop:budget`, R5 of `bgh-dephasing.tex`):
with `σ_t = (id ⊗ Φ_t)(ρ_t)` and `0 < r`,
`∑_{t < T} (1 - c t) (S(E σ_t) - S(σ_t)) ≤ S(ρ_T) - S(ρ₀) ≤ n log 2 + S(R)_{ρ₀} - S(ρ₀)`. -/
theorem coherence_budget_unital [NeZero r] (hc0 : ∀ t, 0 ≤ c t) (hc1 : ∀ t, c t ≤ 1)
    (hΦ : ∀ t, IsKrausCPTP (Φ t)) (hUnital : ∀ t, Φ t 1 = 1)
    (hρ₀ : ρ₀.PosSemidef) (hρ₀1 : ρ₀.trace = 1) (T : ℕ) :
    ∑ t ∈ Finset.range T, (1 - c t) *
        (stateEntropy (idTensorMap (dephN 0 n) (idTensorMap (Φ t) (storageStateUnital c Φ ρ₀ t))) -
          stateEntropy (idTensorMap (Φ t) (storageStateUnital c Φ ρ₀ t))) ≤
      n * Real.log 2 + stateEntropy (partialTraceRight ρ₀) - stateEntropy ρ₀ := by
  have h1 := coherence_budget_unital_le_entropy_diff hc0 hc1 hΦ hUnital hρ₀ hρ₀1 T
  obtain ⟨g1, g2⟩ := storageStateUnital_state hc0 hc1 hΦ hρ₀ hρ₀1 T
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp (NeZero.pos r)
  have : Nonempty (Fin (2 ^ n)) := Fin.pos_iff_nonempty.mp (by positivity)
  have hsub := stateEntropy_subadditive g1 g2
  have hlog := stateEntropy_le_mul_log_two (Fintype.card_fin _) g1.partialTraceLeft
    (by rw [trace_partialTraceLeft, g2])
  have hR := partialTraceRight_storageStateUnital hc0 hc1 hΦ T (ρ₀ := ρ₀)
  rw [hR] at hsub
  linarith

/-- **Coherence budget at constant dephasing rate `p ∈ [0, 1/2]`**:
`2 p ∑_{t < T} (S(E σ_t) - S(σ_t)) ≤ n log 2 + S(R)_{ρ₀} - S(ρ₀)`. -/
theorem coherence_budget_unital_const [NeZero r] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (hΦ : ∀ t, IsKrausCPTP (Φ t)) (hUnital : ∀ t, Φ t 1 = 1)
    (hρ₀ : ρ₀.PosSemidef) (hρ₀1 : ρ₀.trace = 1) (T : ℕ) :
    2 * p * ∑ t ∈ Finset.range T,
        (stateEntropy (idTensorMap (dephN 0 n)
            (idTensorMap (Φ t) (storageStateUnital (fun _ => 1 - 2 * p) Φ ρ₀ t))) -
          stateEntropy (idTensorMap (Φ t) (storageStateUnital (fun _ => 1 - 2 * p) Φ ρ₀ t))) ≤
      n * Real.log 2 + stateEntropy (partialTraceRight ρ₀) - stateEntropy ρ₀ := by
  have h := coherence_budget_unital (c := fun _ => 1 - 2 * p) (fun _ => by linarith)
    (fun _ => by linarith) hΦ hUnital hρ₀ hρ₀1 T
  rw [Finset.mul_sum]
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun t _ => by ring

/-- **Coherence budget for the unitary storage model `storageState`**. -/
theorem coherence_budget [NeZero r] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    {U : ℕ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hU : ∀ t, (U t)ᴴ * U t = 1)
    (hρ₀ : ρ₀.PosSemidef) (hρ₀1 : ρ₀.trace = 1) (T : ℕ) :
    2 * p * ∑ t ∈ Finset.range T,
        (stateEntropy (idTensorMap (dephN 0 n)
            (idTensorMap (singleKrausMap (U t)) (storageState (fun _ => 1 - 2 * p) U ρ₀ t))) -
          stateEntropy (idTensorMap (singleKrausMap (U t))
            (storageState (fun _ => 1 - 2 * p) U ρ₀ t))) ≤
      n * Real.log 2 + stateEntropy (partialTraceRight ρ₀) - stateEntropy ρ₀ := by
  have hΦ : ∀ t, IsKrausCPTP (singleKrausMap (U t)) := fun t =>
    singleKrausMap_isKrausCPTP _ (hU t)
  have hUnital : ∀ t, singleKrausMap (U t) 1 = 1 := fun t => by
    rw [singleKrausMap_apply, Matrix.mul_one]
    exact mul_eq_one_comm.mp (hU t)
  have h := coherence_budget_unital_const hp0 hp1 hΦ hUnital hρ₀ hρ₀1 T
  simpa only [storageState_eq_unital] using h

end UnitalStorage

/-! ### Pinching bound from fidelity, fidelity storage bound, and space-time volume -/

section FidelityBounds

/-- Binary entropy in terms of `Real.negMulLog`:
`binEntropy x = negMulLog x + negMulLog (1 - x)`. -/
theorem binEntropy_eq_negMulLog_add (x : ℝ) :
    Real.binEntropy x = Real.negMulLog x + Real.negMulLog (1 - x) := by
  rw [Real.binEntropy, Real.negMulLog, Real.negMulLog, Real.log_inv, Real.log_inv]
  ring

/-- Symmetry of binary entropy: `binEntropy (1 - x) = binEntropy x`. -/
theorem binEntropy_one_sub (x : ℝ) : Real.binEntropy (1 - x) = Real.binEntropy x := by
  rw [binEntropy_eq_negMulLog_add, binEntropy_eq_negMulLog_add, sub_sub_cancel, add_comm]

/-- For `N ≥ 1`, `x ↦ binEntropy x + x log N` is monotone on `[0, N / (N + 1)]` (used in
Corollary `cor:fid` of `bgh-dephasing.tex` with `N = 4^m - 1`). -/
theorem monotoneOn_binEntropy_add_mul_log {N : ℝ} (hN : 1 ≤ N) :
    MonotoneOn (fun x : ℝ => Real.binEntropy x + x * Real.log N) (Set.Icc 0 (N / (N + 1))) := by
  have hN0 : 0 < N := by linarith
  have hN1 : 0 < N + 1 := by linarith
  have htop : N / (N + 1) < 1 := (div_lt_one hN1).2 (by linarith)
  let g : ℝ → ℝ := fun t => -(t * Real.log t) + -((1 - t) * Real.log (1 - t)) + t * Real.log N
  have hEq : (fun x : ℝ => Real.binEntropy x + x * Real.log N) = g := by
    funext t
    simp only [g, binEntropy_eq_negMulLog_add, Real.negMulLog]
    ring
  rw [hEq]
  have hcont : ContinuousOn g (Set.Icc 0 (N / (N + 1))) := by
    have hc1 : Continuous fun t : ℝ => -(t * Real.log t) := Real.continuous_mul_log.neg
    have hc2 : Continuous fun t : ℝ => -((1 - t) * Real.log (1 - t)) :=
      (Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).neg
    exact ((hc1.add hc2).add (continuous_id.mul continuous_const)).continuousOn
  have hhasDeriv : ∀ x ∈ interior (Set.Icc 0 (N / (N + 1))),
      HasDerivAt g (Real.log (N * (1 - x) / x)) x := by
    intro x hx
    rw [interior_Icc] at hx
    obtain ⟨hx0, hxu⟩ := hx
    have hx1 : 0 < 1 - x := by linarith
    have hd1 : HasDerivAt (fun t : ℝ => -(t * Real.log t)) (-(Real.log x + 1)) x := by
      have h := (hasDerivAt_id' x).fun_mul (Real.hasDerivAt_log hx0.ne')
      have h' : HasDerivAt (fun t : ℝ => t * Real.log t) (Real.log x + 1) x := by
        simpa [mul_inv_cancel₀ hx0.ne', add_comm] using h
      exact h'.fun_neg
    have hd2 : HasDerivAt (fun t : ℝ => -((1 - t) * Real.log (1 - t)))
        (Real.log (1 - x) + 1) x := by
      have hlin : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
      have hlog : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - x)) x :=
        hlin.log hx1.ne'
      have h := (hlin.fun_mul hlog).fun_neg
      convert h using 1
      field_simp
      ring
    have hd3 : HasDerivAt (fun t : ℝ => t * Real.log N) (Real.log N) x := by
      simpa using (hasDerivAt_id' x).fun_mul (hasDerivAt_const x (Real.log N))
    have hsum := (hd1.fun_add hd2).fun_add hd3
    convert hsum using 1
    rw [Real.log_div (mul_pos hN0 hx1).ne' hx0.ne', Real.log_mul hN0.ne' hx1.ne']
    ring
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (N / (N + 1))) hcont
    (fun x hx => (hhasDeriv x hx).differentiableAt.differentiableWithinAt) fun x hx => ?_
  rw [(hhasDeriv x hx).deriv]
  rw [interior_Icc] at hx
  obtain ⟨hx0, hxu⟩ := hx
  refine Real.log_nonneg ?_
  rw [one_le_div hx0]
  have hmul : x * (N + 1) < N := (lt_div_iff₀ hN1).1 hxu
  linarith

/-- If a positive semidefinite matrix `M` annihilates a unit vector `ψ`, then at least one of its
eigenvalues vanishes. -/
private theorem exists_eigenvalue_zero_of_mulVec_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : Matrix κ κ ℂ} (hM : M.PosSemidef) {ψ : κ → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    (hker : M *ᵥ ψ = 0) : ∃ i₀ : κ, hM.isHermitian.eigenvalues i₀ = 0 := by
  set V : Matrix κ κ ℂ := (hM.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ) with hVdef
  have hV_mem := hM.isHermitian.eigenvectorUnitary.property
  have hVVH : V * Vᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hV_mem
  set w : κ → ℂ := Vᴴ *ᵥ ψ with hwdef
  have hw_norm : ∑ i, ‖w i‖ ^ 2 = 1 := by
    have hC : star w ⬝ᵥ w = 1 := by
      rw [hwdef, star_mulVec, ← dotProduct_mulVec, Matrix.conjTranspose_conjTranspose,
        Matrix.mulVec_mulVec, hVVH, Matrix.one_mulVec, hψ]
    have hre := congrArg Complex.re hC
    simp only [dotProduct, Complex.re_sum, Complex.one_re, Pi.star_apply,
      RCLike.star_def] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hw_quad : ∑ i, hM.isHermitian.eigenvalues i * ‖w i‖ ^ 2 = 0 := by
    have hsp := hM.isHermitian.spectral_theorem
    have hM_eq : M = V * Matrix.diagonal (RCLike.ofReal ∘ hM.isHermitian.eigenvalues) * Vᴴ := by
      simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, hVdef] using hsp
    have hC : star ψ ⬝ᵥ (M *ᵥ ψ) = 0 := by rw [hker, dotProduct_zero]
    have hC' : star ψ ⬝ᵥ (M *ᵥ ψ) =
        ∑ i, (hM.isHermitian.eigenvalues i : ℂ) * (star (w i) * w i) := by
      conv_lhs => rw [hM_eq]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hwdef,
        Matrix.dotProduct_mulVec, ← Matrix.conjTranspose_conjTranspose V, ← Matrix.star_mulVec,
        ← hwdef]
      simp only [dotProduct, Matrix.mulVec_diagonal, Function.comp_apply,
        RCLike.ofReal_eq_complex_ofReal, Pi.star_apply]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hC'] at hC
    have hre := congrArg Complex.re hC
    have hnorm : ∀ i, (star (w i) * w i).re = ‖w i‖ ^ 2 := fun i => by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    simp only [Complex.re_sum, Complex.zero_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_ofReal_mul, hnorm i]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : κ, 0 < ‖w i₀‖ ^ 2 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ i, ‖w i‖ ^ 2 ≤ 0 := Finset.sum_nonpos fun i _ => hall i
    linarith
  refine ⟨i₀, ?_⟩
  have hterm_nonneg : ∀ i ∈ (Finset.univ : Finset κ),
      0 ≤ hM.isHermitian.eigenvalues i * ‖w i‖ ^ 2 := fun i _ =>
    mul_nonneg (hM.eigenvalues_nonneg i) (sq_nonneg _)
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).1 hw_quad i₀ (Finset.mem_univ i₀)
  exact (mul_eq_zero.1 h0).resolve_right hi₀.ne'

/-- **Pinching entropy bound from fidelity to a pure state** (used in Corollary `cor:fid` of
`docs/new-results/bgh-dephasing.tex`): for a density matrix `ω` on a space of dimension `D ≥ 2`
and a unit vector `ψ`, with fidelity `F = ⟨ψ, ω ψ⟩`,
`0 ≤ F ≤ 1` and `S(ω) ≤ binEntropy F + (1 - F) log (D - 1)`. -/
theorem stateEntropy_le_binEntropy_add_mul_log {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hD : 2 ≤ Fintype.card κ) {ω : Matrix κ κ ℂ} (hω : ω.PosSemidef) (hω1 : ω.trace = 1)
    {ψ : κ → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    let F := (star ψ ⬝ᵥ (ω *ᵥ ψ)).re
    0 ≤ F ∧ F ≤ 1 ∧
      stateEntropy ω ≤ Real.binEntropy F + (1 - F) * Real.log ((Fintype.card κ : ℝ) - 1) := by
  intro F
  let P : Matrix κ κ ℂ := vecMulVec ψ (star ψ)
  let Q : Matrix κ κ ℂ := 1 - P
  have hP_herm : Pᴴ = P := by
    ext i j; simp [P, Matrix.conjTranspose_apply, vecMulVec_apply, mul_comm]
  have hQ_herm : Qᴴ = Q := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP_herm]
  have hPP : P * P = P := by
    ext i j
    simp only [P, Matrix.mul_apply, vecMulVec_apply, Pi.star_apply]
    calc ∑ k, ψ i * star (ψ k) * (ψ k * star (ψ j))
        = ψ i * (∑ k, star (ψ k) * ψ k) * star (ψ j) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = ψ i * star (ψ j) := by
          change ψ i * (star ψ ⬝ᵥ ψ) * star (ψ j) = _
          rw [hψ, mul_one]
  have hQQ : Q * Q = Q := by
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPP, sub_self,
      sub_zero]
  have hPQ : P * Q = 0 := by
    simp only [Q, Matrix.mul_sub, Matrix.mul_one, hPP, sub_self]
  have hP_tr : P.trace = 1 := by
    have : P.trace = star ψ ⬝ᵥ ψ := by
      simp only [Matrix.trace, Matrix.diag, P, vecMulVec_apply, dotProduct, Pi.star_apply]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [this, hψ]
  have hQ_mulVec_ψ : Q *ᵥ ψ = 0 := by
    have hPψ : P *ᵥ ψ = ψ := by
      ext i
      simp only [P, Matrix.mulVec, dotProduct, vecMulVec_apply]
      calc ∑ j, ψ i * star (ψ j) * ψ j
          = ψ i * ∑ j, star (ψ j) * ψ j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = ψ i := by change ψ i * (star ψ ⬝ᵥ ψ) = _; rw [hψ, mul_one]
    rw [show Q *ᵥ ψ = (1 - P) *ᵥ ψ from rfl, Matrix.sub_mulVec, Matrix.one_mulVec, hPψ, sub_self]
  have hF_nonneg : 0 ≤ F :=
    (RCLike.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.1 hω).2 ψ)).1
  have hF_im : (star ψ ⬝ᵥ (ω *ᵥ ψ)).im = 0 :=
    (RCLike.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.1 hω).2 ψ)).2
  have hF_eq : (F : ℂ) = star ψ ⬝ᵥ (ω *ᵥ ψ) := Complex.ext rfl (by simp [hF_im])
  have hPωP : P * ω * P = (F : ℂ) • P := by
    ext i j
    simp only [Matrix.mul_apply, P, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, hF_eq,
      dotProduct, Matrix.mulVec, Pi.star_apply]
    rw [Finset.sum_mul]
    calc ∑ k, (∑ l, ψ i * star (ψ l) * ω l k) * (ψ k * star (ψ j))
        = ∑ l, ∑ k, ψ i * star (ψ l) * ω l k * (ψ k * star (ψ j)) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
      _ = ∑ l, star (ψ l) * (∑ k, ω l k * ψ k) * (ψ i * star (ψ j)) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
  have hM_psd : (Q * ω * Q).PosSemidef := by
    have h := hω.mul_mul_conjTranspose_same Q
    rwa [hQ_herm] at h
  have hPωP_psd : (P * ω * P).PosSemidef := by
    have h := hω.mul_mul_conjTranspose_same P
    rwa [hP_herm] at h
  have hM_tr : (Q * ω * Q).trace = ((1 - F : ℝ) : ℂ) := by
    have h1 : (P * ω * P + Q * ω * Q).trace = ω.trace := by
      rw [Matrix.trace_add, Matrix.trace_mul_cycle, hPP, Matrix.trace_mul_cycle, hQQ,
        ← Matrix.trace_add, ← Matrix.add_mul, show P + Q = 1 by simp [Q], Matrix.one_mul]
    have h2 : (P * ω * P).trace = (F : ℂ) := by
      rw [hPωP, Matrix.trace_smul, hP_tr, smul_eq_mul, mul_one]
    rw [Matrix.trace_add, h2, hω1] at h1
    push_cast
    linear_combination h1
  have hF_le_one : F ≤ 1 := by
    have htr0 : 0 ≤ (Q * ω * Q).trace.re := (RCLike.nonneg_iff.mp hM_psd.trace_nonneg).1
    rw [hM_tr, Complex.ofReal_re] at htr0
    linarith
  refine ⟨hF_nonneg, hF_le_one, ?_⟩
  -- Pinching channel `pinch(X) = P X P + Q X Q` is unital CPTP
  let pinch : Matrix κ κ ℂ →ₗ[ℂ] Matrix κ κ ℂ :=
    { toFun := fun X => P * X * P + Q * X * Q
      map_add' := fun X Y => by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun c X => by
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add, RingHom.id_apply] }
  have hpinch_cptp : IsKrausCPTP pinch := by
    refine ⟨2, ![P, Q], fun X => ?_, ?_⟩
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hP_herm, hQ_herm,
        pinch]
      rfl
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hP_herm, hQ_herm,
        hPP, hQQ, Q, add_sub_cancel]
  have hpinch_unital : pinch 1 = 1 := by
    change P * 1 * P + Q * 1 * Q = 1
    rw [Matrix.mul_one, Matrix.mul_one, hPP, hQQ]
    simp [Q]
  have hpinch : stateEntropy ω ≤ stateEntropy (P * ω * P + Q * ω * Q) :=
    stateEntropy_le_of_unital hpinch_cptp hpinch_unital hω
  have hsub : stateEntropy (P * ω * P + Q * ω * Q) ≤
      stateEntropy (P * ω * P) + stateEntropy (Q * ω * Q) := by
    rw [stateEntropy_eq (hPωP_psd.add hM_psd).isHermitian,
      stateEntropy_eq hPωP_psd.isHermitian, stateEntropy_eq hM_psd.isHermitian]
    exact vonNeumannEntropy_add_le hPωP_psd hM_psd
  have hSP : stateEntropy (P * ω * P) = Real.negMulLog F := by
    have hP_psd : P.PosSemidef := posSemidef_vecMulVec_self_star' ψ
    have hS0 : stateEntropy P = 0 := stateEntropy_vecMulVec hψ
    have hsm : (F : ℂ) • P = F • P := by ext i j; simp [Complex.real_smul]
    rw [stateEntropy_eq hPωP_psd.isHermitian]
    have h1 := vonNeumannEntropy_real_smul F hP_psd.isHermitian
      (by rw [← hsm, ← hPωP]; exact hPωP_psd.isHermitian)
    rw [← stateEntropy_eq hP_psd.isHermitian, hS0, mul_zero, zero_add, hP_tr, Complex.one_re,
      mul_one] at h1
    exact (vonNeumannEntropy_congr (by rw [hPωP, hsm]) _ _).trans h1
  -- `Q * ω * Q` kills `ψ`, so at least one of its eigenvalues is `0`
  have hM_ker : (Q * ω * Q) *ᵥ ψ = 0 := by
    rw [← Matrix.mulVec_mulVec, hQ_mulVec_ψ, Matrix.mulVec_zero]
  set M := Q * ω * Q with hMdef
  obtain ⟨i₀, heig0⟩ := exists_eigenvalue_zero_of_mulVec_zero hM_psd hψ hM_ker
  -- Bound `stateEntropy M` on the remaining `D - 1` eigenvalues by Jensen
  let s : Finset κ := Finset.univ.erase i₀
  have hs_card : (s.card : ℝ) = (Fintype.card κ : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
      Nat.cast_sub (by omega : 1 ≤ Fintype.card κ), Nat.cast_one]
  have hNpos : (0 : ℝ) < (Fintype.card κ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card κ := by exact_mod_cast hD
    linarith
  have hs_sum : ∑ i ∈ s, hM_psd.isHermitian.eigenvalues i = 1 - F := by
    have hall : ∑ i, hM_psd.isHermitian.eigenvalues i = 1 - F := by
      have htr := hM_psd.isHermitian.trace_eq_sum_eigenvalues
      rw [hM_tr] at htr
      have hre := congrArg Complex.re htr
      simpa using hre.symm
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), heig0, zero_add] at hall
    exact hall
  have hSM : stateEntropy M ≤ Real.negMulLog (1 - F) +
      (1 - F) * Real.log ((Fintype.card κ : ℝ) - 1) := by
    rw [stateEntropy_eq hM_psd.isHermitian, vonNeumannEntropy,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), heig0, Real.negMulLog_zero,
      zero_add]
    set N : ℝ := (Fintype.card κ : ℝ) - 1
    have hw1 : ∑ _i ∈ s, (1 / N) = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, hs_card]
      field_simp
    have hj := Real.concaveOn_negMulLog.le_map_sum (t := s) (w := fun _ => 1 / N)
      (p := hM_psd.isHermitian.eigenvalues) (fun _ _ => by positivity) hw1
      (fun i _ => hM_psd.eigenvalues_nonneg i)
    simp only [smul_eq_mul, ← Finset.mul_sum, hs_sum] at hj
    have hmul := mul_le_mul_of_nonneg_left hj hNpos.le
    rw [← mul_assoc, mul_one_div_cancel hNpos.ne', one_mul] at hmul
    refine hmul.trans_eq ?_
    by_cases h1F : 1 - F = 0
    · simp [h1F, Real.negMulLog_zero]
    · rw [one_div, ← div_eq_inv_mul, Real.negMulLog, Real.negMulLog,
        Real.log_div h1F hNpos.ne']
      field_simp
      ring
  rw [binEntropy_eq_negMulLog_add]
  linarith

/-- The maximally mixed state on `Fin d` (`0 < d`) has entropy `log d`. -/
theorem stateEntropy_maxMixed_fin {d : ℕ} [NeZero d] :
    stateEntropy (((d : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) = Real.log d := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have hdiag : (((d : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) =
      Matrix.diagonal (fun _ : Fin d => (((d : ℝ)⁻¹ : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hH : (Matrix.diagonal (fun _ : Fin d => (((d : ℝ)⁻¹ : ℝ) : ℂ))).IsHermitian := by
    rw [Matrix.isHermitian_diagonal_iff]; intro _; exact Complex.conj_ofReal _
  rw [hdiag, stateEntropy_eq hH, vonNeumannEntropy_diagonal]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.negMulLog,
    Real.log_inv]
  field_simp

/-- The fidelity-loss quantity `δ_m(ε) = (2 h(ε) + 2 ε log (4^m - 1)) / log 2` of
Corollary `cor:fid` (`docs/new-results/bgh-dephasing.tex`). -/
noncomputable def fidelityLoss (m : ℕ) (ε : ℝ) : ℝ :=
  (2 * Real.binEntropy ε + 2 * ε * Real.log (((4 ^ m : ℕ) : ℝ) - 1)) / Real.log 2

/-- **Fidelity form of the storage bound** (Corollary `cor:fid` of
`docs/new-results/bgh-dephasing.tex`, with the Lean-proved constant `2 p`). Suppose `m ≥ 1`
qubits are stored using an `n`-qubit register under dephasing rate `p ∈ [0, 1/2]` and arbitrary
unital operations `Φ t`, with the reference `R = Fin (2 ^ m)` initially maximally mixed
(`partialTraceRight ρ₀ = (2^m)⁻¹ • 1`, as for `ρ₀ = Φ⁺_{RA} ⊗ σ`). If the decoded state
`ω = (id ⊗ Dec) ρ_T` on `Fin (2^m) × Fin (2^m)` has fidelity `⟨ψ, ω ψ⟩ ≥ 1 - ε` to a pure state
`ψ` (e.g. `Φ⁺`) with `0 ≤ ε ≤ 1 - 1 / 4^m`, then
1. `I_c(R⟩Q)_ω ≥ m log 2 - 2 (h(ε) + ε log (4^m - 1))`, and
2. `(1 + 2 p T) (m - δ_m(ε)) ≤ n`. -/
theorem storage_fidelity_bound_unital {m n : ℕ} (hm : 1 ≤ m) {p ε : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 - 1 / ((4 ^ m : ℕ) : ℝ))
    {Φ : ℕ → (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)}
    (hΦ : ∀ t, IsKrausCPTP (Φ t)) (hUnital : ∀ t, Φ t 1 = 1)
    {ρ₀ : Matrix (Fin (2 ^ m) × Fin (2 ^ n)) (Fin (2 ^ m) × Fin (2 ^ n)) ℂ}
    (hρ₀ : ρ₀.PosSemidef) (hρ₀1 : ρ₀.trace = 1)
    (hR₀ : partialTraceRight ρ₀ = ((((2 ^ m : ℕ) : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin (2 ^ m)) _ ℂ)))
    (T : ℕ)
    {Dec : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ}
    (hDec : IsKrausCPTP Dec)
    {ψ : Fin (2 ^ m) × Fin (2 ^ m) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    (hF : 1 - ε ≤ (star ψ ⬝ᵥ
      (idTensorMap Dec (storageStateUnital (fun _ => 1 - 2 * p) Φ ρ₀ T) *ᵥ ψ)).re) :
    let ω := idTensorMap Dec (storageStateUnital (fun _ => 1 - 2 * p) Φ ρ₀ T)
    (m : ℝ) * Real.log 2 - 2 * (Real.binEntropy ε + ε * Real.log (((4 ^ m : ℕ) : ℝ) - 1)) ≤
        coherentInfo ω ∧
      (1 + 2 * p * T) * ((m : ℝ) - fidelityLoss m ε) ≤ n := by
  intro ω
  have : NeZero (2 ^ m) := ⟨by positivity⟩
  have : Nonempty (Fin (2 ^ m)) := Fin.pos_iff_nonempty.mp (by positivity)
  have hcard : Fintype.card (Fin (2 ^ m) × Fin (2 ^ m)) = 4 ^ m := by
    rw [Fintype.card_prod, Fintype.card_fin, ← mul_pow]; norm_num
  have h4m : 4 ≤ 4 ^ m := by
    have : 4 ^ 1 ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    simpa using this
  have hD2 : 2 ≤ Fintype.card (Fin (2 ^ m) × Fin (2 ^ m)) := by omega
  obtain ⟨g1, g2⟩ := storageStateUnital_state (c := fun _ => 1 - 2 * p) (fun _ => by linarith)
    (fun _ => by linarith) hΦ hρ₀ hρ₀1 T
  have hω_psd : ω.PosSemidef :=
    (idTensorMapLM_isKrausCPTP (δ := Fin (2 ^ m)) hDec).map_posSemidef g1
  have hω1 : ω.trace = 1 := by
    change (idTensorMapLM (δ := Fin (2 ^ m)) Dec _).trace = 1
    rw [(idTensorMapLM_isKrausCPTP (δ := Fin (2 ^ m)) hDec).trace_map, g2]
  have hRω : partialTraceRight ω =
      ((((2 ^ m : ℕ) : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin (2 ^ m)) _ ℂ)) := by
    rw [partialTraceRight_idTensorMap hDec,
      partialTraceRight_storageStateUnital (fun _ => by linarith) (fun _ => by linarith) hΦ T, hR₀]
  have hSR : stateEntropy (partialTraceRight ω) = (m : ℝ) * Real.log 2 := by
    rw [hRω, stateEntropy_maxMixed_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hAL := coherentInfo_ge_entropy_sub_two_mul hω_psd hω1
  rw [hSR] at hAL
  obtain ⟨hF0, hF1, hpinch⟩ := stateEntropy_le_binEntropy_add_mul_log hD2 hω_psd hω1 hψ
  rw [hcard, ← binEntropy_one_sub] at hpinch
  set N : ℝ := ((4 ^ m : ℕ) : ℝ) - 1
  have hN1 : 1 ≤ N := by
    have : (4 : ℝ) ≤ ((4 ^ m : ℕ) : ℝ) := by exact_mod_cast h4m
    linarith
  have hNtop : N / (N + 1) = 1 - 1 / ((4 ^ m : ℕ) : ℝ) := by
    have h4pos : (0 : ℝ) < ((4 ^ m : ℕ) : ℝ) := by positivity
    simp only [N]
    field_simp
    ring
  have h1F_le_ε : 1 - (star ψ ⬝ᵥ (ω *ᵥ ψ)).re ≤ ε := by linarith
  have hmono := monotoneOn_binEntropy_add_mul_log hN1
    (show 1 - (star ψ ⬝ᵥ (ω *ᵥ ψ)).re ∈ Set.Icc 0 (N / (N + 1)) from
      ⟨by linarith, by rw [hNtop]; linarith⟩)
    (show ε ∈ Set.Icc 0 (N / (N + 1)) from ⟨hε0, by rw [hNtop]; exact hε1⟩)
    h1F_le_ε
  have hSω : stateEntropy ω ≤ Real.binEntropy ε + ε * Real.log N := by
    have h1 := hpinch.trans hmono
    simpa [N] using h1
  have hI : (m : ℝ) * Real.log 2 - 2 * (Real.binEntropy ε + ε * Real.log N) ≤ coherentInfo ω := by
    linarith
  refine ⟨hI, ?_⟩
  have hstor := storage_bound_unital_const hp0 hp1 hΦ hUnital hρ₀ hρ₀1 T hDec
  have hS0 : 0 ≤ stateEntropy ρ₀ := stateEntropy_nonneg hρ₀ hρ₀1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcoef : 0 ≤ 1 + 2 * p * T := by positivity
  have hI' : ((m : ℝ) - fidelityLoss m ε) * Real.log 2 ≤ coherentInfo ω := by
    rw [fidelityLoss, sub_mul, div_mul_cancel₀ _ hlog2.ne']
    linarith
  have hmul : (1 + 2 * p * T) * (((m : ℝ) - fidelityLoss m ε) * Real.log 2) ≤
      (n : ℝ) * Real.log 2 := by
    have h1 := mul_le_mul_of_nonneg_left hI' hcoef
    linarith
  rw [← mul_assoc] at hmul
  exact le_of_mul_le_mul_right hmul hlog2

/-- Uniform bound on `fidelityLoss m ε / m` for `m ≥ 1` and `0 ≤ ε ≤ 1 / 20`:
`fidelityLoss m ε ≤ (4 / 5) * m`, so `m - fidelityLoss m ε ≥ (1 / 5) * m`. -/
theorem fidelityLoss_le_four_fifths_mul {m : ℕ} (hm : 1 ≤ m) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 20) :
    fidelityLoss m ε ≤ (4 / 5 : ℝ) * m := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by
    have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have he0 : 0 < Real.exp 1 := Real.exp_pos 1
    have h2 : Real.exp 2 < (2 : ℝ) ^ (3 : ℕ) := by
      have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [hsq]
      nlinarith
    have hlog := Real.log_lt_log (Real.exp_pos 2) h2
    rw [Real.log_exp, Real.log_pow] at hlog
    norm_num at hlog
    linarith
  have hlog2pos : 0 < Real.log 2 := by linarith
  have hbin_mono : Real.binEntropy ε ≤ Real.binEntropy (1 / 20) := by
    have h := monotoneOn_binEntropy_add_mul_log (N := 1) le_rfl
      (show ε ∈ Set.Icc 0 (1 / (1 + 1)) from ⟨hε0, by linarith⟩)
      (show (1 / 20 : ℝ) ∈ Set.Icc 0 (1 / (1 + 1)) from ⟨by norm_num, by norm_num⟩) hε
    simpa [Real.log_one] using h
  have hlog20 : Real.log 20 ≤ 4 * Real.log 2 + 1 / 4 := by
    have h1 : Real.log (20 / 16) ≤ 20 / 16 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have h2 : Real.log 20 - Real.log 16 = Real.log (20 / 16) :=
      (Real.log_div (by norm_num) (by norm_num)).symm
    have h3 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith
  have hlog2019 : Real.log (20 / 19) ≤ 1 / 19 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 20 / 19 by norm_num)
    linarith
  have hbin20 : Real.binEntropy (1 / 20) ≤ (1 / 5) * Real.log 2 + 1 / 16 := by
    rw [Real.binEntropy]
    have h1 : ((1 / 20 : ℝ)⁻¹) = 20 := by norm_num
    have h2 : (1 - (1 / 20 : ℝ))⁻¹ = 20 / 19 := by norm_num
    rw [h1, h2]
    nlinarith
  have hlog4m : Real.log (((4 ^ m : ℕ) : ℝ) - 1) ≤ 2 * (m : ℝ) * Real.log 2 := by
    have h4m : (4 : ℝ) ≤ ((4 ^ m : ℕ) : ℝ) := by
      have : 4 ^ 1 ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      exact_mod_cast (by simpa using this : 4 ≤ 4 ^ m)
    have h1 : Real.log (((4 ^ m : ℕ) : ℝ) - 1) ≤ Real.log ((4 ^ m : ℕ) : ℝ) :=
      Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.log ((4 ^ m : ℕ) : ℝ) = 2 * (m : ℝ) * Real.log 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← pow_mul,
        Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  rw [fidelityLoss, div_le_iff₀ hlog2pos]
  have hmlog : 0 ≤ (m : ℝ) * Real.log 2 := by positivity
  have hterm2 : 2 * ε * Real.log (((4 ^ m : ℕ) : ℝ) - 1) ≤ (1 / 5 : ℝ) * m * Real.log 2 := by
    have hle1 : 2 * ε * Real.log (((4 ^ m : ℕ) : ℝ) - 1) ≤ 2 * ε * (2 * (m : ℝ) * Real.log 2) :=
      mul_le_mul_of_nonneg_left hlog4m (by linarith)
    nlinarith
  have hterm1 : 2 * Real.binEntropy ε ≤ (3 / 5 : ℝ) * m * Real.log 2 := by
    nlinarith
  nlinarith

/-- **Space-time volume bound** (Corollary `cor:ab` of `docs/new-results/bgh-dephasing.tex`,
with the Lean-proved constant `2 p`): storing `m ≥ 1` qubits with fidelity `≥ 1 - ε`
(`0 ≤ ε ≤ 1 / 20`) for `T` steps under dephasing rate `p ∈ [0, 1/2]` and arbitrary unital
operations requires `m (1 + 2 p T) ≤ 5 n` (hence `m T = O(n / p)`, and any universal simulation on
`m = Θ(n^a)` qubits for `T = Θ(n^b)` steps requires `a + b ≤ 1`). -/
theorem spacetime_volume_bound {m n : ℕ} (hm : 1 ≤ m) {p ε : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 20)
    {Φ : ℕ → (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)}
    (hΦ : ∀ t, IsKrausCPTP (Φ t)) (hUnital : ∀ t, Φ t 1 = 1)
    {ρ₀ : Matrix (Fin (2 ^ m) × Fin (2 ^ n)) (Fin (2 ^ m) × Fin (2 ^ n)) ℂ}
    (hρ₀ : ρ₀.PosSemidef) (hρ₀1 : ρ₀.trace = 1)
    (hR₀ : partialTraceRight ρ₀ = ((((2 ^ m : ℕ) : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin (2 ^ m)) _ ℂ)))
    (T : ℕ)
    {Dec : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ}
    (hDec : IsKrausCPTP Dec)
    {ψ : Fin (2 ^ m) × Fin (2 ^ m) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    (hF : 1 - ε ≤ (star ψ ⬝ᵥ
      (idTensorMap Dec (storageStateUnital (fun _ => 1 - 2 * p) Φ ρ₀ T) *ᵥ ψ)).re) :
    (m : ℝ) * (1 + 2 * p * T) ≤ 5 * n := by
  have h4m : (4 : ℝ) ≤ ((4 ^ m : ℕ) : ℝ) := by
    have : 4 ^ 1 ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    exact_mod_cast (by simpa using this : 4 ≤ 4 ^ m)
  have hε1 : ε ≤ 1 - 1 / ((4 ^ m : ℕ) : ℝ) := by
    have hinv : 1 / ((4 ^ m : ℕ) : ℝ) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) h4m
    linarith
  have hfid := (storage_fidelity_bound_unital hm hp0 hp1 hε0 hε1 hΦ hUnital hρ₀ hρ₀1 hR₀ T hDec
    hψ hF).2
  have hloss := fidelityLoss_le_four_fifths_mul hm hε0 hε
  have hcoef : 0 ≤ 1 + 2 * p * T := by positivity
  nlinarith

end FidelityBounds

/-! ### Hilbert–Schmidt gap in BGH Theorem 5.2 (Remark `rem:hs`) -/

section HilbertSchmidtGap

/-- The maximally entangled EPR state vector `|Φ⁺⟩ = (|00⟩ + |11⟩) / √2` on `Fin 2 × Fin 2`. -/
noncomputable def eprVec : Fin 2 × Fin 2 → ℂ :=
  fun p => if p.1 = p.2 then (Real.sqrt 2 : ℂ)⁻¹ else 0

theorem eprVec_norm : star eprVec ⬝ᵥ eprVec = 1 := by
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [dotProduct, Fintype.sum_prod_type]
  simp only [Pi.star_apply, eprVec, Fin.sum_univ_two, ite_true, ite_false,
    zero_ne_one, one_ne_zero, mul_zero, add_zero, zero_add, Complex.star_def,
    map_inv₀, Complex.conj_ofReal]
  rw [hsq]
  norm_num

/-- The EPR density matrix `Φ⁺ = |Φ⁺⟩⟨Φ⁺|` on `Fin 2 × Fin 2`. -/
noncomputable def eprMat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.vecMulVec eprVec (star eprVec)

theorem eprMat_posSemidef : eprMat.PosSemidef :=
  posSemidef_vecMulVec_self_star eprVec

theorem eprMat_trace : eprMat.trace = 1 := by
  rw [eprMat, Matrix.trace]
  have h : ∑ i : Fin 2 × Fin 2, Matrix.vecMulVec eprVec (star eprVec) i i =
      star eprVec ⬝ᵥ eprVec := by
    rw [dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.vecMulVec_apply, mul_comm]
  simpa [Matrix.diag_apply, h] using eprVec_norm

theorem eprMat_sq : eprMat * eprMat = eprMat := by
  ext i j
  rw [eprMat, Matrix.mul_apply]
  calc ∑ k : Fin 2 × Fin 2,
        Matrix.vecMulVec eprVec (star eprVec) i k * Matrix.vecMulVec eprVec (star eprVec) k j
      = eprVec i * (∑ k : Fin 2 × Fin 2, star eprVec k * eprVec k) * star eprVec j := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Matrix.vecMulVec_apply]; ring
    _ = eprVec i * (star eprVec ⬝ᵥ eprVec) * star eprVec j := rfl
    _ = Matrix.vecMulVec eprVec (star eprVec) i j := by
        rw [eprVec_norm, mul_one]; rfl

theorem partialTraceLeft_eprMat :
    partialTraceLeft eprMat = ((2 : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  ext a b
  rw [partialTraceLeft_apply, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;>
    simp [eprMat, Matrix.vecMulVec_apply, eprVec, Complex.conj_ofReal, hsq]

theorem coherentInfo_eprMat : coherentInfo eprMat = Real.log 2 := by
  rw [coherentInfo, partialTraceLeft_eprMat, eprMat,
    stateEntropy_vecMulVec eprVec_norm, sub_zero]
  have h := stateEntropy_maxMixed_fin (d := 2)
  simpa using h

/-- Linear map implementing the partial trace over `γ` on `β × γ → β`. -/
noncomputable def partialTraceRightLM (β γ : Type*) [Fintype γ] :
    Matrix (β × γ) (β × γ) ℂ →ₗ[ℂ] Matrix β β ℂ where
  toFun := partialTraceRight
  map_add' X Y := by
    ext i j
    simp [partialTraceRight_apply, Finset.sum_add_distrib]
  map_smul' c X := by
    ext i j
    simp [partialTraceRight_apply, Finset.mul_sum]

theorem isKrausCPTP_partialTraceRightLM (β γ : Type*) [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] :
    IsKrausCPTP (partialTraceRightLM β γ) := by
  let K : γ → Matrix β (β × γ) ℂ := fun c b p => if b = p.1 ∧ c = p.2 then 1 else 0
  refine ⟨Fintype.card γ, fun k => K ((Fintype.equivFin γ).symm k), ?_, ?_⟩
  · intro X
    dsimp only
    rw [Equiv.sum_comp (Fintype.equivFin γ).symm (fun c => K c * X * (K c)ᴴ)]
    ext a b
    simp only [partialTraceRightLM, LinearMap.coe_mk, AddHom.coe_mk, partialTraceRight_apply,
      Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single c]
      · rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single c]
          · simp [K]
          · intro c' _ hc'; simp [K, Ne.symm hc']
          · simp
        · intro a' _ ha'; simp [K, Ne.symm ha']
        · simp
      · intro c' _ hc'; simp [K, Ne.symm hc']
      · simp
    · intro b' _ hb'; simp [K, Ne.symm hb']
    · simp
  · dsimp only
    rw [Equiv.sum_comp (Fintype.equivFin γ).symm (fun c => (K c)ᴴ * K c)]
    ext ⟨a₁, c₁⟩ ⟨a₂, c₂⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Prod.mk.injEq]
    rw [Finset.sum_eq_single c₁]
    · rw [Finset.sum_eq_single a₁]
      · by_cases h1 : a₁ = a₂
        · by_cases h2 : c₁ = c₂
          · subst h1; subst h2; simp [K]
          · subst h1; simp [K, h2]
        · simp [K, h1]
      · intro b _ hb; simp [K, hb]
      · simp
    · intro c _ hc; simp [K, hc]
    · simp

/-- The `n = m + 1`-qubit state `Φ⁺_{RQ} ⊗ (I / 2^m)` of Remark `rem:hs`
(`docs/new-results/bgh-dephasing.tex`), stored on `R = Fin 2` and `C = Fin 2 × Fin (2 ^ m)`. -/
noncomputable def hsState (m : ℕ) :
    Matrix (Fin 2 × (Fin 2 × Fin (2 ^ m))) (Fin 2 × (Fin 2 × Fin (2 ^ m))) ℂ :=
  (eprMat ⊗ₖ ((((2 ^ m : ℕ) : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ))).submatrix
    (Equiv.prodAssoc (Fin 2) (Fin 2) (Fin (2 ^ m))).symm
    (Equiv.prodAssoc (Fin 2) (Fin 2) (Fin (2 ^ m))).symm

/-- The maximally mixed separable product state `(I/4)_{RQ} ⊗ (I / 2^m) = (I/2)_R ⊗ (I/2^{m+1})_C`
of Remark `rem:hs`. -/
noncomputable def hsSepState (m : ℕ) :
    Matrix (Fin 2 × (Fin 2 × Fin (2 ^ m))) (Fin 2 × (Fin 2 × Fin (2 ^ m))) ℂ :=
  ((((4 : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) ⊗ₖ
    ((((2 ^ m : ℕ) : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ))).submatrix
    (Equiv.prodAssoc (Fin 2) (Fin 2) (Fin (2 ^ m))).symm
    (Equiv.prodAssoc (Fin 2) (Fin 2) (Fin (2 ^ m))).symm

/-- **Hilbert–Schmidt gap in BGH Theorem 5.2** (Remark `rem:hs` of
`docs/new-results/bgh-dephasing.tex`): for every `m : ℕ` (so `n = m + 1` qubits in `C`),
`ρ = Φ⁺_{RQ} ⊗ (I / 2^m)` and the product (hence separable) state
`σ = (I / 2)_R ⊗ (I / 2^{m+1})_C` satisfy:
1. Both `ρ` and `σ` are valid density matrices (`PosSemidef`, `trace = 1`), and `σ` is a product
   state across `R : C`;
2. Their exact squared Hilbert–Schmidt distance is `tr((ρ - σ)ᴴ (ρ - σ)) = (3 / 4) 2^{-m}`, hence
   `‖ρ - σ‖₂ = (√3 / 2) 2^{-m/2}` (exponentially small in `n`);
3. Yet the CPTP partial-trace decoder `Dec = tr_{aux}` recovers `Φ⁺` with entanglement fidelity `1`
   and maximal coherent information `log 2`. -/
theorem hilbertSchmidt_gap_example (m : ℕ) :
    (hsState m).PosSemidef ∧ (hsState m).trace = 1 ∧
    (hsSepState m).PosSemidef ∧ (hsSepState m).trace = 1 ∧
    hsSepState m =
      ((((2 : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ
        ((((2 ^ (m + 1) : ℕ) : ℝ)⁻¹ : ℂ) •
          (1 : Matrix (Fin 2 × Fin (2 ^ m)) (Fin 2 × Fin (2 ^ m)) ℂ))) ∧
    ((hsState m - hsSepState m)ᴴ * (hsState m - hsSepState m)).trace =
      (((3 / 4 : ℝ) * ((2 ^ m : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) ∧
    Real.sqrt (((hsState m - hsSepState m)ᴴ * (hsState m - hsSepState m)).trace.re) =
      (Real.sqrt 3 / 2) * (Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ ∧
    idTensorMap (partialTraceRightLM (Fin 2) (Fin (2 ^ m))) (hsState m) = eprMat ∧
    (star eprVec ⬝ᵥ
      (idTensorMap (partialTraceRightLM (Fin 2) (Fin (2 ^ m))) (hsState m) *ᵥ eprVec)).re = 1 ∧
    coherentInfo (idTensorMap (partialTraceRightLM (Fin 2) (Fin (2 ^ m))) (hsState m)) =
      Real.log 2 := by
  let e := (Equiv.prodAssoc (Fin 2) (Fin 2) (Fin (2 ^ m))).symm
  let aux : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ :=
    ((((2 ^ m : ℕ) : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ))
  have h2m_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
  have h2m_ne : (((2 ^ m : ℕ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h2m_pos.ne'
  have haux_psd : aux.PosSemidef := by
    have h : (((2 ^ m : ℕ) : ℝ)⁻¹ • (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)).PosSemidef :=
      (Matrix.PosSemidef.one (n := Fin (2 ^ m)) (R := ℂ)).smul (inv_nonneg.2 h2m_pos.le)
    rwa [show (((2 ^ m : ℕ) : ℝ)⁻¹ • (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)) = aux by
      ext i j; simp [aux, Complex.real_smul]] at h
  have haux_tr : aux.trace = 1 := by
    simp [aux, Matrix.trace_smul, Matrix.trace_one]
  have hmix4_psd :
      ((((4 : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))).PosSemidef := by
    have h : ((4 : ℝ)⁻¹ • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)).PosSemidef :=
      (Matrix.PosSemidef.one (n := Fin 2 × Fin 2) (R := ℂ)).smul
        (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)
    rwa [show ((4 : ℝ)⁻¹ • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) =
        (((4 : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) by
      ext i j; simp [Complex.real_smul]] at h
  have hmix4_tr :
      ((((4 : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))).trace = 1 := by
    simp [Matrix.trace_smul, Matrix.trace_one]
  have hρ_psd : (hsState m).PosSemidef := (eprMat_posSemidef.kronecker haux_psd).submatrix e
  have hρ_tr : (hsState m).trace = 1 := by
    rw [hsState, Matrix.trace_submatrix_equiv, Matrix.trace_kronecker, eprMat_trace, haux_tr,
      mul_one]
  have hσ_psd : (hsSepState m).PosSemidef := (hmix4_psd.kronecker haux_psd).submatrix e
  have hσ_tr : (hsSepState m).trace = 1 := by
    rw [hsSepState, Matrix.trace_submatrix_equiv, Matrix.trace_kronecker, hmix4_tr, haux_tr,
      mul_one]
  have hσ_prod : hsSepState m =
      ((((2 : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ
        ((((2 ^ (m + 1) : ℕ) : ℝ)⁻¹ : ℂ) •
          (1 : Matrix (Fin 2 × Fin (2 ^ m)) (Fin 2 × Fin (2 ^ m)) ℂ))) := by
    ext ⟨r₁, q₁, a₁⟩ ⟨r₂, q₂, a₂⟩
    simp only [hsSepState, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply,
      Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Prod.mk.injEq]
    split_ifs <;> simp_all [pow_succ]
    ring
  have hdiff : hsState m - hsSepState m =
      ((eprMat - ((4 : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) ⊗ₖ
        aux).submatrix e e := by
    ext ⟨r₁, q₁, a₁⟩ ⟨r₂, q₂, a₂⟩
    simp [hsState, hsSepState, aux, e, sub_mul]
  have hhs_tr : ((hsState m - hsSepState m)ᴴ * (hsState m - hsSepState m)).trace =
      (((3 / 4 : ℝ) * ((2 ^ m : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by
    set D : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      eprMat - ((4 : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    have hDH : Dᴴ = D := by
      simp [D, eprMat_posSemidef.isHermitian.eq]
    have hD2 : (Dᴴ * D).trace = (3 / 4 : ℂ) := by
      rw [hDH]
      have hmul : D * D = (1 / 2 : ℂ) • eprMat +
          (1 / 16 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
        simp only [D, Matrix.sub_mul, Matrix.mul_sub, eprMat_sq, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one]
        ext i j; simp; ring
      rw [hmul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, eprMat_trace,
        Matrix.trace_one]
      simp; ring
    have hauxH : auxᴴ = aux := by
      simp [aux]
    have haux2 : (auxᴴ * aux).trace = (((2 ^ m : ℕ) : ℝ)⁻¹ : ℂ) := by
      rw [hauxH]
      simp only [aux, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.trace_smul,
        Matrix.trace_one, smul_eq_mul, Fintype.card_fin, Complex.ofReal_natCast]
      have hne : ((2 ^ m : ℕ) : ℂ) ≠ 0 := by positivity
      field_simp [hne]
    rw [hdiff, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.trace_submatrix_equiv, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      Matrix.trace_kronecker, hD2, haux2]
    push_cast; ring
  have hhs_sqrt : Real.sqrt (((hsState m - hsSepState m)ᴴ * (hsState m - hsSepState m)).trace.re) =
      (Real.sqrt 3 / 2) * (Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ := by
    rw [hhs_tr, Complex.ofReal_re, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 4),
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3),
      show Real.sqrt (4 : ℝ) = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num),
      Real.sqrt_inv]
  have hdec : idTensorMap (partialTraceRightLM (Fin 2) (Fin (2 ^ m))) (hsState m) = eprMat := by
    ext ⟨r₁, q₁⟩ ⟨r₂, q₂⟩
    simp only [idTensorMap_apply, partialTraceRightLM, LinearMap.coe_mk, AddHom.coe_mk,
      partialTraceRight_apply, bipartiteBlock_apply, hsState, Matrix.submatrix_apply,
      Equiv.prodAssoc_symm_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.one_apply,
      ↓reduceIte, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Complex.ofReal_natCast]
    have hne : ((2 ^ m : ℕ) : ℂ) ≠ 0 := by positivity
    rw [mul_left_comm, mul_inv_cancel₀ hne, mul_one]
  have hfid : (star eprVec ⬝ᵥ
      (idTensorMap (partialTraceRightLM (Fin 2) (Fin (2 ^ m))) (hsState m) *ᵥ eprVec)).re = 1 := by
    rw [hdec]
    have hmul : eprMat *ᵥ eprVec = eprVec := by
      ext i
      rw [eprMat, Matrix.mulVec, dotProduct]
      calc ∑ j : Fin 2 × Fin 2, Matrix.vecMulVec eprVec (star eprVec) i j * eprVec j
          = eprVec i * (star eprVec ⬝ᵥ eprVec) := by
            rw [dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [Matrix.vecMulVec_apply, mul_assoc]
        _ = eprVec i := by rw [eprVec_norm, mul_one]
    rw [hmul, eprVec_norm, Complex.one_re]
  refine ⟨hρ_psd, hρ_tr, hσ_psd, hσ_tr, hσ_prod, hhs_tr, hhs_sqrt, hdec, hfid, ?_⟩
  rw [hdec, coherentInfo_eprMat]

end HilbertSchmidtGap

end DephasingStorage
