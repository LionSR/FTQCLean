/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.PercolationUpperBound
import FTQCLean.Quantum.Channel.DiamondNorm
import QICLean.Analysis.FunctionalCalculus.MatrixSqrt

/-!
# Entanglement-breaking percolation: optimality, diamond norm, amplitude damping, coin-aware R3

This file proves the analytic channel and R3/R5 results of
`docs/new-results/percolation-upper-bounds.tex` alongside the Choi–Kraus machinery used by
`FTQCLean.FT.PercolationUpperBoundCoupling` to prove Theorem `thm:coupling`:

1. **Pauli EB weight optimality (Remark `rem:opt`):**
   * `PercolationUpperBound.pauliTwirl`, `pauliTwirl_isMeasurePrepare`, `pauliTwirl_pauliChannel`:
     Pauli twirling preserves `IsMeasurePrepare` and fixes every Pauli channel.
   * `PercolationUpperBound.re_entFid_pauliChannel`, `ebWeight_pauliChannel_le`: for any Pauli
     channel `pauliChannel p = (1 - r) M + r E` with `IsMeasurePrepare E` and `(entFid M).re ≤ 1`,
     `r ≤ 2 ∑_{a ≠ 0} p a`, matching `pauliChannel_eq`.
2. **Average fidelity, diamond norm, and Choi–Kraus correspondence (Lemma `lem:fid`):**
   * `PercolationUpperBound.avgFid`, `avgFid_le_two_thirds_of_isMeasurePrepare`,
     `avgFid_mixture_le`: `F_avg = (2 F_e + 1) / 3 ≤ 2 / 3 + δ / 3`.
   * `PercolationUpperBound.choiM`, `re_entFid_le_one_of_choiM`, `exists_krausFamily_of_choiM`,
     `isMeasurePrepare_of_choiM_eq_sum_kronecker`, `isMeasurePrepare_sum`,
     `diamondNorm_mixture_sub_le`: `‖Λ - E‖_◇ ≤ 2 δ` via `IndependentNoise.diamondNorm`.
3. **Pure amplitude damping has EB weight zero (Proposition `prop:ad`, R5):**
   * `PercolationUpperBound.ampDamp`, `ampDamp_ebWeight_eq_zero`: for `0 ≤ γ < 1`, any
     decomposition `ampDamp γ = (1 - r) M + r E` with completely positive `M` and
     `IsMeasurePrepare E` forces `r = 0`.
4. **Coin-aware schedulers defeat the percolation method (Proposition `prop:coinaware`, R3):**
   * `PercolationUpperBound.coinAware_survival_ge`: `(1 - (1 - a)^n)^T ≥ 1 - T (1 - a)^n`, and
     `coinAware_re_entFid_ge` for the `n`-qubit coin-aware SWAP protocol.
-/

open Matrix Finset
open scoped Kronecker ComplexOrder MatrixOrder

namespace PercolationUpperBound

open UpperBounds.TwoQubit

/-! ### Part 1: Pauli EB weight optimality (Remark `rem:opt`) -/

section Optimality

/-- The Pauli twirl `(1 / 4) ∑_b σ_b Φ(σ_b ρ σ_b) σ_b` of a qubit map `Φ`. -/
noncomputable def pauliTwirl (Φ : M2 → M2) (ρ : M2) : M2 :=
  (1 / 4 : ℂ) • ∑ b : Fin 4, pauli b * Φ (pauli b * ρ * pauli b) * pauli b

theorem isState_pauli_conj (b : Fin 4) {σ : M2} (hσ : IsState σ) :
    IsState (pauli b * σ * pauli b) := by
  refine ⟨?_, ?_⟩
  · have h := hσ.1.mul_mul_conjTranspose_same (pauli b)
    rwa [conjTranspose_pauli] at h
  · rw [Matrix.trace_mul_cycle, pauli_mul_self, Matrix.one_mul, hσ.2]

/-- Pauli twirling preserves the measure-and-prepare property. -/
theorem pauliTwirl_isMeasurePrepare {E : M2 → M2} (hE : IsMeasurePrepare E) :
    IsMeasurePrepare (pauliTwirl E) := by
  obtain ⟨κ, _, F, σ, hF, hF1, hσ, hEq⟩ := hE
  refine ⟨Fin 4 × κ, inferInstance,
    fun p => (1 / 4 : ℂ) • (pauli p.1 * F p.2 * pauli p.1),
    fun p => pauli p.1 * σ p.2 * pauli p.1,
    fun p => ?_, ?_, fun p => isState_pauli_conj p.1 (hσ p.2), fun ρ => ?_⟩
  · have h1 := (hF p.2).mul_mul_conjTranspose_same (pauli p.1)
    rw [conjTranspose_pauli] at h1
    have hq : (0 : ℂ) ≤ (1 / 4 : ℂ) := by
      have : ((1 / 4 : ℝ) : ℂ) = (1 / 4 : ℂ) := by push_cast; rfl
      rw [← this]
      exact Complex.zero_le_real.mpr (by norm_num)
    exact h1.smul hq
  · rw [Fintype.sum_prod_type]
    have hinner : ∀ b : Fin 4,
        ∑ j : κ, (1 / 4 : ℂ) • (pauli b * F j * pauli b) =
          (1 / 4 : ℂ) • (1 : M2) := fun b => by
      rw [← Finset.smul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, hF1, Matrix.mul_one,
        pauli_mul_self]
    simp_rw [hinner, Finset.sum_const, Finset.card_fin]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · rw [pauliTwirl, Fintype.sum_prod_type, Finset.smul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [hEq, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    have htr : (pauli b * F j * pauli b * ρ).trace =
        (F j * (pauli b * ρ * pauli b)).trace := by
      calc (pauli b * F j * pauli b * ρ).trace
          = (pauli b * (F j * (pauli b * ρ))).trace := by simp only [Matrix.mul_assoc]
        _ = (F j * (pauli b * ρ) * pauli b).trace := Matrix.trace_mul_comm _ _
        _ = (F j * (pauli b * ρ * pauli b)).trace := by simp only [Matrix.mul_assoc]
    rw [htr]

private theorem pauli_conj_pauli_conj (b a : Fin 4) (ρ : M2) :
    pauli b * (pauli a * (pauli b * ρ * pauli b) * pauli a) * pauli b =
      pauli a * ρ * pauli a := by
  have hcomm : pauli b * pauli a = pauli a * pauli b ∨
      pauli b * pauli a = -(pauli a * pauli b) := by
    fin_cases b <;> fin_cases a
    all_goals solve
      | (left; ext i j; fin_cases i <;> fin_cases j <;>
          simp [pauli, Matrix.mul_apply, Fin.sum_univ_two])
      | (right; ext i j; fin_cases i <;> fin_cases j <;>
          simp [pauli, Matrix.mul_apply, Fin.sum_univ_two])
  have hmul : pauli b * pauli a * pauli b = pauli a ∨
      pauli b * pauli a * pauli b = -pauli a := by
    rcases hcomm with hc | hc
    · left; rw [hc, Matrix.mul_assoc, pauli_mul_self, Matrix.mul_one]
    · right; rw [hc, Matrix.neg_mul, Matrix.mul_assoc, pauli_mul_self, Matrix.mul_one]
  rcases hmul with h | h
  · calc pauli b * (pauli a * (pauli b * ρ * pauli b) * pauli a) * pauli b
        = (pauli b * pauli a * pauli b) * ρ * (pauli b * pauli a * pauli b) := by
          simp only [Matrix.mul_assoc]
      _ = pauli a * ρ * pauli a := by rw [h]
  · calc pauli b * (pauli a * (pauli b * ρ * pauli b) * pauli a) * pauli b
        = (pauli b * pauli a * pauli b) * ρ * (pauli b * pauli a * pauli b) := by
          simp only [Matrix.mul_assoc]
      _ = (-pauli a) * ρ * (-pauli a) := by rw [h]
      _ = pauli a * ρ * pauli a := by simp

/-- Pauli twirling fixes every Pauli channel. -/
theorem pauliTwirl_pauliChannel (p : Fin 4 → ℝ) (ρ : M2) :
    pauliTwirl (pauliChannel p) ρ = pauliChannel p ρ := by
  rw [pauliTwirl]
  have hterm : ∀ b : Fin 4,
      pauli b * pauliChannel p (pauli b * ρ * pauli b) * pauli b =
        pauliChannel p ρ := fun b => by
    rw [pauliChannel, Matrix.mul_sum, Matrix.sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, pauli_conj_pauli_conj]
  simp_rw [hterm, Finset.sum_const, Finset.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  norm_num

/-- The entanglement fidelity of `ρ ↦ σ_a ρ σ_a` is `1` for `a = 0` and `0` otherwise. -/
theorem entFid_pauli_conj (a : Fin 4) :
    entFid (fun ρ => pauli a * ρ * pauli a) = if a = 0 then 1 else 0 := by
  have hent : ∀ i j : Fin 2,
      (pauli a * (single i j (1 : ℂ) : M2) * pauli a) i j =
        pauli a i i * pauli a j j := fun i j => by
    simp only [Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp
  rw [entFid]
  simp_rw [hent]
  (fin_cases a <;> simp [pauli, Fin.sum_univ_two]); norm_num

/-- The entanglement fidelity of `pauliChannel p` is `p 0`. -/
theorem entFid_pauliChannel (p : Fin 4 → ℝ) :
    entFid (pauliChannel p) = (p 0 : ℂ) := by
  have hlin : entFid (pauliChannel p) =
      ∑ a : Fin 4, (p a : ℂ) * entFid (fun ρ => pauli a * ρ * pauli a) := by
    simp only [entFid, pauliChannel, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hcomm :
        ∑ i : Fin 2, ∑ j : Fin 2, ∑ a : Fin 4,
            (p a : ℂ) * (pauli a * (single i j (1 : ℂ) : M2) * pauli a) i j =
        ∑ a : Fin 4, ∑ i : Fin 2, ∑ j : Fin 2,
            (p a : ℂ) * (pauli a * (single i j (1 : ℂ) : M2) * pauli a) i j := by
      calc _ = ∑ i, ∑ a, ∑ j,
              (p a : ℂ) * (pauli a * (single i j (1 : ℂ) : M2) * pauli a) i j :=
              sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hcomm, Finset.mul_sum]
    refine sum_congr rfl fun a _ => ?_
    simp_rw [← Finset.mul_sum]
    ring
  rw [hlin]
  rw [Finset.sum_eq_single (0 : Fin 4)]
  · rw [entFid_pauli_conj]; simp
  · intro a _ ha; rw [entFid_pauli_conj, ite_eq_right ha, mul_zero]
  · simp

theorem re_entFid_pauliChannel (p : Fin 4 → ℝ) :
    (entFid (pauliChannel p)).re = p 0 := by
  rw [entFid_pauliChannel, Complex.ofReal_re]

/-- **Optimality of EB weight `r = 2 p_err` for Pauli channels (Remark `rem:opt`):**
if `pauliChannel p = (1 - r) M + r E` with `E` measure-and-prepare, `(entFid M).re ≤ 1`,
`0 ≤ r ≤ 1`, and `∑ a, p a = 1`, then `r ≤ 2 ∑_{a ≠ 0} p a`. -/
theorem ebWeight_pauliChannel_le {p : Fin 4 → ℝ} (hp : ∑ a, p a = 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {M E : M2 → M2}
    (hE : IsMeasurePrepare E) (hM : (entFid M).re ≤ 1)
    (hEq : ∀ ρ, pauliChannel p ρ = ((1 - r : ℝ) : ℂ) • M ρ + (r : ℂ) • E ρ) :
    r ≤ 2 * ∑ a ∈ nonId, p a := by
  have hfun : pauliChannel p =
      fun ρ => ((1 - (1 - r) : ℝ) : ℂ) • E ρ + ((1 - r : ℝ) : ℂ) • M ρ := by
    funext ρ
    rw [hEq ρ, sub_sub_cancel, add_comm]
  have hle : p 0 ≤ 1 / 2 + (1 - r) / 2 := by
    rw [← re_entFid_pauliChannel p, hfun]
    exact re_entFid_mixture_le hE hM (by linarith) (by linarith)
  have hsum : p 0 + ∑ a ∈ nonId, p a = 1 := by
    rw [nonId, Finset.add_sum_erase _ _ (mem_univ 0), hp]
  linarith

end Optimality

/-! ### Part 2: Choi matrix, average fidelity, and diamond norm (Lemma `lem:fid`) -/

section ChoiAndFid

/-- The unnormalized Choi matrix `J(Φ) = ∑_{i, j} |i⟩⟨j| ⊗ Φ(|i⟩⟨j|)` of `Φ`. -/
noncomputable def choiM (Φ : M2 → M2) : M4 :=
  ∑ i : Fin 2, ∑ j : Fin 2, single i j 1 ⊗ₖ Φ (single i j 1)

theorem choiM_apply (Φ : M2 → M2) (p q : Fin 2 × Fin 2) :
    choiM Φ p q = Φ (single p.1 q.1 1) p.2 q.2 := by
  simp only [choiM, Matrix.sum_apply, kroneckerMap_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single p.1]
  · rw [Finset.sum_eq_single q.1]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [hi]
  · simp

theorem choiM_add (Φ Ψ : M2 → M2) :
    choiM (fun ρ => Φ ρ + Ψ ρ) = choiM Φ + choiM Ψ := by
  ext p q
  simp [choiM_apply]

theorem choiM_smul (c : ℂ) (Φ : M2 → M2) :
    choiM (fun ρ => c • Φ ρ) = c • choiM Φ := by
  ext p q
  simp [choiM_apply]

theorem choiM_sum {ι : Type*} (s : Finset ι) (Φ : ι → M2 → M2) :
    choiM (fun ρ => ∑ k ∈ s, Φ k ρ) = ∑ k ∈ s, choiM (Φ k) := by
  ext p q
  simp [choiM_apply]

/-- For a trace-preserving map `Φ`, the right partial trace of `choiM Φ` is `I₂`. -/
theorem partialTraceRight_choiM {Φ : M2 → M2} (hTP : ∀ ρ, (Φ ρ).trace = ρ.trace) :
    partialTraceRight (choiM Φ) = 1 := by
  ext i j
  rw [partialTraceRight_apply]
  have htr : ∑ b : Fin 2, choiM Φ (i, b) (j, b) = (Φ (single i j 1)).trace := by
    simp [choiM_apply, Matrix.trace, Matrix.diag_apply]
  rw [htr, hTP]
  fin_cases i <;> fin_cases j <;> simp [Matrix.trace]

/-- The unnormalized maximally entangled vector `|00⟩ + |11⟩`. -/
def bellVec : Fin 2 × Fin 2 → ℂ := fun p => if p.1 = p.2 then 1 else 0

theorem entFid_eq_bell_quadForm (Φ : M2 → M2) :
    entFid Φ = (1 / 4 : ℂ) * (star bellVec ⬝ᵥ (choiM Φ *ᵥ bellVec)) := by
  rw [entFid]
  congr 1
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, bellVec,
    Pi.star_apply, choiM_apply]
  simp

/-- **Every CPTP qubit map has entanglement fidelity at most `1`:** follows from `choiM Φ ≥ 0`
and `Tr(choiM Φ) = 2` via `|bell⟩⟨bell| ≤ 2 I₄`. -/
theorem re_entFid_le_one_of_choiM {Φ : M2 → M2} (hCP : (choiM Φ).PosSemidef)
    (hTr : (choiM Φ).trace = 2) : (entFid Φ).re ≤ 1 := by
  have hdiff : ((2 : ℂ) • (1 : M4) - Matrix.vecMulVec bellVec (star bellVec)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · have h1 : ((2 : ℂ) • (1 : M4)).IsHermitian := by
        simp [Matrix.IsHermitian]
      exact h1.sub (Matrix.posSemidef_vecMulVec_self_star bellVec).isHermitian
    · have hquad :
          star x ⬝ᵥ (((2 : ℂ) • (1 : M4) -
              Matrix.vecMulVec bellVec (star bellVec)) *ᵥ x) =
            2 * (star x ⬝ᵥ x) - (star x ⬝ᵥ bellVec) * (star bellVec ⬝ᵥ x) := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
          dotProduct_smul, smul_eq_mul]
        congr 1
        simp only [dotProduct, mulVec, Matrix.vecMulVec_apply, Pi.star_apply, Finset.mul_sum,
          Finset.sum_mul]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        ring
      rw [hquad]
      have hcsR :
          ‖x (0, 0) + x (1, 1)‖ ^ 2 ≤ 2 * (‖x (0, 0)‖ ^ 2 + ‖x (1, 1)‖ ^ 2) := by
        have h1 : ‖x (0, 0) + x (1, 1)‖ ^ 2 ≤ (‖x (0, 0)‖ + ‖x (1, 1)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
        nlinarith [sq_nonneg (‖x (0, 0)‖ - ‖x (1, 1)‖)]
      have h1 : (star x ⬝ᵥ bellVec) * (star bellVec ⬝ᵥ x) =
          ((‖x (0, 0) + x (1, 1)‖ ^ 2 : ℝ) : ℂ) := by
        have hv : star bellVec ⬝ᵥ x = x (0, 0) + x (1, 1) := by
          simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, bellVec]
        have hv' : star x ⬝ᵥ bellVec = star (x (0, 0) + x (1, 1)) := by
          simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, bellVec]
        rw [hv, hv', Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      have h2 : star x ⬝ᵥ x = ((∑ p : Fin 2 × Fin 2, ‖x p‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
        refine sum_congr rfl fun p _ => ?_
        rw [Complex.star_def, Complex.conj_mul']
      rw [h1, h2]
      have hsub : (‖x (0, 0)‖ ^ 2 + ‖x (1, 1)‖ ^ 2 : ℝ) ≤
          ∑ p : Fin 2 × Fin 2, ‖x p‖ ^ 2 := by
        simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
        linarith [sq_nonneg ‖x (0, 1)‖, sq_nonneg ‖x (1, 0)‖]
      have hreal :
          (0 : ℝ) ≤
            2 * (∑ p : Fin 2 × Fin 2, ‖x p‖ ^ 2) - ‖x (0, 0) + x (1, 1)‖ ^ 2 := by
        linarith
      have hcast :
          (2 : ℂ) * ((∑ p, ‖x p‖ ^ 2 : ℝ) : ℂ) -
              ((‖x (0, 0) + x (1, 1)‖ ^ 2 : ℝ) : ℂ) =
            ((2 * ∑ p, ‖x p‖ ^ 2 - ‖x (0, 0) + x (1, 1)‖ ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast]
      exact Complex.zero_le_real.mpr hreal
  have htr_nonneg := hCP.re_trace_mul_nonneg hdiff
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_smul, hTr,
    smul_eq_mul, Complex.sub_re] at htr_nonneg
  have hbell_tr : (choiM Φ * Matrix.vecMulVec bellVec (star bellVec)).trace =
      star bellVec ⬝ᵥ (choiM Φ *ᵥ bellVec) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
  rw [hbell_tr] at htr_nonneg
  rw [entFid_eq_bell_quadForm]
  have hre : ((1 / 4 : ℂ) * (star bellVec ⬝ᵥ (choiM Φ *ᵥ bellVec))).re =
      (1 / 4 : ℝ) * (star bellVec ⬝ᵥ (choiM Φ *ᵥ bellVec)).re := by
    simp [Complex.mul_re]
  rw [hre]
  have h4 : ((2 : ℂ) * 2).re = 4 := by norm_num
  linarith

/-- **Choi-to-Kraus correspondence on `M2`:** every linear map `Φ : M2 →ₗ[ℂ] M2` with PSD
Choi matrix and `partialTraceRight (choiM Φ) = 1` is represented by a trace-preserving
`KrausFamily (Fin 2) (Fin 2)`. -/
theorem exists_krausFamily_of_choiM (Φ : M2 →ₗ[ℂ] M2) (hCP : (choiM Φ).PosSemidef)
    (hTP : partialTraceRight (choiM Φ) = 1) :
    ∃ K : KrausFamily (Fin 2) (Fin 2), K.IsTP ∧ K.map = Φ := by
  classical
  let S : M4 := CFC.sqrt (choiM Φ)
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (choiM Φ))
  have hS_herm : Sᴴ = S := hS_psd.isHermitian.eq
  have hSS : S * Sᴴ = choiM Φ := by
    rw [hS_herm]
    exact CFC.sqrt_mul_sqrt_self (choiM Φ) hCP.nonneg
  let K : KrausFamily (Fin 2) (Fin 2) :=
    ⟨Fin 2 × Fin 2, fun α => Matrix.of fun b a => S (a, b) α⟩
  refine ⟨K, ?_, ?_⟩
  · ext a a'
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, K, Matrix.of_apply]
    have hswap :
        ∑ α : Fin 2 × Fin 2, ∑ b : Fin 2, star (S (a, b) α) * S (a', b) α =
        ∑ b : Fin 2, ∑ α : Fin 2 × Fin 2, S (a', b) α * Sᴴ α (a, b) := by
      rw [Finset.sum_comm]
      refine sum_congr rfl fun b _ => sum_congr rfl fun α _ => ?_
      rw [Matrix.conjTranspose_apply, mul_comm]
    rw [hswap]
    have hmul : ∀ b : Fin 2,
        ∑ α : Fin 2 × Fin 2, S (a', b) α * Sᴴ α (a, b) =
          choiM Φ (a', b) (a, b) := fun b => by
      rw [← hSS, Matrix.mul_apply]
    simp_rw [hmul]
    have hpt := congrFun (congrFun hTP a') a
    rw [partialTraceRight_apply] at hpt
    rw [hpt]
    fin_cases a <;> fin_cases a' <;> simp
  · apply LinearMap.ext
    intro ρ
    have hdecomp : ρ = ∑ i : Fin 2, ∑ j : Fin 2, ρ i j • single i j 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [Matrix.sum_apply, Fin.sum_univ_two, Matrix.single_apply]
    rw [hdecomp, map_sum, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_sum, map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul]
    congr 1
    ext b b'
    simp only [KrausFamily.map_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, K, Matrix.of_apply, Matrix.single_apply]
    have hterm : ∀ α : Fin 2 × Fin 2,
        (∑ c : Fin 2, (∑ d : Fin 2, S (d, b) α * (if i = d ∧ j = c then 1 else 0)) *
          star (S (c, b') α)) = S (i, b) α * Sᴴ α (j, b') := fun α => by
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · simp [Matrix.conjTranspose_apply]
        · intro d _ hd; simp [hd.symm]
        · simp
      · intro c _ hc
        have : ∑ d : Fin 2, S (d, b) α * (if i = d ∧ j = c then (1 : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun d _ => by simp [hc.symm]
        rw [this, zero_mul]
      · simp
    simp_rw [hterm]
    have hmul : ∑ α : Fin 2 × Fin 2, S (i, b) α * Sᴴ α (j, b') =
        choiM Φ (i, b) (j, b') := by
      rw [← hSS, Matrix.mul_apply]
    rw [hmul, choiM_apply]

/-- Trace of a Hermitian matrix is real. -/
private theorem isHermitian_trace_eq_re {n : Type*} [Fintype n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) : A.trace = (A.trace.re : ℂ) := by
  have hstar : star A.trace = A.trace := by
    rw [← Matrix.trace_conjTranspose, hA.eq]
  have him := congrArg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at him
  exact Complex.ext rfl (by simp; linarith)

/-- A `2 × 2` positive semidefinite matrix with zero trace is zero. -/
private theorem eq_zero_of_posSemidef_trace_eq_zero {A : M2} (hA : A.PosSemidef)
    (htr : A.trace.re = 0) : A = 0 := by
  have hdiag0 : ∀ i : Fin 2, 0 ≤ (A i i).re := fun i => by
    have h := hA.diag_nonneg (i := i)
    have him : (A i i).im = 0 := by
      have hh := congrFun (congrFun hA.isHermitian.eq i) i
      have := congrArg Complex.im hh
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at this
      linarith
    exact Complex.zero_le_real.mp (by
      rwa [show A i i = ((A i i).re : ℂ) from Complex.ext rfl (by simpa using him)] at h)
  have hsum : (A 0 0).re + (A 1 1).re = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using htr
  have hd0 : (A 0 0).re = 0 := by linarith [hdiag0 0, hdiag0 1]
  have hd1 : (A 1 1).re = 0 := by linarith [hdiag0 0, hdiag0 1]
  have hdiag : ∀ i : Fin 2, A i i = 0 := fun i => by
    have him : (A i i).im = 0 := by
      have hh := congrFun (congrFun hA.isHermitian.eq i) i
      have := congrArg Complex.im hh
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at this
      linarith
    apply Complex.ext
    · fin_cases i <;> simp [hd0, hd1]
    · simp [him]
  have h01 : A 0 1 = 0 := by
    by_contra hne
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 ![-A 0 1, 1]
    have h10 : A 1 0 = star (A 0 1) := by
      have hh := congrFun (congrFun hA.isHermitian.eq 1) 0
      simpa [Matrix.conjTranspose_apply] using hh.symm
    have heval :
        star ![-A 0 1, 1] ⬝ᵥ (A *ᵥ ![-A 0 1, 1]) = ((-2 * ‖A 0 1‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, mulVec, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.star_apply, star_neg, star_one, hdiag 0, hdiag 1, h10, zero_mul, zero_add, add_zero,
        mul_one]
      have hconj : star (A 0 1) * A 0 1 = (‖A 0 1‖ ^ 2 : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul']
      push_cast
      linear_combination -2 * hconj
    rw [heval] at hq
    have hle := Complex.zero_le_real.mp hq
    have hpos : 0 < ‖A 0 1‖ ^ 2 := pow_pos (norm_pos_iff.mpr hne) 2
    linarith
  have h10 : A 1 0 = 0 := by
    have hh := congrFun (congrFun hA.isHermitian.eq 1) 0
    simpa [Matrix.conjTranspose_apply, h01] using hh.symm
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hdiag 0, hdiag 1, h01, h10]

/-- **Separable Choi matrix implies measure-and-prepare:** if a trace-preserving linear qubit
map `Φ` has `choiM Φ = ∑ b, WR b ⊗ₖ Wout b` with PSD factors, then `IsMeasurePrepare Φ`. -/
theorem isMeasurePrepare_of_choiM_eq_sum_kronecker {β : Type} [Fintype β]
    (Φ : M2 →ₗ[ℂ] M2) (hTP : ∀ ρ, (Φ ρ).trace = ρ.trace)
    (WR Wout : β → M2) (hWR : ∀ b, (WR b).PosSemidef) (hWout : ∀ b, (Wout b).PosSemidef)
    (hchoi : choiM Φ = ∑ b, WR b ⊗ₖ Wout b) :
    IsMeasurePrepare Φ := by
  classical
  let t : β → ℝ := fun b => (Wout b).trace.re
  have ht_eq : ∀ b, (Wout b).trace = (t b : ℂ) := fun b =>
    isHermitian_trace_eq_re (hWout b).isHermitian
  have ht_nonneg : ∀ b, 0 ≤ t b := fun b => by
    have h := (hWout b).trace_nonneg
    rw [ht_eq b] at h
    exact Complex.zero_le_real.mp h
  let F : β → M2 := fun b => (t b : ℂ) • (WR b)ᵀ
  let σ : β → M2 := fun b =>
    if t b = 0 then single 0 0 1 else (((t b)⁻¹ : ℝ) : ℂ) • Wout b
  have hmul : ∀ b, (t b : ℂ) • σ b = Wout b := fun b => by
    by_cases h0 : t b = 0
    · simp only [σ, h0, ↓reduceIte, Complex.ofReal_zero, zero_smul]
      exact (eq_zero_of_posSemidef_trace_eq_zero (hWout b) h0).symm
    · simp only [σ, h0, ↓reduceIte, smul_smul]
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ h0, Complex.ofReal_one, one_smul]
  refine ⟨β, inferInstance, F, σ, fun b => ?_, ?_, fun b => ?_, fun ρ => ?_⟩
  · exact (hWR b).transpose.smul (Complex.zero_le_real.mpr (ht_nonneg b))
  · have hpt : partialTraceRight (choiM Φ) = ∑ b, (t b : ℂ) • WR b := by
      rw [hchoi]
      ext i j
      simp only [partialTraceRight_apply, Matrix.sum_apply, kroneckerMap_apply, Matrix.smul_apply,
        smul_eq_mul]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [← Finset.mul_sum, mul_comm]
      have htr : ∑ a : Fin 2, Wout b a a = (t b : ℂ) := ht_eq b
      rw [htr]
    have hsumWR : ∑ b, (t b : ℂ) • WR b = 1 := by
      rw [← hpt, partialTraceRight_choiM hTP]
    calc ∑ b, F b = (∑ b, (t b : ℂ) • WR b)ᵀ := by
            simp only [F, Matrix.transpose_sum, Matrix.transpose_smul]
      _ = (1 : M2)ᵀ := by rw [hsumWR]
      _ = 1 := Matrix.transpose_one
  · by_cases h0 : t b = 0
    · simp only [σ, h0, ↓reduceIte]
      refine ⟨?_, by simp [Matrix.trace]⟩
      have hket : single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) =
          Matrix.vecMulVec ![1, 0] (star ![1, 0]) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply]
      rw [hket]
      exact Matrix.posSemidef_vecMulVec_self_star _
    · simp only [σ, h0, ↓reduceIte]
      have hpos : 0 < t b := lt_of_le_of_ne (ht_nonneg b) (Ne.symm h0)
      refine ⟨(hWout b).smul (Complex.zero_le_real.mpr (inv_nonneg.mpr (le_of_lt hpos))), ?_⟩
      rw [trace_smul, smul_eq_mul, ht_eq b, ← Complex.ofReal_mul, inv_mul_cancel₀ h0,
        Complex.ofReal_one]
  · have hdecomp : ρ = ∑ i : Fin 2, ∑ j : Fin 2, ρ i j • single i j 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [Matrix.sum_apply, Fin.sum_univ_two, Matrix.single_apply]
    rw [hdecomp, map_sum]
    simp_rw [map_sum, map_smul]
    have hunit : ∀ i j : Fin 2,
        Φ (single i j 1) = ∑ b, (F b * single i j 1).trace • σ b := fun i j => by
      ext a c
      have hch := congrFun (congrFun hchoi (i, a)) (j, c)
      rw [choiM_apply] at hch
      rw [hch]
      simp only [Matrix.sum_apply, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
      refine sum_congr rfl fun b _ => ?_
      have htr : (F b * single i j 1).trace = (t b : ℂ) * WR b i j := by
        simp [F, trace_mul_single, Matrix.transpose_apply]
      have hmul_ac : (t b : ℂ) * σ b a c = Wout b a c := by
        have := congrFun (congrFun (hmul b) a) c
        simpa [Matrix.smul_apply] using this
      rw [htr, mul_comm (t b : ℂ) (WR b i j), mul_assoc, hmul_ac]
    simp_rw [hunit, Finset.smul_sum, smul_smul]
    have hswap :
        ∑ i : Fin 2, ∑ j : Fin 2, ∑ b : β,
            (ρ i j * (F b * (single i j (1 : ℂ) : M2)).trace) • σ b =
        ∑ b : β, ∑ i : Fin 2, ∑ j : Fin 2,
            (ρ i j * (F b * (single i j (1 : ℂ) : M2)).trace) • σ b := by
      calc _ = ∑ i, ∑ b, ∑ j,
              (ρ i j * (F b * (single i j (1 : ℂ) : M2)).trace) • σ b :=
              sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hswap]
    refine sum_congr rfl fun b _ => ?_
    have hlin : (F b * ∑ i : Fin 2, ∑ j : Fin 2, ρ i j • (single i j (1 : ℂ) : M2)).trace =
        ∑ i : Fin 2, ∑ j : Fin 2, ρ i j * (F b * (single i j (1 : ℂ) : M2)).trace := by
      rw [Matrix.mul_sum, trace_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_sum, trace_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_smul, trace_smul, smul_eq_mul]
    rw [hlin, Finset.sum_smul]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_smul]

/-- The average gate fidelity `F_avg = (2 F_e + 1) / 3` of a qubit map (Horodecki formula). -/
noncomputable def avgFid (Λ : M2 → M2) : ℝ :=
  (2 * (entFid Λ).re + 1) / 3

/-- Every measure-and-prepare qubit channel has average fidelity at most `2 / 3`. -/
theorem avgFid_le_two_thirds_of_isMeasurePrepare {E : M2 → M2} (hE : IsMeasurePrepare E) :
    avgFid E ≤ 2 / 3 := by
  have := re_entFid_le_half hE
  unfold avgFid
  linarith

/-- **Average fidelity of a mostly EB channel (Lemma `lem:fid`, second claim):**
`F_avg((1 - δ) E + δ Λ') ≤ 2 / 3 + δ / 3`. -/
theorem avgFid_mixture_le {E Λ' : M2 → M2} (hE : IsMeasurePrepare E)
    (hΛ' : (entFid Λ').re ≤ 1) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    avgFid (fun ρ => ((1 - δ : ℝ) : ℂ) • E ρ + (δ : ℂ) • Λ' ρ) ≤
      2 / 3 + δ / 3 := by
  have := re_entFid_mixture_le hE hΛ' hδ0 hδ1
  unfold avgFid
  linarith

/-- **Diamond-norm closeness of a mostly EB channel (Lemma `lem:fid`, third claim):**
if `Λ = (1 - δ) E + δ Λ'` with `E` and `Λ'` trace-preserving Kraus channels and `0 ≤ δ`,
then `‖Λ - E‖_◇ ≤ 2 δ`. -/
theorem diamondNorm_mixture_sub_le {KE KΛ : KrausFamily (Fin 2) (Fin 2)}
    (hE : KE.IsTP) (hΛ : KΛ.IsTP) {δ : ℝ} (hδ0 : 0 ≤ δ)
    {Λ : M2 →ₗ[ℂ] M2}
    (hEq : Λ = ((1 - δ : ℝ) : ℂ) • KE.map + (δ : ℂ) • KΛ.map) :
    IndependentNoise.diamondNorm (Λ - KE.map) ≤ 2 * δ := by
  have hsub : Λ - KE.map = (δ : ℂ) • (KΛ.map - KE.map) := by
    rw [hEq]
    ext ρ i j
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [hsub, IndependentNoise.diamondNorm_smul, Complex.norm_real, Real.norm_of_nonneg hδ0]
  have h2 := IndependentNoise.diamondNorm_map_sub_map_le_two hΛ hE
  nlinarith

/-- Convex combinations of measure-and-prepare channels are measure-and-prepare. -/
theorem isMeasurePrepare_sum {ι : Type} (s : Finset ι)
    (w : ι → ℝ) (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (E : ι → M2 → M2) (hE : ∀ i ∈ s, IsMeasurePrepare (E i)) :
    IsMeasurePrepare (fun ρ => ∑ i ∈ s, (w i : ℂ) • E i ρ) := by
  classical
  choose κ hfin F σ hF hF1 hσ hEq using fun i : {i // i ∈ s} => hE i.val i.property
  refine ⟨Σ i : {i // i ∈ s}, κ i, inferInstance,
    fun p => (w p.1.val : ℂ) • F p.1 p.2,
    fun p => σ p.1 p.2,
    fun p => (hF p.1 p.2).smul (Complex.zero_le_real.mpr (hw0 p.1.val p.1.property)),
    ?_, fun p => hσ p.1 p.2, fun ρ => ?_⟩
  · rw [Fintype.sum_sigma]
    have h1 : ∀ i : {i // i ∈ s},
        ∑ j : κ i, (w i.val : ℂ) • F i j = (w i.val : ℂ) • (1 : M2) := fun i => by
      rw [← Finset.smul_sum, hF1 i]
    simp_rw [h1, ← Finset.sum_smul]
    rw [Finset.sum_coe_sort s (fun i => (w i : ℂ)), ← Complex.ofReal_sum, hw1]
    simp
  · dsimp only
    rw [Fintype.sum_sigma, ← Finset.sum_coe_sort s (fun i => (w i : ℂ) • E i ρ)]
    refine sum_congr rfl fun i _ => ?_
    rw [hEq i ρ, Finset.smul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul, trace_smul, smul_eq_mul, smul_smul]

end ChoiAndFid

/-! ### Part 3: Pure amplitude damping has EB weight zero (Proposition `prop:ad`, R5) -/

section AmplitudeDamping

/-- First Kraus operator `|0⟩⟨0| + √(1 - γ) |1⟩⟨1|` of amplitude damping `A_γ`. -/
noncomputable def ampDampK0 (γ : ℝ) : M2 :=
  !![1, 0; 0, (Real.sqrt (1 - γ) : ℂ)]

/-- Second Kraus operator `√γ |0⟩⟨1|` of amplitude damping `A_γ`. -/
noncomputable def ampDampK1 (γ : ℝ) : M2 :=
  !![0, (Real.sqrt γ : ℂ); 0, 0]

/-- The qubit amplitude-damping channel `A_γ(ρ) = K₀ ρ K₀ᴴ + K₁ ρ K₁ᴴ`. -/
noncomputable def ampDamp (γ : ℝ) (ρ : M2) : M2 :=
  ampDampK0 γ * ρ * (ampDampK0 γ)ᴴ + ampDampK1 γ * ρ * (ampDampK1 γ)ᴴ

/-- **Amplitude damping has EB weight zero (Proposition `prop:ad`, R5):**
for every `0 ≤ γ < 1`, if `ampDamp γ = (1 - r) M + r E` with `0 ≤ r ≤ 1`, CP map
`M` (`(choiM M).PosSemidef`), and `IsMeasurePrepare E`, then `r = 0`. -/
theorem ampDamp_ebWeight_eq_zero {γ r : ℝ} (_hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {M E : M2 → M2}
    (hM : (choiM M).PosSemidef) (hE : IsMeasurePrepare E)
    (hEq : ∀ ρ, ampDamp γ ρ = ((1 - r : ℝ) : ℂ) • M ρ + (r : ℂ) • E ρ) :
    r = 0 := by
  by_contra hr_ne
  have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_ne)
  obtain ⟨κ, _, F, σ, hF, hF1, hσ, hEeq⟩ := hE
  have hchoiE : choiM E = ∑ j : κ, (F j)ᵀ ⊗ₖ σ j := by
    ext ⟨i, a⟩ ⟨k, b⟩
    rw [choiM_apply, hEeq]
    simp only [Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply, Matrix.transpose_apply,
      smul_eq_mul, trace_mul_single, op_smul_eq_mul, mul_one]
  have hchoiEq :
      choiM (ampDamp γ) =
        ((1 - r : ℝ) : ℂ) • choiM M + (r : ℂ) • ∑ j : κ, (F j)ᵀ ⊗ₖ σ j := by
    rw [← hchoiE, ← choiM_smul, ← choiM_smul, ← choiM_add]
    congr 1
    exact funext hEq
  have hchoiAD : ∀ a b c d : Fin 2,
      choiM (ampDamp γ) (a, b) (c, d) =
        ampDampK0 γ b a * star (ampDampK0 γ d c) +
          ampDampK1 γ b a * star (ampDampK1 γ d c) := fun a b c d => by
    rw [choiM_apply, ampDamp, Matrix.add_apply]
    have hK : ∀ K : M2, (K * (single a c (1 : ℂ) : M2) * Kᴴ) b d =
        K b a * star (K d c) := fun K => by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply,
        Fin.sum_univ_two]
      fin_cases a <;> fin_cases c <;> simp
    rw [hK, hK]
  let u₁ : Fin 2 × Fin 2 → ℂ := fun p => if p = (0, 1) then 1 else 0
  let u₂ : Fin 2 × Fin 2 → ℂ := fun p =>
    if p = (0, 0) then (Real.sqrt (1 - γ) : ℂ) else if p = (1, 1) then -1 else 0
  have hnull₁ : star u₁ ⬝ᵥ (choiM (ampDamp γ) *ᵥ u₁) = 0 := by
    simp [u₁, dotProduct, mulVec, hchoiAD, ampDampK0, ampDampK1]
  have hnull₂ : star u₂ ⬝ᵥ (choiM (ampDamp γ) *ᵥ u₂) = 0 := by
    simp [u₂, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, hchoiAD,
      ampDampK0, ampDampK1]
  have hkill : ∀ u : Fin 2 × Fin 2 → ℂ, star u ⬝ᵥ (choiM (ampDamp γ) *ᵥ u) = 0 →
      ∀ j : κ, star u ⬝ᵥ (((F j)ᵀ ⊗ₖ σ j) *ᵥ u) = 0 := fun u hu j => by
    have hpsdM : (((1 - r : ℝ) : ℂ) • choiM M).PosSemidef :=
      hM.smul (Complex.zero_le_real.mpr (by linarith))
    have hpsdJ : ∀ k : κ, ((F k)ᵀ ⊗ₖ σ k).PosSemidef := fun k =>
      (hF k).transpose.kronecker (hσ k).1
    have hnonnegM : 0 ≤ (star u ⬝ᵥ ((((1 - r : ℝ) : ℂ) • choiM M) *ᵥ u)).re :=
      (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsdM).2 u)).1
    have hnonnegJ : ∀ k : κ, 0 ≤ (star u ⬝ᵥ (((F k)ᵀ ⊗ₖ σ k) *ᵥ u)).re := fun k =>
      (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hpsdJ k)).2 u)).1
    have hsum :
        (star u ⬝ᵥ ((((1 - r : ℝ) : ℂ) • choiM M) *ᵥ u)).re +
          r * ∑ k : κ, (star u ⬝ᵥ (((F k)ᵀ ⊗ₖ σ k) *ᵥ u)).re = 0 := by
      have h0 := congrArg Complex.re hu
      rw [hchoiEq, Matrix.add_mulVec, dotProduct_add,
        Matrix.smul_mulVec (r : ℂ), dotProduct_smul, smul_eq_mul,
        Matrix.sum_mulVec, dotProduct_sum, Complex.add_re, Complex.re_ofReal_mul,
        Complex.re_sum, Complex.zero_re] at h0
      exact h0
    have hsumJ_nonneg : 0 ≤ ∑ k : κ, (star u ⬝ᵥ (((F k)ᵀ ⊗ₖ σ k) *ᵥ u)).re :=
      sum_nonneg fun k _ => hnonnegJ k
    have hsumJ_zero : ∑ k : κ, (star u ⬝ᵥ (((F k)ᵀ ⊗ₖ σ k) *ᵥ u)).re = 0 := by
      nlinarith
    have hre_zero : (star u ⬝ᵥ (((F j)ᵀ ⊗ₖ σ j) *ᵥ u)).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hnonnegJ k)).mp hsumJ_zero j (mem_univ j)
    have him_zero : (star u ⬝ᵥ (((F j)ᵀ ⊗ₖ σ j) *ᵥ u)).im = 0 :=
      (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hpsdJ j)).2 u)).2.symm
    exact Complex.ext hre_zero him_zero
  have hF00 : ∀ j : κ, F j 0 0 = 0 := fun j => by
    have hk1 := hkill u₁ hnull₁ j
    have hk2 := hkill u₂ hnull₂ j
    have h1 : F j 0 0 * σ j 1 1 = 0 := by
      simpa [u₁, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
        kroneckerMap_apply, Matrix.transpose_apply] using hk1
    rcases mul_eq_zero.mp h1 with hF0 | hσ11
    · exact hF0
    · have hσ00 : σ j 0 0 = 1 := by
        simpa [Matrix.trace, Fin.sum_univ_two, hσ11] using (hσ j).2
      have hσ01 : σ j 0 1 = 0 := by
        by_contra hne
        let v : Fin 2 → ℂ := ![-σ j 0 1, ((1 + ‖σ j 0 1‖ ^ 2 : ℝ) : ℂ)]
        have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hσ j).1).2 v
        have h10 : σ j 1 0 = star (σ j 0 1) := by
          have hh := congrFun (congrFun (hσ j).1.isHermitian.eq 1) 0
          simpa [Matrix.conjTranspose_apply] using hh.symm
        have heval :
            star v ⬝ᵥ (σ j *ᵥ v) =
              ((-‖σ j 0 1‖ ^ 2 - 2 * ‖σ j 0 1‖ ^ 4 : ℝ) : ℂ) := by
          have hconj : star (σ j 0 1) * σ j 0 1 = ((‖σ j 0 1‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
          have hstar_r :
              star ((1 + ‖σ j 0 1‖ ^ 2 : ℝ) : ℂ) =
                ((1 + ‖σ j 0 1‖ ^ 2 : ℝ) : ℂ) :=
            Complex.conj_ofReal _
          simp only [v, dotProduct, mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, Pi.star_apply, star_neg, hstar_r, hσ00, hσ11, h10,
            zero_mul, add_zero, one_mul]
          push_cast at hconj ⊢
          linear_combination (-1 - 2 * (‖σ j 0 1‖ : ℂ) ^ 2) * hconj
        rw [heval] at hq
        have hle := Complex.zero_le_real.mp hq
        have hpos : 0 < ‖σ j 0 1‖ ^ 2 := pow_pos (norm_pos_iff.mpr hne) 2
        have hpos4 : 0 ≤ ‖σ j 0 1‖ ^ 4 := by positivity
        linarith
      have hσ10 : σ j 1 0 = 0 := by
        have hh := congrFun (congrFun (hσ j).1.isHermitian.eq 1) 0
        simpa [Matrix.conjTranspose_apply, hσ01] using hh.symm
      have h2 : ((1 - γ : ℝ) : ℂ) * F j 0 0 = 0 := by
        have hsq : (Real.sqrt (1 - γ) : ℂ) * (Real.sqrt (1 - γ) : ℂ) =
            ((1 - γ : ℝ) : ℂ) := by
          exact_mod_cast Real.mul_self_sqrt (by linarith)
        have hk2' : (Real.sqrt (1 - γ) : ℂ) * (F j 0 0 * (Real.sqrt (1 - γ) : ℂ)) = 0 := by
          simpa [u₂, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
            kroneckerMap_apply, Matrix.transpose_apply, hσ00, hσ01, hσ10, hσ11] using hk2
        calc ((1 - γ : ℝ) : ℂ) * F j 0 0
            = (Real.sqrt (1 - γ) : ℂ) * (F j 0 0 * (Real.sqrt (1 - γ) : ℂ)) := by
              rw [← hsq]; ring
          _ = 0 := hk2'
      have hne : ((1 - γ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      exact (mul_eq_zero.mp h2).resolve_left hne
  have h1 : (1 : M2) 0 0 = 0 := by
    rw [← hF1, Matrix.sum_apply]
    exact Finset.sum_eq_zero fun j _ => hF00 j
  norm_num at h1

end AmplitudeDamping

/-! ### Part 4: Coin-aware schedulers defeat the method (Proposition `prop:coinaware`, R3) -/

section CoinAware

/-- **Proposition `prop:coinaware` (survival probability lower bound):** on `n` qubits with
independent open probability `a ∈ [0, 1]` per wire, the probability `(1 - (1 - a)^n)^T` that
every one of `T` steps has at least one open wire is at least `1 - T (1 - a)^n`. -/
theorem coinAware_survival_ge {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (n T : ℕ) :
    1 - (T : ℝ) * (1 - a) ^ n ≤ (1 - (1 - a) ^ n) ^ T := by
  have hq0 : 0 ≤ (1 - a) ^ n := pow_nonneg (by linarith) n
  have hq1 : (1 - a) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  induction T with
  | zero => simp
  | succ T ih =>
      push_cast
      have h1 : (1 - (T : ℝ) * (1 - a) ^ n) * (1 - (1 - a) ^ n) ≤
          (1 - (1 - a) ^ n) ^ T * (1 - (1 - a) ^ n) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      rw [pow_succ]
      have h2 : 1 - ((T : ℝ) + 1) * (1 - a) ^ n ≤
          (1 - (T : ℝ) * (1 - a) ^ n) * (1 - (1 - a) ^ n) := by
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) T) (sq_nonneg ((1 - a) ^ n))]
      linarith

/-- On `n` qubits and `T` steps with independent open coins `Φ : Finset (Fin T × Fin n)` of
rate `a`, the coin-aware SWAP scheduler keeps the input qubit through `id` whenever every step
has at least one open wire (`∀ t, ∃ q, (t, q) ∈ Φ`), and otherwise applies a fallback channel
`fallback Φ`. Its entanglement fidelity is at least `1 - T (1 - a)^n`. -/
theorem coinAware_re_entFid_ge {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (n T : ℕ)
    (fallback : Finset (Fin T × Fin n) → M2 → M2)
    (hfb : ∀ Φ, 0 ≤ (entFid (fallback Φ)).re) :
    1 - (T : ℝ) * (1 - a) ^ n ≤
      (entFid fun ρ =>
        ∑ Φ : Finset (Fin T × Fin n),
          (faultWeight (fun _ => a) Φ : ℂ) •
            (if ∀ t : Fin T, ∃ q : Fin n, (t, q) ∈ Φ then ρ else fallback Φ ρ)).re := by
  classical
  have hlin :
      (entFid fun ρ =>
        ∑ Φ : Finset (Fin T × Fin n),
          (faultWeight (fun _ => a) Φ : ℂ) •
            (if ∀ t : Fin T, ∃ q : Fin n, (t, q) ∈ Φ then ρ else fallback Φ ρ)).re =
      ∑ Φ : Finset (Fin T × Fin n),
        faultWeight (fun _ => a) Φ *
          (if ∀ t : Fin T, ∃ q : Fin n, (t, q) ∈ Φ then (1 : ℝ)
            else (entFid (fallback Φ)).re) := by
    have h1 :
        entFid (fun ρ =>
          ∑ Φ : Finset (Fin T × Fin n),
            (faultWeight (fun _ => a) Φ : ℂ) •
              (if ∀ t : Fin T, ∃ q : Fin n, (t, q) ∈ Φ then ρ else fallback Φ ρ)) =
        ∑ Φ : Finset (Fin T × Fin n),
          (faultWeight (fun _ => a) Φ : ℂ) *
            (if ∀ t : Fin T, ∃ q : Fin n, (t, q) ∈ Φ then (1 : ℂ)
              else entFid (fallback Φ)) := by
      have hid : (1 / 4 : ℂ) * ∑ i : Fin 2, ∑ j : Fin 2, (single i j (1 : ℂ)) i j = 1 := by
        simpa [entFid, pauli] using entFid_pauli_conj 0
      simp only [entFid, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      calc (1 / 4 : ℂ) * ∑ i, ∑ j, ∑ Φ,
              (faultWeight (fun _ => a) Φ : ℂ) *
                (if ∀ t : Fin T, ∃ q : Fin n, (t, q) ∈ Φ then single i j 1
                  else fallback Φ (single i j 1)) i j
          = (1 / 4 : ℂ) * ∑ Φ, ∑ i, ∑ j,
              (faultWeight (fun _ => a) Φ : ℂ) *
                (if ∀ t : Fin T, ∃ q : Fin n, (t, q) ∈ Φ then single i j 1
                  else fallback Φ (single i j 1)) i j := by
            congr 1
            calc _ = ∑ i, ∑ Φ, ∑ j, _ := sum_congr rfl fun _ _ => Finset.sum_comm
              _ = _ := Finset.sum_comm
        _ = ∑ Φ, (faultWeight (fun _ => a) Φ : ℂ) *
              (if ∀ t : Fin T, ∃ q : Fin n, (t, q) ∈ Φ then 1
                else (1 / 4 : ℂ) * ∑ i, ∑ j, fallback Φ (single i j 1) i j) := by
            rw [Finset.mul_sum]
            refine sum_congr rfl fun Φ _ => ?_
            split_ifs with h
            · simp_rw [← Finset.mul_sum]
              rw [mul_left_comm, hid, mul_one]
            · simp_rw [← Finset.mul_sum]
              ring
    rw [h1, Complex.re_sum]
    refine sum_congr rfl fun Φ _ => ?_
    rw [Complex.re_ofReal_mul]
    congr 1
    split_ifs <;> simp
  rw [hlin]
  have hw0 : ∀ Φ : Finset (Fin T × Fin n), 0 ≤ faultWeight (fun _ => a) Φ := fun Φ =>
    (isLocalStochastic_faultWeight (fun _ => ha0) (fun _ => ha1)).nonneg Φ
  have hge_surv :
      ∑ Φ with (∀ t : Fin T, ∃ q : Fin n, (t, q) ∈ Φ), faultWeight (fun _ => a) Φ ≤
      ∑ Φ : Finset (Fin T × Fin n),
        faultWeight (fun _ => a) Φ *
          (if ∀ t : Fin T, ∃ q : Fin n, (t, q) ∈ Φ then (1 : ℝ)
            else (entFid (fallback Φ)).re) := by
    rw [Finset.sum_filter]
    refine sum_le_sum fun Φ _ => ?_
    split_ifs
    · simp
    · exact mul_nonneg (hw0 Φ) (hfb Φ)
  have hsurv :
      ∑ Φ with (∀ t : Fin T, ∃ q : Fin n, (t, q) ∈ Φ), faultWeight (fun _ => a) Φ =
        (1 - (1 - a) ^ n) ^ T := by
    let e : (Fin T → Finset (Fin n)) ≃ Finset (Fin T × Fin n) :=
      { toFun := fun f => Finset.univ.filter fun p : Fin T × Fin n => p.2 ∈ f p.1
        invFun := fun Φ t => Finset.univ.filter fun q : Fin n => (t, q) ∈ Φ
        left_inv := fun f => by funext t; ext q; simp
        right_inv := fun Φ => by ext ⟨t, q⟩; simp }
    rw [Finset.sum_filter, ← Equiv.sum_comp e]
    have hfac : ∀ f : Fin T → Finset (Fin n),
        (if ∀ t : Fin T, ∃ q : Fin n, (t, q) ∈ e f then
          faultWeight (fun _ => a) (e f) else 0) =
        ∏ t : Fin T, if (f t).Nonempty then faultWeight (fun _ => a) (f t) else 0 := fun f => by
      have hcond :
          (∀ t : Fin T, ∃ q : Fin n, (t, q) ∈ e f) ↔ ∀ t : Fin T, (f t).Nonempty := by
        simp [e, Finset.Nonempty]
      have hfw : faultWeight (fun _ => a) (e f) =
          ∏ t : Fin T, faultWeight (fun _ => a) (f t) := by
        simp only [faultWeight, Finset.prod_const]
        have hcard : (e f).card = ∑ t : Fin T, (f t).card := by
          simp only [e, Equiv.coe_fn_mk, Finset.card_filter, Fintype.sum_prod_type]
          refine sum_congr rfl fun t _ => ?_
          rw [← Finset.card_filter]
          congr 1; ext q; simp
        have hcomp : (e f)ᶜ.card = ∑ t : Fin T, (f t)ᶜ.card := by
          have htot : (e f).card + (e f)ᶜ.card = T * n := by
            rw [Finset.card_compl, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
            have : (e f).card ≤ T * n := by
              simpa [Fintype.card_prod] using Finset.card_le_univ (e f)
            omega
          have htot' : ∑ t : Fin T, (f t).card + ∑ t : Fin T, (f t)ᶜ.card = T * n := by
            rw [← Finset.sum_add_distrib]
            have h1 : ∀ t : Fin T, (f t).card + (f t)ᶜ.card = n := fun t => by
              rw [Finset.card_compl, Fintype.card_fin]
              have : (f t).card ≤ n := by simpa using Finset.card_le_univ (f t)
              omega
            simp [h1]
          omega
        rw [hcard, hcomp, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum,
          ← Finset.prod_mul_distrib]
      by_cases h : ∀ t : Fin T, (f t).Nonempty
      · rw [ite_eq_left (hcond.mpr h), hfw]
        exact Finset.prod_congr rfl fun t _ => (ite_eq_left (h t)).symm
      · rw [ite_eq_right (fun h' => h (hcond.mp h'))]
        push Not at h
        obtain ⟨t₀, ht₀⟩ := h
        exact (Finset.prod_eq_zero (mem_univ t₀)
          (ite_eq_right (Finset.not_nonempty_iff_eq_empty.mpr ht₀))).symm
    simp_rw [hfac]
    rw [← Fintype.prod_sum (fun (_t : Fin T) (S : Finset (Fin n)) =>
      if S.Nonempty then faultWeight (fun _ => a) S else 0)]
    have hstep : ∀ _t : Fin T,
        ∑ S : Finset (Fin n), (if S.Nonempty then faultWeight (fun _ => a) S else 0) =
          1 - (1 - a) ^ n := fun _ => by
      have htot := (isLocalStochastic_faultWeight (Loc := Fin n) (p := fun _ => a)
        (fun _ => ha0) (fun _ => ha1)).sum_eq_one
      have hsplit :
          ∑ S : Finset (Fin n), faultWeight (fun _ : Fin n => a) S =
            faultWeight (fun _ : Fin n => a) (∅ : Finset (Fin n)) +
              ∑ S : Finset (Fin n),
                (if S.Nonempty then faultWeight (fun _ : Fin n => a) S else 0) := by
        rw [← Finset.add_sum_erase (univ : Finset (Finset (Fin n)))
          (faultWeight (fun _ : Fin n => a)) (mem_univ (∅ : Finset (Fin n)))]
        congr 1
        rw [← Finset.sum_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext S
        simp
      have hemp : faultWeight (fun _ : Fin n => a) (∅ : Finset (Fin n)) = (1 - a) ^ n := by
        simp [faultWeight, Finset.prod_const]
      linarith
    rw [Finset.prod_congr rfl fun t _ => hstep t, Finset.prod_const, Finset.card_fin]
  exact (coinAware_survival_ge ha0 ha1 n T).trans (hsurv ▸ hge_surv)

end CoinAware

end PercolationUpperBound
