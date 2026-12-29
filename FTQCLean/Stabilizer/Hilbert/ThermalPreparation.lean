/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.CheckHamiltonian
import FTQCLean.Stabilizer.Hilbert.ClusterDistance

/-!
# Strong converse for mixed Gibbs state preparation

Combine thermal moments with the common syndrome measurement from
`traceDistance_of_localMoment`. Both error probabilities are explicit.
This works for commuting Pauli checks with dependencies, under
component confinement only up to the scale of the test.
-/

open Matrix Finset Pauli Real
open scoped Matrix.Norms.Operator ComplexOrder

/-- Matrix exponential at inverse temperature `β`, divided by its trace. -/
noncomputable def Matrix.gibbsState {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) (β : ℝ) : Matrix n n ℂ :=
  let B := NormedSpace.exp (((-β : ℝ) : ℂ) • H)
  B.trace⁻¹ • B

namespace StabCode

variable {ι κ η : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype η] [DecidableEq η] {G : κ → Pauli ι} {S : StabCode ι}
    {ρ σ : Matrix (ι → F2) (ι → F2) ℂ}
    {s t w δ Δ r m ℓ j : ℕ} {α a b d R θ ν : ℝ}
    {v J : κ → ℝ} {z β : ℝ}

theorem IsGeneratedBy.gibbsState_checkHamiltonian (hG : S.IsGeneratedBy G) (J : κ → ℝ)
    (β : ℝ) :
    (checkHamiltonian G J).gibbsState β = checkGibbs G (fun i => exp (-β * J i)) := by
  rw [gibbsState, exp_checkHamiltonian hG.isHermitian hG.commute]
  rfl

/-- Local exponential moments of the exact Gibbs law, in the range
where independent bits attain the universal upper bound. -/
theorem IsGeneratedBy.hasLocalMoment_checkGibbs (hG : S.IsGeneratedBy G)
    (hv : ∀ i, 0 ≤ v i) (hz : 0 ≤ z) (hle : ∀ i, v i ≤ z) (hθ : 0 ≤ θ)
    (hh : exp θ * z ^ 2 ≤ 1) :
    HasLocalMoment (syndromeProb G (checkGibbs G v)) (QCode.failures 0) (exp θ)
      ((1 + exp θ * z) / (1 + z)) := by
  have he : syndromeProb G (checkGibbs G v) = F2.Boltzmann.prob (sympSyndromeHom G).range v := by
    funext y
    rw [syndromeProb, hG.trace_sector_checkGibbs hv, Complex.ofReal_re]
  have hf : QCode.failures (0 : κ → F2) = F2.support := by
    funext y
    ext i
    simp [QCode.failures, ne_comm]
  rw [he, hf]
  exact F2.Boltzmann.hasLocalMoment _ hv hz hle (Real.one_le_exp hθ) hh

omit [DecidableEq κ] in
/-- **Thermal preparation test with a tunable tilt.** The distribution
is the true Gibbs law of the weighted check Hamiltonian. The condition
on `θ` permits tilts through twice the minimum penalty times `β`. -/
theorem IsGeneratedBy.traceDistance_gibbs (hG : S.IsGeneratedBy G)
    (hw : ∀ i, (G i).weight ≤ w) (hδ : ∀ i, #{k | i ∈ (G k).support} ≤ δ)
    (h : ConfinesComponents G r m α) (hα : 0 ≤ α) (hm : 2 * (m + s) ≤ r)
    (ha : 4 * a * (r + 1) ≤ α * (r + 1 - 2 * (s : ℝ)))
    (hk : hammingBallCard 2 (QCode.activeWidth ι η t) ℓ < 2 ^ S.distanceQubits r)
    (hσ : σ ∈ QCode.spreadStates ι η F2 s t)
    (hb : 0 ≤ b) (hr : 0 < R) (hd : 0 < d)
    (he : d * (↑(s * δ) * ↑(t * w) / (ℓ + 1 : ℝ) * (a * (r + 1))) ≤ R ^ 2)
    (hj : b * (r + 1) + j * (R + ↑(s * δ)) ≤ a * (r + 1) + ↑(s * δ))
    (hz : 0 ≤ z) (hle : ∀ i, exp (-β * J i) ≤ z) (hθ : 0 ≤ θ)
    (ht : exp θ * z ^ 2 ≤ 1) (hν : (1 + exp θ * z) / (1 + z) ≤ ν)
    (hΔ : max 1 (δ * (w - 1)) ≤ Δ) (hq : densityRatio Δ δ θ b ν < 1) :
    1 - densityError (Fintype.card ι) Δ r (densityRatio Δ δ θ b ν) - 1 / d ^ j ≤
      traceDistance ((checkHamiltonian G J).gibbsState β) σ := by
  classical
  rw [hG.gibbsState_checkHamiltonian]
  have hv (i) := (Real.exp_pos (-β * J i)).le
  have h₁ : 1 ≤ (1 + exp θ * z) / (1 + z) := by
    rw [one_le_div (by positivity)]
    exact add_le_add_right (le_mul_of_one_le_left hz (Real.one_le_exp hθ)) _
  refine hG.traceDistance_of_localMoment hw hδ h hα hm ha hk hσ hb hr hd he hj
    (hG.checkGibbs_posSemidef hv) (hG.trace_checkGibbs hv) 0 ?_ hθ (h₁.trans hν) hΔ hq
  intro A
  exact (hG.hasLocalMoment_checkGibbs hv hz hle hθ ht A).trans
    (pow_le_pow_left₀ (zero_le_one.trans h₁) hν _)

end StabCode
