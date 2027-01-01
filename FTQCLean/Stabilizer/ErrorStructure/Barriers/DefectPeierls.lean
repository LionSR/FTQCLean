/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.UnionBound
import FTQCLean.Stabilizer.ErrorStructure.Barriers.ClusterScore
import FTQCLean.Stabilizer.ErrorStructure.Barriers.DefectMoments

/-!
# Peierls estimate for measurements of local defect density

Apply a tilted moment bound on incident checks and sum over large
connected sets of *qubits*. The check and qubit index sets may
differ. For the density criterion see arXiv:2612.20977, Definition
2.21. We keep the tilt free, including in the presence of redundant
checks.
-/

open SimpleGraph Finset Real

variable {κ Ω : Type*} [DecidableEq κ] [Fintype Ω] {p : Ω → ℝ} {F : Ω → Finset κ}
    {δ Δ r : ℕ} {θ b ν : ℝ}

/-- A region of `l` sites touches at most `δ * l` checks. -/
theorem Finset.HasLocalMoment.region_bound (h : HasLocalMoment p F (exp θ) ν)
    (hp : ∀ y, 0 ≤ p y) (hθ : 0 ≤ θ) (hν : 1 ≤ ν)
    {A : Finset κ} {l : ℕ} (ha : #A ≤ l * δ) (b : ℝ) :
    ∑ y with b * l < (#(F y ∩ A) : ℝ), p y ≤ (ν ^ δ / exp (θ * b)) ^ l := by
  rw [div_pow, le_div_iff₀ (by positivity), sum_mul]
  have hl : ν ^ #A ≤ (ν ^ δ) ^ l := by
    rw [← pow_mul, Nat.mul_comm]
    exact pow_le_pow_right₀ hν ha
  refine le_trans ?_ ((h A).trans hl)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (univ.filter fun y => b * l < (#(F y ∩ A) : ℝ)))
    fun y _ _ => mul_nonneg (hp y) (by positivity))
  refine sum_le_sum fun y hy => mul_le_mul_of_nonneg_left ?_ (hp y)
  rw [← exp_natCast_mul, ← exp_natCast_mul, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (mem_filter.1 hy).2.le hθ]

namespace StabCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] {G : κ → Pauli ι}

/-- Ratio for successive sizes of connected witnesses. -/
noncomputable def densityRatio (Δ δ : ℕ) (θ b ν : ℝ) : ℝ :=
  exp 1 * Δ * (ν ^ δ / exp (θ * b))

/-- Geometric tail from the first size above `r`. -/
noncomputable def densityError (n Δ r : ℕ) (ρ : ℝ) : ℝ :=
  n / (exp 1 * Δ) * ρ ^ (r + 1) / (1 - ρ)

/-- **Local density test.** A single tilted moment for each check
set suffices. The number of witnesses is controlled by the number of
qubits and the degree of the check interaction graph. -/
theorem prob_clusterScore_gt_le [DecidableRel (checkInteraction G).Adj]
    (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ)
    (hΔ : ∀ i, #((checkInteraction G).neighborFinset i) ≤ Δ) (hd : 1 ≤ Δ)
    (hp : ∀ y, 0 ≤ p y) (h : HasLocalMoment p F (exp θ) ν)
    (hθ : 0 ≤ θ) (hν : 1 ≤ ν) (hb : 0 ≤ b)
    (hr : densityRatio Δ δ θ b ν < 1) (r : ℕ) :
    ∑ y with b * (r + 1) < clusterScore G r (F y), p y ≤
      densityError (Fintype.card ι) Δ r (densityRatio Δ δ θ b ν) := by
  classical
  let H := checkInteraction G
  let L := H.connectedClustersGE (r + 1)
  let E (C : Finset ι) (y : Ω) := b * #C < (#(F y ∩ incidentChecks G C) : ℝ)
  have hh (y : Ω) : b * (r + 1) < clusterScore G r (F y) ↔ ∃ C ∈ L, E C y := by
    rw [← not_le, clusterScore_le_iff hb]
    push Not
    simp only [L, E, H, mem_connectedClustersGE, Nat.succ_le_iff]
    exact ⟨fun ⟨C, hc, hs, he⟩ => ⟨C, ⟨hs, hc⟩, he⟩,
      fun ⟨C, ⟨hs, hc⟩, he⟩ => ⟨C, hc, hs, he⟩⟩
  simp_rw [hh]
  have hn : 0 ≤ ν := zero_le_one.trans hν
  exact (sum_filter_exists_le L E p hp).trans
    (H.sum_connectedClustersGE_le hΔ hd (Nat.succ_pos _) (by positivity) hr
      fun C _ => h.region_bound hp hθ hν (card_incidentChecks_le hδ C) b)

end StabCode
