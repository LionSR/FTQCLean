/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.DefectPeierls
import FTQCLean.Stabilizer.Hilbert.ClusterPreparation
import FTQCLean.Stabilizer.Hilbert.SyndromeTest

/-!
# Trace-distance separation from low local defect density

The same density test accepts a state with sparse defects and rejects
every bounded-spread preparation. Its two error probabilities can both
be exponentially small in the confinement scale at fixed spread. No
assumption on coherences between syndrome sectors is required.
-/

open Matrix Finset Pauli Real
open scoped ComplexOrder

namespace StabCode

variable {ι κ η : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype η] [DecidableEq η] {G : κ → Pauli ι} {S : StabCode ι}
    {ρ σ : Matrix (ι → F2) (ι → F2) ℂ}
    {s t w δ Δ r m ℓ j : ℕ} {α a b d R θ ν : ℝ}

/-- **Strong converse at positive defect density.** The first error
comes from counting connected regions. The second comes from the
protected band and the volume of an input Hamming ball. -/
theorem IsGeneratedBy.traceDistance_of_localMoment (hG : S.IsGeneratedBy G)
    (hw : ∀ i, (G i).weight ≤ w) (hδ : ∀ i, #{k | i ∈ (G k).support} ≤ δ)
    (h : ConfinesComponents G r m α) (hα : 0 ≤ α) (hm : 2 * (m + s) ≤ r)
    (ha : 4 * a * (r + 1) ≤ α * (r + 1 - 2 * (s : ℝ)))
    (hk : hammingBallCard 2 (QCode.activeWidth ι η t) ℓ < 2 ^ S.distanceQubits r)
    (hσ : σ ∈ QCode.spreadStates ι η F2 s t)
    (hb : 0 ≤ b) (hr : 0 < R) (hd : 0 < d)
    (he : d * (↑(s * δ) * ↑(t * w) / (ℓ + 1 : ℝ) * (a * (r + 1))) ≤ R ^ 2)
    (hj : b * (r + 1) + j * (R + ↑(s * δ)) ≤ a * (r + 1) + ↑(s * δ))
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (z : κ → F2)
    (hp : HasLocalMoment (syndromeProb G ρ) (QCode.failures z) (exp θ) ν)
    (hθ : 0 ≤ θ) (hν : 1 ≤ ν) (hΔ : max 1 (δ * (w - 1)) ≤ Δ)
    (hq : densityRatio Δ δ θ b ν < 1) :
    1 - densityError (Fintype.card ι) Δ r (densityRatio Δ δ θ b ν) - 1 / d ^ j ≤
      traceDistance ρ σ := by
  classical
  refine traceDistance_of_syndromeTest hG.isHermitian hG.commute hρ ht hσ
    (fun y => clusterScore G r (QCode.failures z y) ≤ b * (r + 1)) ?_ ?_
  · simp only [not_le]
    exact prob_clusterScore_gt_le hδ
      (fun i => (checkInteraction_degree_le hw hδ i).trans (le_max_right _ _ |>.trans hΔ))
      (le_max_left _ _ |>.trans hΔ) (syndromeProb_nonneg G hρ) hp hθ hν hb hq r
  intro U hu x
  exact (le_div_iff₀' (pow_pos hd j)).2
    (hG.cluster_tail hw hδ h hα hm ha hk hu x z hb hr hd.le he hj)

end StabCode
