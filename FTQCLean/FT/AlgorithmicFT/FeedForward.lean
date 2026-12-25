/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AlgorithmicFT.LogicalLaw
import FTQCLean.ForMathlib.Probability.HistoryLaw

/-!
# Algorithmic fault tolerance with feed-forward of the logical outcomes

A computation runs a sequence of transversal circuits. The circuit of step `k` is chosen by the
decoded logical outcomes of the earlier steps. We prove that the errors of the steps add up: the
joint law of the decoded outcomes of `N` steps is within the sum of the bounds of the threshold
theorem of the law of the computation in which every step has the outcomes of the ideal logical
circuit and chooses the later steps with them.

Source: Zhou et al. (`2406.17653v2`), Theorem 1 and Supplementary Theorem 10.

**Scope restriction (separate steps).** Each step acts on new blocks and measures them, and its
noise does not depend on the noise of the earlier steps. The joint law of the outcomes is the
product of the laws of the steps along the history. The source also carries blocks from one step to
the next.

## Main statements

* `TimedCircuit.isProbDist_mixedDecodedOutLaw_withExtraction`: the decoded outputs of one circuit
  have a probability distribution.
* `TimedCircuit.tvDist_feedForward_le`: the threshold theorem with feed-forward.
-/

open Matrix Finset FlatCircuit QuantumCircuit ComposableFT

namespace TimedCircuit

variable {β ι K Λ : Type} [DecidableEq β] [DecidableEq ι] [DecidableEq K] [Fintype β] [Fintype ι]
  [Fintype K] [Fintype Λ] [DecidableEq Λ] {τ : K → CheckBasis} {H : Matrix K ι F2} {D : ℕ}
  {col : K → ι → Fin D} {G : CheckBasis → Matrix Λ ι F2} {r c d : ℕ}

/-- The decoded outputs of the physical circuit have a probability distribution. -/
theorem isProbDist_mixedDecodedOutLaw_withExtraction {L : TimedCircuit β} {pb mb : β → CheckBasis}
    (hcol : IsSchedule τ H col) (hL : L.IsTransversal pb mb)
    (hcss : ∀ j j', τ j ≠ τ j' → H j ⬝ᵥ H j' = 0)
    (dec : Decoder (dem _ (L.detectorData pb mb τ H col hcol G)
      (L.withExtraction τ H col hcol).faultModel))
    {w : Finset (L.withExtraction τ H col hcol).Mech → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p) :
    IsProbDist (mixedDecodedOutLaw _ (L.detectorData pb mb τ H col hcol G)
      (L.withExtraction τ H col hcol).faultModel dec 0 (L.physicalInput pb τ) w) := by
  have hbd := fun (d : Fin L.N × β × K) q => eq_of_detectorRegion_ne_zero (col := col) hL hcss d q
  have h1 := isRegion_detector (H := H) hcol hL
  have h2 := isRegion_output (H := H) (G := G) hcol hL
  have h3 := fun f => isProbDist_decodedOutLaw_random _ (L.detectorData pb mb τ H col hcol G)
    (L.withExtraction τ H col hcol).faultModel dec (L.physicalInput pb τ) 0
    (fun d o hne => cleanDetObsProb_eq_zero_of_typed (fun _ => rfl) (fun _ => rfl) h1 h2 hbd d o
      hne)
    (isProbDist_cleanObsLaw_of_typed (fun _ => rfl) (fun _ => rfl) h1 h2 hbd) f
  exact isProbDist_mixedLaw hw.nonneg hw.sum_eq_one fun E => h3 _

/-- **The threshold theorem with feed-forward.** After the decoded outcomes `h` of the first `k`
steps, step `k` runs the logical circuit `L k h` on new blocks of the code, with one round of noisy
syndrome extraction after each step, a decoder `dec k h` and local stochastic noise of rate `p`.
If the spacetime volume of step `k` is at most `V k`, the joint law of the decoded outcomes of `N`
steps differs from the law with ideal logical circuits by at most `∑ k < N, V k` times
`16 (p / p₀) ^ (d / (2 max 1 (r / 2))) / (1 - √(p / p₀))` in total variation. -/
theorem tvDist_feedForward_le
    {L : ∀ k : ℕ, (Fin k → Option (β × Λ → F2)) → TimedCircuit β}
    {pb mb : ∀ k : ℕ, (Fin k → Option (β × Λ → F2)) → β → CheckBasis}
    (hcol : IsSchedule τ H col) (hL : ∀ k h, (L k h).IsTransversal (pb k h) (mb k h))
    (hG : ∀ t, LinearIndependent F2 (G t)) (hGH : ∀ t l j, τ j ≠ t → H j ⬝ᵥ G t l = 0)
    (hcss : ∀ j j', τ j ≠ τ j' → H j ⬝ᵥ H j' = 0) (hr : ∀ j, hammingNorm (H j) ≤ r)
    (hc : ∀ i, #{j | H j i ≠ 0} ≤ c) (hd0 : 0 < d)
    (hd : ∀ t l (e : ι → F2), (∀ j, τ j = t → e ⬝ᵥ H j = 0) → e ⬝ᵥ G t l ≠ 0 → d ≤ hammingNorm e)
    {dec : ∀ k h, Decoder (dem _ ((L k h).detectorData (pb k h) (mb k h) τ H col hcol G)
      ((L k h).withExtraction τ H col hcol).faultModel)} (hdec : ∀ k h, (dec k h).IsClusterHalving)
    {w : ∀ k h, Finset ((L k h).withExtraction τ H col hcol).Mech → ℝ} {p : ℝ}
    (hw : ∀ k h, IsLocalStochastic (w k h) fun _ => p) (hp0 : 0 ≤ p) (hp : p < aftThreshold D r c)
    {V : ℕ → ℕ} (hV : ∀ k h, (L k h).spacetimeVolume ι K D ≤ V k) (N : ℕ) :
    statDist
      (historyLaw (fun k h => mixedDecodedOutLaw _
        ((L k h).detectorData (pb k h) (mb k h) τ H col hcol G)
        ((L k h).withExtraction τ H col hcol).faultModel (dec k h) 0
        ((L k h).physicalInput (pb k h) τ) (w k h)) N)
      (historyLaw (fun k h => liftIdeal fun o => ∏ l, (L k h).outcomeLaw (pb k h)
        fun b => o (b, l)) N) ≤
      16 * (∑ k ∈ range N, (V k : ℝ)) / (1 - √(p / aftThreshold D r c)) *
          (p / aftThreshold D r c) ^ ((d : ℝ) / (2 * (max 1 (r / 2) : ℕ))) := by
  have hM : ∀ k h, IsProbDist (liftIdeal fun o : β × Λ → F2 => ∏ l, (L k h).outcomeLaw (pb k h)
      fun b => o (b, l)) := fun k h => by
    rw [← cleanObsLaw_withExtraction hcol (hL k h) hG hGH hcss]
    exact isProbDist_liftIdeal (isProbDist_cleanObsLaw_of_typed (fun _ => rfl) (fun _ => rfl)
      (isRegion_detector hcol (hL k h)) (isRegion_output hcol (hL k h))
      (eq_of_detectorRegion_ne_zero (hL k h) hcss))
  have hx : 0 ≤ 1 - √(p / aftThreshold D r c) :=
    sub_nonneg.2 (Real.sqrt_le_one.2 ((div_le_one (aftThreshold_pos D r c)).2 hp.le))
  have hy : 0 ≤ (p / aftThreshold D r c) ^ ((d : ℝ) / (2 * (max 1 (r / 2) : ℕ))) :=
    Real.rpow_nonneg (div_nonneg hp0 (aftThreshold_pos D r c).le) _
  refine (statDist_historyLaw_le (fun k h => isProbDist_mixedDecodedOutLaw_withExtraction hcol
    (hL k h) hcss (dec k h) (hw k h)) hM (ε := fun k => 16 * V k /
      (1 - √(p / aftThreshold D r c)) *
        (p / aftThreshold D r c) ^ ((d : ℝ) / (2 * (max 1 (r / 2) : ℕ)))) (fun k h => ?_)
          N).trans_eq ?_
  · refine (tvDist_withExtraction_outcomeLaw_le hcol (hL k h) hG hGH hcss hr hc hd0 hd (hdec k h)
      (hw k h) hp0 hp).trans ?_
    have h1 : ((L k h).spacetimeVolume ι K D : ℝ) ≤ V k := Nat.cast_le.2 (hV k h)
    gcongr
  · rw [← sum_mul, ← sum_div, ← mul_sum]

end TimedCircuit
