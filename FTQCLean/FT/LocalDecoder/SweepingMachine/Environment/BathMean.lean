/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Environment.KickMemoryScale
import FTQCLean.FT.LocalDecoder.SweepingMachine.Environment.KickMemoryMean
import FTQCLean.FT.Hamiltonian.BosonicBath.TraceDistanceIntegral

/-!
# The memory with a long-range correlated Gaussian field, for any states with a fixed-field bound

`field_kick_memory`, `field_kick_memory_mean` and `field_kick_memory_scaled` bound the decoded state
of the circuit with coherent kicks of the field of `gaussian_memory`. Their proofs use of the state
only two facts at every value `x` of the field: it is a state, and its trace distance to `ψ` is at
most the weights of `traceDistance_forced_le` whenever the forced locations lie in declared boxes.
This file states them for any family of states with these two properties (`field_state_memory`,
`field_state_memory_mean`, `field_state_memory_scaled`), so that they apply to the two-sided
expansion of a bath that does not commute (`docs/research/baths/noncommuting_bath_proof.md`, Lemma 9
and the conclusion). The proofs are those of `KickMemory.lean`, `KickMemoryMean.lean` and
`KickMemoryScale.lean`, with the state replaced.
-/

open Finset Matrix MeasureTheory SignedNoise SignedNoise.Declared BathAmplitudes BathFamilies
open scoped ComplexOrder

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant
open Toric.Extraction (Anc Bits Slot)

attribute [local instance] Classical.propDecidable

variable {L T J : ℕ} [NeZero L] (K : ScaleWeights L T J)

/-- A state of pairs of vectors of total squared norm `1` has trace `1`. -/
theorem trace_pairs_eq_one {Q N : Type} [Fintype Q] [Fintype N] {ρ : Matrix N N ℂ}
    {u : Q → N → ℂ} (hu : ρ = ∑ k, vecMulVec (u k) (star (u k))) (hn : nsq u = 1) :
    ρ.trace = 1 := by
  rw [hu, trace_sum]
  simp only [trace_vecMulVec]
  refine Complex.ext ?_ ?_
  · rw [Complex.re_sum, Complex.one_re, ← hn, nsq]
    exact sum_congr rfl fun q _ => by rw [dotProduct_comm]
  · rw [Complex.im_sum, Complex.one_im]
    exact sum_eq_zero fun q _ => by
      rw [dotProduct_comm]
      exact (Complex.nonneg_iff.1 (dotProduct_star_self_nonneg (u q))).2.symm

open ScaleWeights in
/-- **`field_kick_memory` for any family of states with a fixed-field bound.** -/
theorem field_state_memory {Kt : ℕ}
    {lam lam₀ δ θ R η A β τ q : ℝ} (hθ : θ ^ 2 = (128 : ℝ) ^ (-δ)) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hlam : 0 ≤ lam) (hlam₀ : lam ≤ lam₀) (hR0 : 0 ≤ R) (hη : lam₀ * R / (1 - θ) ≤ η)
    (hA : 0 ≤ A) (hβ : 1 < β) (hβ20 : β ^ 20 ≤ 2) (hθβ : β * θ ^ 2 ≤ 1)
    (hR : 2 * (A + 92 + 42 / (β - 1)) ≤ R ^ 2) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hq : 0 ≤ q)
    (hqA : (1 + q) ^ (boxRatio ^ 3) - 1 ≤ Real.exp (-A))
    (hC : 4 * 2 ^ 308 * boxConst τ ≤ Real.exp (A / 2))
    {ψ : (Toric.Edge L → F2) → ℂ} (hψ1 : star ψ ⬝ᵥ ψ = 1)
    (ρ : (Var L T J → ℝ) → Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ)
    (hρ : ∀ x, ∃ (Q : Type) (_ : Fintype Q) (u : Q → (Toric.Edge L → F2) → ℂ),
      ρ x = ∑ k, vecMulVec (u k) (star (u k)) ∧ nsq u = 1)
    (hD : ∀ x (D : ℕ → ℕ × ℕ × ℕ → Prop),
      (∀ l ∈ forcedLocs (K.forcedSlots lam δ η x), ∃ j ≤ Kt, D j (locBox j l)) →
      traceDistance (vecMulVec ψ (star ψ)) (ρ x) ≤ ∑ U ∈ (topBoxes L T).powerset with U.Nonempty,
        2 ^ #U * ∏ b ∈ U, weight kidsOf (boxAdj (L := L)) D q (boxRatio ^ 3) Kt b) :
    ∃ g : (Var L T J → ℝ) → ℝ,
      (∀ x, traceDistance (vecMulVec ψ (star ψ)) (ρ x) ≤ g x) ∧ Integrable g (fieldLaw L T J) ∧
      ∫ x, g x ∂(fieldLaw L T J) ≤
        Fintype.card (Fin T × Slot L) * Real.exp (-(A * β ^ (20 * Kt + 1))) +
          18 * ((T + 1) * (L : ℝ) ^ 2 * Real.exp (-(A / (2 * β ^ 19)) * (β ^ 20) ^ Kt)) := by
  set c₀ := (1 + q) ^ (boxRatio ^ 3) - 1
  have hc₀ : 0 ≤ c₀ := sub_nonneg.2 (one_le_pow₀ (by linarith))
  set w : (Var L T J → ℝ) → ℕ × ℕ × ℕ → ℝ := fun x b => K.boxWeight R θ τ c₀ x Kt b
  have hmem := fun x b => fieldWeight_mem (kids := kidsOf) (adj := boxAdj (L := L))
    (HC := K.boxCause R θ) hτ1 ⟨hc₀, hqA.trans (Real.exp_le_one_iff.2 (by linarith))⟩ x Kt b
  set H := K.highCause R θ Kt
  have hwm : ∀ b, Measurable fun x => w x b := fun b =>
    measurable_fieldWeight (K.measurableSet_boxCause R θ) Kt b
  have hwi : ∀ b, Integrable (fun x => w x b) (fieldLaw L T J) := fun b =>
    Integrable.of_bound (hwm b).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
      exact (le_of_eq (Real.norm_of_nonneg (hmem x b).1)).trans (hmem x b).2)
  have hHi : Integrable (H.indicator (1 : (Var L T J → ℝ) → ℝ)) (fieldLaw L T J) :=
    (integrable_const (1 : ℝ)).indicator (K.measurableSet_highCause R θ Kt)
  have hsumi : Integrable (fun x => ∑ b ∈ topBoxes L T, w x b) (fieldLaw L T J) :=
    integrable_finsetSum _ fun b _ => hwi b
  refine ⟨fun x => H.indicator 1 x + 18 * ∑ b ∈ topBoxes L T, w x b, fun x => ?_,
    hHi.add (hsumi.const_mul 18), ?_⟩
  · -- the bound for a fixed field
    change _ ≤ H.indicator 1 x + 18 * ∑ b ∈ topBoxes L T, w x b
    set D := K.boxDeclared R θ τ c₀ x
    have htriv : traceDistance (vecMulVec ψ (star ψ)) (ρ x) ≤ 1 := by
      obtain ⟨Q, _, u, hu, hn⟩ := hρ x
      have hpsd : (ρ x).PosSemidef := by
        rw [hu]
        exact posSemidef_sum _ fun k _ => posSemidef_vecMulVec_self_star _
      exact traceDistance_le_one (posSemidef_vecMulVec_self_star ψ) hpsd
        (by rw [trace_vecMulVec, dotProduct_comm, hψ1]) (trace_pairs_eq_one hu hn)
    have hS : 0 ≤ ∑ b ∈ topBoxes L T, w x b := sum_nonneg fun b _ => (hmem x b).1
    by_cases hx : x ∈ H
    · rw [Set.indicator_of_mem hx, Pi.one_apply]
      linarith
    · rw [Set.indicator_of_notMem hx, zero_add]
      have h0 := hD x D (K.forced_declared hθ hθ0 hθ1 hlam hlam₀ hR0 hη hx)
      have hε : 0 ≤ ∑ U ∈ (topBoxes L T).powerset with U.Nonempty,
          2 ^ #U * ∏ b ∈ U, weight kidsOf (boxAdj (L := L)) D q (boxRatio ^ 3) Kt b :=
        (traceDistance_nonneg _ _).trans h0
      have h1 : traceDistance (vecMulVec ψ (star ψ)) (ρ x) ≤
          min 1 (3 * ∑ U ∈ (topBoxes L T).powerset with U.Nonempty,
            2 ^ #U * ∏ b ∈ U, weight kidsOf (boxAdj (L := L)) D q (boxRatio ^ 3) Kt b) :=
        le_min htriv (h0.trans (by linarith))
      have hweq : ∀ b, weight kidsOf (boxAdj (L := L)) D q (boxRatio ^ 3) Kt b = w x b :=
        fun b => (fieldWeight_eq_weight x q (boxRatio ^ 3) Kt b).symm
      simp only [hweq] at h1
      have h3 := sum_nonempty_le (topBoxes L T) fun b _ => (hmem x b).1
      exact (h1.trans (min_le_min_left 1 (mul_le_mul_of_nonneg_left h3 (by norm_num)))).trans
        (min_exp_le hS)
  · -- the mean
    rw [integral_add hHi (hsumi.const_mul 18), integral_indicator_one
      (K.measurableSet_highCause R θ Kt), integral_const_mul, integral_finsetSum _ fun b _ => hwi b]
    have hC1 : 1 ≤ boxConst τ := by
      have h4 : (1 : ℝ) ≤ ((boxRatio ^ 3 : ℕ) : ℝ) := by
        have h0 : 0 < boxRatio ^ 3 := by positivity
        generalize boxRatio ^ 3 = r at *
        exact_mod_cast h0
      exact one_le_mul_of_one_le_of_one_le (le_max_right _ _) (one_le_pow₀ h4)
    have hE : ∀ b, ∫ x, w x b ∂(fieldLaw L T J) ≤
        Real.exp (-(A / (2 * β ^ 19)) * (β ^ 20) ^ Kt) := fun b => by
      have h5 := K.integral_boxWeight_le hA hβ hβ20 hθ0 hθβ hR0 hR hτ0 hτ1 hc₀ hqA hC Kt b
      have h6 : 0 ≤ ∫ x, w x b ∂(fieldLaw L T J) := integral_nonneg fun x => (hmem x b).1
      exact (le_mul_of_one_le_left h6 (by linarith : (1 : ℝ) ≤ 2 * boxConst τ)).trans h5
    have hcard : ((#(topBoxes L T) : ℕ) : ℝ) = (T + 1) * (L : ℝ) ^ 2 := by
      rw [topBoxes, card_product, card_product, card_range, card_range]
      push_cast; ring
    have h7 : ∑ b ∈ topBoxes L T, ∫ x, w x b ∂(fieldLaw L T J) ≤
        (T + 1) * (L : ℝ) ^ 2 * Real.exp (-(A / (2 * β ^ 19)) * (β ^ 20) ^ Kt) := by
      refine (sum_le_sum fun b _ => hE b).trans (le_of_eq ?_)
      rw [sum_const, nsmul_eq_mul, hcard]
    have h8 := K.prob_highCause_le hA hβ hθ0 hθβ hR0 hR Kt
    linarith

open ScaleWeights in
/-- **`field_kick_memory_mean` for any family of states with a fixed-field bound**: the state
averaged over the field has trace distance at most `#locations · exp(-A β^(20 K + 1)) +
18 (T + 1) L² exp(-(A / (2 β^19)) β^(20 K))` to `ψ`, if its entries are measurable. -/
theorem field_state_memory_mean {Kt : ℕ}
    {lam lam₀ δ θ R η A β τ q : ℝ} (hθ : θ ^ 2 = (128 : ℝ) ^ (-δ)) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hlam : 0 ≤ lam) (hlam₀ : lam ≤ lam₀) (hR0 : 0 ≤ R) (hη : lam₀ * R / (1 - θ) ≤ η)
    (hA : 0 ≤ A) (hβ : 1 < β) (hβ20 : β ^ 20 ≤ 2) (hθβ : β * θ ^ 2 ≤ 1)
    (hR : 2 * (A + 92 + 42 / (β - 1)) ≤ R ^ 2) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hq : 0 ≤ q)
    (hqA : (1 + q) ^ (boxRatio ^ 3) - 1 ≤ Real.exp (-A))
    (hC : 4 * 2 ^ 308 * boxConst τ ≤ Real.exp (A / 2))
    {ψ : (Toric.Edge L → F2) → ℂ} (hψ1 : star ψ ⬝ᵥ ψ = 1)
    (ρ : (Var L T J → ℝ) → Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ)
    (hρ : ∀ x, ∃ (Q : Type) (_ : Fintype Q) (u : Q → (Toric.Edge L → F2) → ℂ),
      ρ x = ∑ k, vecMulVec (u k) (star (u k)) ∧ nsq u = 1)
    (hD : ∀ x (D : ℕ → ℕ × ℕ × ℕ → Prop),
      (∀ l ∈ forcedLocs (K.forcedSlots lam δ η x), ∃ j ≤ Kt, D j (locBox j l)) →
      traceDistance (vecMulVec ψ (star ψ)) (ρ x) ≤ ∑ U ∈ (topBoxes L T).powerset with U.Nonempty,
        2 ^ #U * ∏ b ∈ U, weight kidsOf (boxAdj (L := L)) D q (boxRatio ^ 3) Kt b)
    (hmeas : ∀ i j, AEStronglyMeasurable (fun x => ρ x i j) (fieldLaw L T J)) :
    traceDistance (vecMulVec ψ (star ψ)) (meanMatrix (fieldLaw L T J) ρ) ≤
      Fintype.card (Fin T × Slot L) * Real.exp (-(A * β ^ (20 * Kt + 1))) +
        18 * ((T + 1) * (L : ℝ) ^ 2 * Real.exp (-(A / (2 * β ^ 19)) * (β ^ 20) ^ Kt)) := by
  obtain ⟨g, hle, hgi, hg⟩ := field_state_memory K hθ hθ0 hθ1 hlam hlam₀ hR0 hη hA hβ hβ20 hθβ
    hR hτ0 hτ1 hq hqA hC hψ1 ρ hρ hD
  have htrψ : (vecMulVec ψ (star ψ)).trace = 1 := by
    rw [trace_vecMulVec, dotProduct_comm, hψ1]
  refine (traceDistance_integral_le (posSemidef_vecMulVec_self_star ψ).isHermitian
    (fun x => ?_) (fun x => ?_) (fun i j => ?_) hgi hle).trans hg
  · obtain ⟨Q, _, u, hu, -⟩ := hρ x
    rw [hu]
    exact (posSemidef_sum _ fun k _ => posSemidef_vecMulVec_self_star _).isHermitian
  · obtain ⟨Q, _, u, hu, hn⟩ := hρ x
    exact (trace_pairs_eq_one hu hn).trans htrψ.symm
  · refine Integrable.of_bound (hmeas i j) 1 (Filter.Eventually.of_forall fun x => ?_)
    obtain ⟨Q, _, u, hu, hn⟩ := hρ x
    rw [hu]
    exact (norm_sum_vecMulVec_apply_le _ i j).trans (le_of_eq hn)

end LocalDecoder.Sweep.Circuit
