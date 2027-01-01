/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Environment.KickMemory
import FTQCLean.FT.Hamiltonian.BosonicBath.TraceDistanceIntegral

/-!
# The memory with coherent kicks: the state averaged over the field

`field_kick_memory` bounds, for every realization of the Gaussian field, the trace distance by a
function `g` with a small mean. The state of the memory is the mean of the states of the
realizations. With the convexity of the trace distance (`Matrix.traceDistance_integral_le`) this
gives the bound for that state.

* `trace_periodState_forced`, `norm_periodState_apply_le`: the states of the circuit with forced
  slots have trace `1`, and their entries have modulus at most `1`.
* `field_kick_memory_mean`: **the trace distance of the state averaged over the field to the
  encoded state is at most `#locations · exp(-A β^(20 K + 1)) + 18 (T + 1) L² exp(-(A / (2 β^19))
  β^(20 K))`**, if the entries of the state are measurable functions of the field.
-/

open Finset Matrix MeasureTheory SignedNoise BathAmplitudes BathFamilies PeriodAmplitudes
open scoped ComplexOrder

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant
open Toric.Extraction (Anc Bits Slot)

/-- The entries of a sum of rank-one matrices are bounded by the total squared norm. -/
theorem norm_sum_vecMulVec_apply_le {Q N : Type} [Fintype Q] [Fintype N] (v : Q → N → ℂ)
    (i j : N) : ‖(∑ q, vecMulVec (v q) (star (v q))) i j‖ ≤ nsq v := by
  rw [nsq_eq, Matrix.sum_apply]
  refine (norm_sum_le _ _).trans (sum_le_sum fun q _ => ?_)
  rw [vecMulVec_apply, Pi.star_apply, norm_mul, norm_star]
  have hi := single_le_sum (f := fun x => ‖v q x‖ ^ 2) (fun _ _ => by positivity) (mem_univ i)
  have hj := single_le_sum (f := fun x => ‖v q x‖ ^ 2) (fun _ _ => by positivity) (mem_univ j)
  nlinarith [sq_nonneg (‖v q i‖ - ‖v q j‖), norm_nonneg (v q i), norm_nonneg (v q j)]

variable {L T : ℕ} [NeZero L] {E : Type} [Fintype E] [DecidableEq E]

/-- The vectors of the state of the circuit with forced slots have total squared norm `1`. -/
theorem nsq_periodState_forced {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ) {p : ℝ}
    {F : Fin T → Finset (Slot L)} (N : (t : Fin T) → ForcedPeriodNoise L E p (F t))
    {ψ : (Toric.Edge L → F2) → ℂ} (hψ1 : star ψ ⬝ᵥ ψ = 1) {e : E → ℂ} (he : star e ⬝ᵥ e = 1) :
    nsq (fun (q : (Fin (T + 1) → Anc L → F2) × E) x =>
      (periodKraus M ℓ (fun t => (N t).U) (fun t => (N t).D) q.1 *ᵥ withBath ψ e) (x, q.2)) =
        1 := by
  obtain ⟨Km, hKm⟩ := forcedAmplitudes_memory N
  rw [nsq_slice fun rs => periodKraus M ℓ (fun t => (N t).U) (fun t => (N t).D) rs *ᵥ
    withBath ψ e]
  exact (nsq_correction M ℓ _ _).trans ((hKm.preserves _).trans (by
    rw [withBath_dotProduct hψ1 he, Complex.one_re]))

/-- **The state of the circuit with forced slots has trace `1`.** -/
theorem trace_periodState_forced {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ) {p : ℝ}
    {F : Fin T → Finset (Slot L)} (N : (t : Fin T) → ForcedPeriodNoise L E p (F t))
    {ψ : (Toric.Edge L → F2) → ℂ} (hψ1 : star ψ ⬝ᵥ ψ = 1) {e : E → ℂ} (he : star e ⬝ᵥ e = 1) :
    (periodState M ℓ (fun t => (N t).U) (fun t => (N t).D) ψ e).trace = 1 := by
  set v : (Fin (T + 1) → Anc L → F2) × E → (Toric.Edge L → F2) → ℂ := fun q x =>
    (periodKraus M ℓ (fun t => (N t).U) (fun t => (N t).D) q.1 *ᵥ withBath ψ e) (x, q.2)
  have h4 := nsq_periodState_forced M ℓ N hψ1 he
  change (∑ q, vecMulVec (v q) (star (v q))).trace = 1
  rw [trace_sum]
  simp only [trace_vecMulVec]
  refine Complex.ext ?_ ?_
  · rw [Complex.re_sum, Complex.one_re, ← h4, nsq]
    exact sum_congr rfl fun q _ => by rw [dotProduct_comm]
  · rw [Complex.im_sum, Complex.one_im]
    exact sum_eq_zero fun q _ => by
      rw [dotProduct_comm]
      exact (Complex.nonneg_iff.1 (dotProduct_star_self_nonneg (v q))).2.symm

open ScaleWeights in
/-- **The memory with coherent kicks of a long-range correlated Gaussian field, for the state
averaged over the field.** The hypotheses are those of `field_kick_memory`, and the entries of the
state are measurable functions of the field. The state averaged over the field (entry by entry)
has trace distance at most `#locations · exp(-A β^(20 K + 1)) +
18 (T + 1) L² exp(-(A / (2 β^19)) β^(20 K))` to the encoded state `ψ`. -/
theorem field_kick_memory_mean {J : ℕ} (K : ScaleWeights L T J) (h2 : 2 ≤ L) {Kt m : ℕ}
    (hm : m + 1 = 20 * Kt) (hL : 5000 * 128 ^ m ≤ L) (hK : boxRatio ^ Kt ≤ L)
    {lam lam₀ δ θ R η A β τ q : ℝ} (hθ : θ ^ 2 = (128 : ℝ) ^ (-δ)) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hlam : 0 ≤ lam) (hlam₀ : lam ≤ lam₀) (hR0 : 0 ≤ R) (hη : lam₀ * R / (1 - θ) ≤ η)
    (hA : 0 ≤ A) (hβ : 1 < β) (hβ20 : β ^ 20 ≤ 2) (hθβ : β * θ ^ 2 ≤ 1)
    (hR : 2 * (A + 92 + 42 / (β - 1)) ≤ R ^ 2) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hq : 0 ≤ q)
    (hqA : (1 + q) ^ (boxRatio ^ 3) - 1 ≤ Real.exp (-A))
    (hC : 4 * 2 ^ 308 * boxConst τ ≤ Real.exp (A / 2))
    (N : (x : Var L T J → ℝ) → (t : Fin T) → ForcedPeriodNoise L E q (K.forcedSlots lam δ η x t))
    {ψ : (Toric.Edge L → F2) → ℂ} (hψ : ψ ∈ (toricCode L h2).toStabCode.codeSpace)
    (hψ1 : star ψ ⬝ᵥ ψ = 1) (e : E → ℂ) (he : star e ⬝ᵥ e = 1)
    (hmeas : ∀ i j, AEStronglyMeasurable (fun x => periodState (planeSweeper m)
      (2000 * 128 ^ m + 30) (fun t => (N x t).U) (fun t => (N x t).D) ψ e i j)
        (fieldLaw L T J)) :
    traceDistance (vecMulVec ψ (star ψ)) (meanMatrix (fieldLaw L T J) fun x =>
      periodState (planeSweeper m) (2000 * 128 ^ m + 30) (fun t => (N x t).U)
        (fun t => (N x t).D) ψ e) ≤
      Fintype.card (Fin T × Slot L) * Real.exp (-(A * β ^ (20 * Kt + 1))) +
        18 * ((T + 1) * (L : ℝ) ^ 2 * Real.exp (-(A / (2 * β ^ 19)) * (β ^ 20) ^ Kt)) := by
  obtain ⟨g, hle, hgi, hg⟩ := field_kick_memory K h2 hm hL hK hθ hθ0 hθ1 hlam hlam₀ hR0 hη hA hβ
    hβ20 hθβ hR hτ0 hτ1 hq hqA hC N hψ hψ1 e he
  have htrψ : (vecMulVec ψ (star ψ)).trace = 1 := by
    rw [trace_vecMulVec, dotProduct_comm, hψ1]
  refine (traceDistance_integral_le (posSemidef_vecMulVec_self_star ψ).isHermitian
    (fun x => (posSemidef_sum _ fun q _ => posSemidef_vecMulVec_self_star _).isHermitian)
    (fun x => (trace_periodState_forced _ _ (N x) hψ1 he).trans htrψ.symm) (fun i j => ?_) hgi
    hle).trans hg
  refine Integrable.of_bound (hmeas i j) 1 (Filter.Eventually.of_forall fun x => ?_)
  exact (norm_sum_vecMulVec_apply_le _ i j).trans
    (le_of_eq (nsq_periodState_forced _ _ (N x) hψ1 he))

end LocalDecoder.Sweep.Circuit
