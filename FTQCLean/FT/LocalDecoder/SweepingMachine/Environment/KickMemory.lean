/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Circuit.ForcedTrace
import FTQCLean.FT.LocalDecoder.SweepingMachine.Environment.BathDeclared

/-!
# The memory with coherent kicks of a long-range correlated Gaussian field

This is route B of `docs/research/baths/quantum_dephasing_bath.md`, for the question of E. Novais,
E. Mucciolo and H. Baranger (arXiv:0710.1624) on baths with slowly decaying correlations. The
classical Gaussian field `φ` of `GaussianMemory.lean` (correlations as slow as `r^(-2δ)`, any
`δ > 0`) acts on the qubits **coherently**: no Pauli twirl is applied. For a fixed value `x` of the
field the noise of the circuit is a `ForcedPeriodNoise`: at the slots where `|φ| > η` the noise may
be of any strength (*forced*); at the other slots its fault-path amplitudes are locally bounded
with the rate `q`.

* `field_kick_memory`: **for every realization `x` of the field the trace distance of the decoded
  state to `ψ` is at most `g x`, and the mean of `g` over the field is at most
  `#locations · exp(-A β^(20 K + 1)) + 18 (T + 1) L² exp(-(A / (2 β^19)) β^(20 K))`**, where
  `R^K ≤ L` is the scale of the top boxes.

## The model, stated plainly

* The forced noise at a slot is that of the field kick `exp(-i φ Z)` together with anything else at
  that slot; the theorem allows any noise there. On the other slots the theorem needs only the
  rate `q` of the fault-path amplitudes (`ForcedPeriodNoise`). For one-qubit kicks and one-location
  terms of a period Hamiltonian, `PeriodAmplitudes.forcedAmplitudes_of_periods` gives such
  amplitudes, when the terms at the forced slots act first; the kicks are instantaneous, and they
  commute with the other terms only if these do not act on the same qubits
  (`PeriodAmplitudes.timeOrderedExp_hamiltonian_union`).
* The commutator of a quantum bath is represented by the coherent terms in the noise periods; it
  is not derived from a bath Hamiltonian.
* The field statistics (`ScaleWeights`) are assumed, not derived from a bath.

## The constants

The constant `boxConst τ` of the recursion is about `exp(4 · 128^60)`, so `A` must be of that
order, and the rates are astronomically small: `q ≤ exp(-A) / 128^60`, `lam ≤ η (1 - θ) / R` with
`R ≈ (2 A)^(1/2)`. The theorem asserts only that a threshold exists, as `general_channel_memory`
does. The kicks at the slots that are not forced have norm at most `η`, so a realization of the
model needs `η` below the rate `q`.

## What is not proved

* The state averaged over the field is treated in `KickMemoryMean.lean`
  (`field_kick_memory_mean`), under measurability of the entries of the state in the field.
* The choice of the scale `K` as a function of `L`, which gives a bound `exp(-c L^κ)` with
  `κ = log₁₂₈ β`, is in `KickMemoryScale.lean` (`field_kick_memory_scaled`).
* The construction of a `ForcedPeriodNoise` from the kicks and a period Hamiltonian, round by
  round, is in `KickPeriods.lean` (`KickRound.exists_forcedPeriodNoise`), and the memory for such
  noise in `KickMemoryHamiltonian.lean` (`field_kick_memory_hamiltonian`).
-/

open Finset Matrix MeasureTheory SignedNoise SignedNoise.Declared

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant
open Toric.Extraction (Anc Bits Slot)

attribute [local instance] Classical.propDecidable

/-- `∑_{∅ ≠ U ⊆ B} 2^#U ∏_{b ∈ U} w b ≤ exp(2 ∑ w) - 1`. -/
theorem sum_nonempty_le {β : Type*} (B : Finset β) {w : β → ℝ} (hw : ∀ b ∈ B, 0 ≤ w b) :
    ∑ U ∈ B.powerset with U.Nonempty, 2 ^ #U * ∏ b ∈ U, w b ≤
      Real.exp (2 * ∑ b ∈ B, w b) - 1 := by
  have h1 : ∑ U ∈ B.powerset with U.Nonempty, 2 ^ #U * ∏ b ∈ U, w b =
      ∏ b ∈ B, (1 + 2 * w b) - 1 := by
    rw [prod_one_add, ← sum_filter_add_sum_filter_not B.powerset (fun U => U.Nonempty)]
    have h2 : (B.powerset.filter fun U => ¬ U.Nonempty) = {∅} := by
      ext U
      simp only [mem_filter, mem_powerset, not_nonempty_iff_eq_empty, mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ empty_subset _, h⟩⟩
    rw [h2, sum_singleton, prod_empty]
    simp only [prod_mul_distrib, prod_const]
    ring
  rw [h1, mul_sum, Real.exp_sum]
  have h3 : ∏ b ∈ B, (1 + 2 * w b) ≤ ∏ b ∈ B, Real.exp (2 * w b) :=
    prod_le_prod₀ (fun b hb => by linarith [hw b hb])
      fun b _ => by linarith [Real.add_one_le_exp (2 * w b)]
  linarith

/-- `min(1, 3 (exp(2 S) - 1)) ≤ 18 S` for `S ≥ 0`. -/
theorem min_exp_le {S : ℝ} (hS : 0 ≤ S) : min 1 (3 * (Real.exp (2 * S) - 1)) ≤ 18 * S := by
  by_cases h : S ≤ 1 / 18
  · refine (min_le_right _ _).trans ?_
    have h1 : Real.exp (2 * S) - 1 ≤ 2 * S * Real.exp (2 * S) := by
      have h2 := Real.add_one_le_exp (-(2 * S))
      have h3 : Real.exp (-(2 * S)) * Real.exp (2 * S) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (2 * S)]
    have h4 : Real.exp (2 * S) ≤ 3 := by
      calc Real.exp (2 * S) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
        _ ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    nlinarith
  · exact (min_le_left _ _).trans (by linarith)

variable {L T J : ℕ} [NeZero L] (K : ScaleWeights L T J)

namespace ScaleWeights

/-- The forced slots of the round `t` for the field `x`: `|φ| > η`. -/
noncomputable def forcedSlots (lam δ η : ℝ) (x : Var L T J → ℝ) (t : Fin T) : Finset (Slot L) :=
  univ.filter fun s => η < |K.field lam δ (t, s) x|

/-- **Causes of a scale above the top level `Kt`**: `20 Kt < i < J`. -/
def highCause (R θ : ℝ) (Kt : ℕ) : Set (Var L T J → ℝ) :=
  ⋃ l : Fin T × Slot L, ⋃ i ∈ Ioo (20 * Kt) J, K.causes 0 R θ i l

theorem measurableSet_highCause (R θ : ℝ) (Kt : ℕ) : MeasurableSet (K.highCause R θ Kt) :=
  MeasurableSet.iUnion fun l => (Ioo (20 * Kt) J).measurableSet_biUnion fun i _ =>
    K.measurableSet_causes 0 R θ i l

/-- The probability of a cause of a scale above the top level. -/
theorem prob_highCause_le {A β R θ : ℝ} (hA : 0 ≤ A) (hβ : 1 < β) (hθ0 : 0 < θ)
    (hθβ : β * θ ^ 2 ≤ 1) (hR0 : 0 ≤ R) (hR : 2 * (A + 92 + 42 / (β - 1)) ≤ R ^ 2) (Kt : ℕ) :
    (fieldLaw L T J).real (K.highCause R θ Kt) ≤
      Fintype.card (Fin T × Slot L) * Real.exp (-(A * β ^ (20 * Kt + 1))) := by
  set E := Real.exp (-(A * β ^ (20 * Kt + 1)))
  have h1 : ∀ i ∈ Ioo (20 * Kt) J, ∀ l, (fieldLaw L T J).real (K.causes 0 R θ i l) ≤
      (2 : ℝ)⁻¹ ^ (i + 1) * E := fun i hi l => by
    refine (K.prob_causes_le hβ le_rfl (by positivity) hθ0 hθβ hR0 hR i l).trans ?_
    refine mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
      (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hβ.le (by have := (mem_Ioo.1 hi).1; omega)) hA)))
      (Real.exp_pos _).le (by positivity)
  have h2 : ∑ i ∈ Ioo (20 * Kt) J, (2 : ℝ)⁻¹ ^ (i + 1) ≤ 1 := by
    refine (sum_le_sum_of_subset_of_nonneg (Ioo_subset_Ico_self.trans
      (Ico_subset_Ico (Nat.zero_le _) le_rfl)) fun _ _ _ => by positivity).trans ?_
    have := geom_sum_Ico_le_of_lt_one (x := (2 : ℝ)⁻¹) (m := 0) (n := J) (by norm_num)
      (by norm_num)
    calc ∑ i ∈ Ico 0 J, (2 : ℝ)⁻¹ ^ (i + 1) = 2⁻¹ * ∑ i ∈ Ico 0 J, (2 : ℝ)⁻¹ ^ i := by
          rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      _ ≤ 2⁻¹ * ((2 : ℝ)⁻¹ ^ 0 / (1 - 2⁻¹)) := by gcongr
      _ = 1 := by norm_num
  calc (fieldLaw L T J).real (K.highCause R θ Kt)
      ≤ ∑ l : Fin T × Slot L, (fieldLaw L T J).real (⋃ i ∈ Ioo (20 * Kt) J, K.causes 0 R θ i l) :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _l : Fin T × Slot L, ∑ i ∈ Ioo (20 * Kt) J, (2 : ℝ)⁻¹ ^ (i + 1) * E :=
        sum_le_sum fun l _ => (measureReal_biUnion_finset_le _ _).trans
          (sum_le_sum fun i hi => h1 i hi l)
    _ = Fintype.card (Fin T × Slot L) * ((∑ i ∈ Ioo (20 * Kt) J, (2 : ℝ)⁻¹ ^ (i + 1)) * E) := by
        rw [sum_const, card_univ, nsmul_eq_mul, sum_mul]
    _ ≤ Fintype.card (Fin T × Slot L) * (1 * E) := by gcongr
    _ = _ := by ring

/-- **Without causes above the top level, the forced locations lie in declared boxes.** -/
theorem forced_declared {lam lam₀ δ θ R η τ c₀ : ℝ} (hθ : θ ^ 2 = (128 : ℝ) ^ (-δ))
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hlam : 0 ≤ lam) (hlam₀ : lam ≤ lam₀) (hR : 0 ≤ R)
    (hη : lam₀ * R / (1 - θ) ≤ η) {Kt : ℕ} {x : Var L T J → ℝ} (hx : x ∉ K.highCause R θ Kt) :
    ∀ l ∈ forcedLocs (K.forcedSlots lam δ η x), ∃ j ≤ Kt,
      K.boxDeclared R θ τ c₀ x j (locBox j l) := by
  intro l hl
  have hl' : η < |K.field lam δ l x| := (mem_filter.1 (mem_filter.1 hl).2).2
  obtain ⟨i, hi⟩ := K.exists_cause_of_abs (q := 0) hθ hθ0 hθ1 hlam hlam₀ hR hη hl'
  have hiK : i ≤ 20 * Kt := by
    by_contra h
    refine hx (Set.mem_iUnion.2 ⟨l, Set.mem_biUnion (mem_Ioo.2 ⟨by omega, ?_⟩) hi⟩)
    rcases hi with ⟨h0, -⟩ | ⟨hJ, -⟩
    · omega
    · exact hJ
  obtain ⟨j, hj⟩ := exists_mem_band i
  refine ⟨j, ?_, K.boxDeclared_of_mem (K.mem_boxCause_of_mem_causes hj hi)⟩
  cases j with
  | zero => exact Nat.zero_le _
  | succ j => have := (mem_Ioc.1 hj).1; omega

end ScaleWeights

open ScaleWeights in
/-- **The memory with coherent kicks of a long-range correlated Gaussian field**, at the scale
`K` of the top boxes. The field `φ = K.field lam δ` is that of `gaussian_memory`, with any `δ > 0`
(`θ² = 128^(-δ)`). For every value `x` of the field the noise of the circuit is a
`ForcedPeriodNoise` with the forced slots `|φ| > η` and the rate `q` elsewhere. Then for every `x`
the trace distance of the decoded state to the encoded state `ψ` is at most `g x`, and the mean of
`g` over the field is at most `#locations · exp(-A β^(20 K + 1)) +
18 (T + 1) L² exp(-(A / (2 β^19)) β^(20 K))`. The conditions on the constants hold for small `lam`
and `q` (`A` large; `R² ≥ 2 (A + 92 + 42 / (β - 1))`; `η ≥ lam R / (1 - θ)`). -/
theorem field_kick_memory (h2 : 2 ≤ L) {Kt m : ℕ} (hm : m + 1 = 20 * Kt)
    (hL : 5000 * 128 ^ m ≤ L) (hK : boxRatio ^ Kt ≤ L)
    {lam lam₀ δ θ R η A β τ q : ℝ} (hθ : θ ^ 2 = (128 : ℝ) ^ (-δ)) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hlam : 0 ≤ lam) (hlam₀ : lam ≤ lam₀) (hR0 : 0 ≤ R) (hη : lam₀ * R / (1 - θ) ≤ η)
    (hA : 0 ≤ A) (hβ : 1 < β) (hβ20 : β ^ 20 ≤ 2) (hθβ : β * θ ^ 2 ≤ 1)
    (hR : 2 * (A + 92 + 42 / (β - 1)) ≤ R ^ 2) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hq : 0 ≤ q)
    (hqA : (1 + q) ^ (boxRatio ^ 3) - 1 ≤ Real.exp (-A))
    (hC : 4 * 2 ^ 308 * boxConst τ ≤ Real.exp (A / 2))
    {E : Type} [Fintype E] [DecidableEq E]
    (N : (x : Var L T J → ℝ) → (t : Fin T) → ForcedPeriodNoise L E q (K.forcedSlots lam δ η x t))
    {ψ : (Toric.Edge L → F2) → ℂ} (hψ : ψ ∈ (toricCode L h2).toStabCode.codeSpace)
    (hψ1 : star ψ ⬝ᵥ ψ = 1) (e : E → ℂ) (he : star e ⬝ᵥ e = 1) :
    ∃ g : (Var L T J → ℝ) → ℝ,
      (∀ x, traceDistance (vecMulVec ψ (star ψ))
        (periodState (planeSweeper m) (2000 * 128 ^ m + 30) (fun t => (N x t).U)
          (fun t => (N x t).D) ψ e) ≤ g x) ∧ Integrable g (fieldLaw L T J) ∧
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
    have htriv : traceDistance (vecMulVec ψ (star ψ))
        (periodState (planeSweeper m) (2000 * 128 ^ m + 30) (fun t => (N x t).U)
          (fun t => (N x t).D) ψ e) ≤ 1 :=
      (traceDistance_forced_le h2 hm hL hK hq (N x) (fun _ _ => True)
        (fun l _ => ⟨0, Nat.zero_le _, trivial⟩) hψ hψ1 e he).trans (min_le_left _ _)
    have hS : 0 ≤ ∑ b ∈ topBoxes L T, w x b := sum_nonneg fun b _ => (hmem x b).1
    by_cases hx : x ∈ H
    · rw [Set.indicator_of_mem hx, Pi.one_apply]
      linarith
    · rw [Set.indicator_of_notMem hx, zero_add]
      have h1 := traceDistance_forced_le h2 hm hL hK hq (N x) D
        (K.forced_declared hθ hθ0 hθ1 hlam hlam₀ hR0 hη hx) hψ hψ1 e he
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

end LocalDecoder.Sweep.Circuit
