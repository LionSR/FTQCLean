/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Environment.CommutingBathMemory
import FTQCLean.FT.LocalDecoder.SweepingMachine.Environment.DephasingPeriods

/-!
# The memory for pure dephasing by a commuting Gaussian bosonic bath

`commuting_bath_memory` for the periods of pure dephasing: on the basis state `b` the period `k`
of the round `t` is `e^{-i θ(b)} W(∑_s z_s(b) f_{(t,s)})`, with the Ising phase
`θ(b) = ∑_{s ≠ s'} J_{ss'} z_s(b) z_{s'}(b)` (`dephasingSym`).

* `map_dephasingSym`: at the field `x` the period is the diagonal matrix of the phases of
  `dephasingRound`.
* `commuting_bath_dephasing_memory`: `commuting_bath_memory` with its hypothesis on the amplitudes
  proved, from `KickPairRound.exists_forcedPeriodNoise` and `dephasingU_eq`, `dephasingD_eq`.
-/

open Finset Matrix MeasureTheory Complex WeylDephasing
open scoped InnerProductSpace

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant
open Toric.Extraction (Anc Bits Slot)

variable {L T J : ℕ} [NeZero L]

/-- The couplings of the period `k < 6` of the round `t` on the basis state `b`. -/
noncomputable def dephasingCoeff (t : Fin T) (k : ℕ) (b : Bits L) : Fin T × Slot L → ℝ :=
  fun l => if l.1 = t ∧ stepOf l.2 = k ∧ k < 6 then zsign l.2 b else 0

/-- **The period of pure dephasing** in the group algebra of the couplings. -/
noncomputable def dephasingSym (Jc : Slot L → Slot L → ℝ) (t : Fin T) (k : ℕ) :
    Matrix (Bits L × Unit) (Bits L × Unit) (AddMonoidAlgebra ℂ (Fin T × Slot L → ℝ)) :=
  diagonal fun q => AddMonoidAlgebra.single (dephasingCoeff t k q.1)
    (cexp (-((dephasingPhase (fun _ => 0) Jc k q.1 : ℝ) : ℂ) * I))

omit [NeZero L] in
theorem map_dephasingSym (w : Fin T × Slot L → Var L T J → ℝ) (x : Var L T J → ℝ)
    (Jc : Slot L → Slot L → ℝ) (t : Fin T) (k : ℕ) :
    (dephasingSym Jc t k).map (toField w x) = diagonal fun q => cexp (-I *
      dephasingPhase (fun s => WeylDephasing.kickField w x (t, s)) Jc k q.1) := by
  rw [dephasingSym, diagonal_map (map_zero _)]
  congr 1
  funext q
  simp only [toField, AddMonoidAlgebra.lift_single, smul_eq_mul]
  change cexp _ * cexp (-((∑ l, dephasingCoeff t k q.1 l * WeylDephasing.kickField w x l : ℝ) :
    ℂ) * I) = _
  rw [← Complex.exp_add]
  congr 1
  have e : ∑ l, dephasingCoeff t k q.1 l * WeylDephasing.kickField w x l =
      ∑ s ∈ stepSet L k, (if k < 6 then WeylDephasing.kickField w x (t, s) else 0) * zsign s q.1 :=
        by
    rw [Fintype.sum_prod_type, sum_eq_single t (fun t' _ ht' => sum_eq_zero fun s _ => by
      simp [dephasingCoeff, ht']) (by simp)]
    rw [stepSet, slots_toFinset, sum_filter]
    refine sum_congr rfl fun s _ => ?_
    by_cases hk : stepOf s = k <;> by_cases h6 : k < 6 <;> simp [dephasingCoeff, hk, h6, mul_comm]
  simp only [dephasingPhase, e]
  push_cast
  simp only [ite_self, Complex.ofReal_zero, zero_mul, sum_const_zero, zero_add]
  ring

omit [NeZero L] in
theorem sum_isingBound_le {φ : Slot L → ℝ} {Jc : Slot L → Slot L → ℝ} {F : Finset (Slot L)}
    {η : ℝ} (hη : 0 ≤ η) (hF : ∀ s ∉ F, |φ s| ≤ η) (l : Slot L) :
    ∑ s, (isingBound φ Jc F l s + isingBound φ Jc F s l) ≤ ∑ s, (|Jc l s| + |Jc s l|) + 2 * η := by
  have h : ∀ s, isingBound φ Jc F l s + isingBound φ Jc F s l ≤
      |Jc l s| + |Jc s l| + if l = s then 2 * η else 0 := fun s => by
    unfold isingBound
    by_cases hs : l = s
    · subst hs
      have := hF l
      split_ifs with h1 h2
      · linarith [abs_nonneg (Jc l l)]
      · push Not at h2
        linarith [abs_nonneg (Jc l l), this h2.1]
      · exact absurd rfl h1
    · simp [hs, Ne.symm hs]
  refine (sum_le_sum fun s _ => h s).trans_eq ?_
  rw [sum_add_distrib, sum_ite_eq]
  simp

theorem le_one_of_pow_le {q A : ℝ} {n : ℕ} (hn : n ≠ 0) (hq : 0 ≤ q) (hA : 0 ≤ A)
    (h : (1 + q) ^ n - 1 ≤ Real.exp (-A)) : q ≤ 1 := by
  have h1 := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ q) n
  have h2 : Real.exp (-A) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h3 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  nlinarith

open ScaleWeights in
/-- **The memory for pure dephasing by a commuting Gaussian bosonic bath.**

`commuting_bath_memory` with its hypothesis on the amplitudes proved. The qubits couple to the
bath through `f_l`, one vector for every location `l`. `⟨f_l, f_m⟩` is real for all pairs of
locations (`hf`): the coupling operators commute at all times, and the bath acts as a classical
Gaussian field with an arbitrary covariance in space and time. The coupling scale by scale
(`CouplesAsScaleField`) realizes the covariances of the field of `gaussian_memory`, which decay as
`r^(-2δ)` for any `δ > 0`; a general spectral density is not covered. The case of couplings that do
not commute, the core of the question of E. Novais, E. Mucciolo and H. Baranger
(arXiv:0710.1624), is not treated.

*The periods.* The period of step `k < 6` of round `t` is `e^{-i θ(b)} W(∑_s z_s(b) f_{(t,s)})` on
the basis state `b`, with `z_s(b) = ±1` the eigenvalue of `Z` on the wire of the slot `s` of step
`k` (`zsign`) and `θ(b) = ∑_{s ≠ s'} J_{ss'} z_s(b) z_{s'}(b)` (`dephasingSym`). This is the form of
the exact solution of the pure-dephasing spin–boson model (J. H. Reina, L. Quiroga and N. F.
Johnson, Phys. Rev. A 65, 032326 (2002); E. Novais and H. U. Baranger, Phys. Rev. Lett. 97, 040501
(2006)); the form and the couplings `J` are data, not derived from a Hamiltonian of the bath.

*Scope.* The bath couples in the periods `0`–`5` (preparation, the layers of CNOTs, readout of the
ancillas); the period `6`, in which the data qubits idle, is noiseless. Extending the bath to
that period is the same glue for `slotData` (its couplings are diagonal in the `Z` basis too) and
needs nothing new.

*The rate.* `∑_s (|J_{ls}| + |J_{sl}|) + 2η ≤ q²` (`hJ`): the unforced kicks `|φ| ≤ η` and the
pairs are the amplitudes of rate `q`, by `KickPairRound.exists_forcedPeriodNoise`. This needs `J`
summable, so decaying faster than `r^(-2)` in two dimensions; for `J` that decays as `r^(-α)` with
`α ≤ 2`, `power_law_no_memory` shows that no memory exists.

*The bound.* For every `L ≥ 5000 · 128^19` one machine decodes the state of the data qubits with
the bath traced out (`commutingBathState`) to trace distance at most
`(#locations + 18 (T + 1) L²) exp(-(A / (2 β^19)) (L / (5000 · 128^20))^κ)`, `κ = log₁₂₈ β`, under
the conditions of `field_kick_memory` on the constants. What is new is the combination: a quantum
bath with commuting couplings and correlations of any power, with coherent Ising interactions. -/
theorem commuting_bath_dephasing_memory {L : ℕ} [NeZero L] (hL : 5000 * 128 ^ 19 ≤ L) :
    ∃ (B : Type) (_ : Fintype B) (M : InvariantMachine 2 B) (ℓ : ℕ),
      Fintype.card B ≤ 2 ^ (2 * Nat.log 2 L ^ 2) ∧ ℓ ≤ L ∧
      ∀ (T J : ℕ) (K : ScaleWeights L T J) {lam lam₀ δ θ R η A β τ q : ℝ},
        θ ^ 2 = (128 : ℝ) ^ (-δ) → 0 < θ → θ < 1 → 0 ≤ lam → lam ≤ lam₀ → 0 ≤ R →
        lam₀ * R / (1 - θ) ≤ η → 0 ≤ A → 1 < β → β ^ 20 ≤ 2 → β * θ ^ 2 ≤ 1 →
        2 * (A + 92 + 42 / (β - 1)) ≤ R ^ 2 → 0 < τ → τ ≤ 1 → 0 ≤ q →
        (1 + q) ^ (boxRatio ^ 3) - 1 ≤ Real.exp (-A) →
        4 * 2 ^ 308 * boxConst τ ≤ Real.exp (A / 2) →
        ∀ {𝒜 H : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] [StarRing 𝒜] [StarModule ℂ 𝒜]
          [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : WeylSystem 𝒜 H} (Q : QuasiFree S)
          (f : Fin T × Slot L → H) (hf : ∀ l m, (⟪f l, f m⟫_ℂ).im = 0),
        CouplesAsScaleField Q f K lam δ →
        ∀ (Jc : Fin T → Slot L → Slot L → ℝ),
        (∀ t l, ∑ s, (|Jc t l s| + |Jc t s l|) + 2 * η ≤ q ^ 2) →
        ∀ ψ ∈ (toricCode L (le_trans (by norm_num) hL)).toStabCode.codeSpace,
        star ψ ⬝ᵥ ψ = 1 →
        traceDistance (vecMulVec ψ (star ψ))
            (commutingBathState Q f hf M ℓ (fun t k => dephasingSym (Jc t) t k) (fun _ => 1) ψ) ≤
          (Fintype.card (Fin T × Slot L) + 18 * ((T + 1) * (L : ℝ) ^ 2)) *
            Real.exp (-(A / (2 * β ^ 19)) *
              ((L : ℝ) / (5000 * 128 ^ 20)) ^ Real.logb 128 β) := by
  obtain ⟨B, hB, M, ℓ, hc, hℓ, h⟩ := commuting_bath_memory hL
  refine ⟨B, hB, M, ℓ, hc, hℓ, fun T J K lam lam₀ δ θ R η A β τ q hθ hθ0 hθ1 hlam hlam₀ hR0 hη
    hA hβ hβ20 hθβ hR hτ0 hτ1 hq hqA hC 𝒜 H _ _ _ _ _ _ S Q f hf hcov Jc hJ ψ hψ hψ1 => ?_⟩
  have hη0 : 0 ≤ η := (div_nonneg (mul_nonneg (hlam.trans hlam₀) hR0) (by linarith)).trans hη
  have hq1 : q ≤ 1 := le_one_of_pow_le (pow_ne_zero _ (pow_ne_zero _ (by norm_num))) hq hA hqA
  have hN : ∀ x t, ∃ N : ForcedPeriodNoise L Unit q (K.forcedSlots lam δ η x t),
      N.U = (dephasingRound (fun s => K.field lam δ (t, s) x) (Jc t)
        (K.forcedSlots lam δ η x t)).U ∧
      N.D = (dephasingRound (fun s => K.field lam δ (t, s) x) (Jc t)
        (K.forcedSlots lam δ η x t)).D := fun x t =>
    KickPairRound.exists_forcedPeriodNoise _ (fun s s' => by
      unfold isingBound; split_ifs <;> simp [abs_nonneg]) hq hq1 fun l =>
      (sum_isingBound_le hη0 (fun s hs => not_lt.1 fun h => hs (by simp [forcedSlots, h])) l).trans
        (hJ t l)
  choose N hNU hND using hN
  refine h T J K hθ hθ0 hθ1 hlam hlam₀ hR0 hη hA hβ hβ20 hθβ hR hτ0 hτ1 hq hqA hC Q f hf hcov
    _ _ N (fun x t k => ?_) (fun x t => ?_) ψ hψ hψ1
  · rw [hNU, dephasingU_eq, map_dephasingSym]
    simp only [field_scaleWeight]
  · rw [hND, dephasingD_eq, Matrix.map_one _ (map_zero _) (map_one _)]

end LocalDecoder.Sweep.Circuit
