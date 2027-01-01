/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.FaultPaths.PeriodEvents
import FTQCLean.FT.LocalDecoder.SweepingMachine.Circuit.HamiltonianMemory

/-!
# The local memory with long-range interactions

The setting is that of `HamiltonianMemory.lean`, but now all pairs of locations of a noise period
interact directly. The Hamiltonian of a period is `1 ⊗ HB t + ∑ s s', H s s' t`, where `H s s' t`
acts on the qubits of the locations `s` and `s'` and on one common environment.

* `pair_memory`: **the translation-invariant local memory for the toric code works for this noise**,
  if the norms of all terms at any one location have a sum of at most `exp(-2A)`, `A ≥ 578`.
* `power_law_memory`: the case of a power law. The term of two locations at the distance `d` on the
  torus has norm at most `lam (1 + d)^(-α)`, for any `α > 2`, and `512 lam Z(α) ≤ exp(-2A)` with
  `Z(α) = ∑ r ≥ 0, (r + 1)^(1 - α)`. The threshold for `lam` does not depend on the size `L`.

## Comparison

D. Aharonov, A. Kitaev and J. Preskill, arXiv:quant-ph/0510231, prove a threshold for this noise and
concatenated codes, if the exponent is larger than the dimension of space, here `2`. J. Preskill,
arXiv:1207.6131, extends it to terms with more than two qubits. The bound for the amplitudes in
`PeriodEvents.lean` is theirs. We found no earlier proof for a topological code; our search was
short. A. Hutter and D. Loss, arXiv:1402.3108, study the surface code with a bosonic environment;
there the terms are not bounded, and the theorem here does not apply.

## Limits

* The ideal operations (preparations, gates, readouts) are instantaneous, between the noise periods.
  Noise during gates of finite duration is not treated.
* Only locations of the same period interact directly. Noise in different periods is correlated by
  the environment.
* The environment has a finite dimension, the interactions with it are bounded, and the Hamiltonians
  are continuous in every period.
* The input is a pure state of the code, without errors and without correlation with the
  environment. The last syndrome measurement and the decoder have no faults, and the environment
  does not act on the records.
* The bound for `lam` is very small, and it is not optimized.
-/

open Finset Matrix PeriodAmplitudes PeriodHamiltonian PeriodEvents NonMarkovianModel
open scoped Kronecker Matrix.Norms.L2Operator

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant
open Toric.Extraction (Bits Slot)

variable {L T : ℕ} {E : Type} [Fintype E] [DecidableEq E]

/-! ### Interactions of pairs -/

/-- **The Hamiltonians of a round with interactions of pairs.** `HB k t` is the Hamiltonian of the
environment in the period `k`. The term `H s s' t` acts on the qubits of the locations `s` and `s'`
and on the environment, if both belong to the same period `k < 6`; `HD s s' t` is the term for the
last period, on the data qubits. The norms are at most `g s s'`. -/
structure PairHamiltonian (L : ℕ) (E : Type) [Fintype E] [DecidableEq E]
    (g : Slot L → Slot L → ℝ) where
  /-- the Hamiltonians of the environment -/
  HB : ℕ → ℝ → Matrix E E ℂ
  /-- the interactions in the periods `0, …, 5` -/
  H : Slot L → Slot L → ℝ → Matrix (Bits L × E) (Bits L × E) ℂ
  /-- the interactions in the last period -/
  HD : Slot L → Slot L → ℝ → Matrix ((Toric.Edge L → F2) × E) ((Toric.Edge L → F2) × E) ℂ
  period : ∀ k < 6, IsPairPeriod (layerOp k) (stepSet L k) (HB k) H g
  period_data : IsPairPeriod idleOp (stepSet L 6) (HB 6) HD g

theorem stepSet_nonempty [NeZero L] {k : ℕ} (hk : k ≤ 6) : (stepSet L k).Nonempty := by
  have h : ∀ s : Slot L, stepOf s = k → (stepSet L k).Nonempty := fun s hs =>
    ⟨s, mem_filter.2 ⟨by rw [slots_toFinset]; exact mem_univ _, hs⟩⟩
  interval_cases k
  · exact h (.prep (.inr (.inl (0, 0)))) rfl
  · exact h (.cnot .east (.inl (0, 0))) rfl
  · exact h (.cnot .north (.inl (0, 0))) rfl
  · exact h (.cnot .south (.inl (0, 0))) rfl
  · exact h (.cnot .west (.inl (0, 0))) rfl
  · exact h (.read (.inl (0, 0))) rfl
  · exact h (.finalIdle (.inl (0, 0))) rfl

namespace PairHamiltonian

variable {g : Slot L → Slot L → ℝ} (H : PairHamiltonian L E g)

/-- The evolution in the period `k < 6`. -/
noncomputable def U (k : ℕ) : Matrix (Bits L × E) (Bits L × E) ℂ :=
  timeOrderedExp (pairHamiltonian _ (stepSet L k) (H.HB k) H.H) 1

/-- The evolution of data qubits and environment in the last period. -/
noncomputable def D : Matrix ((Toric.Edge L → F2) × E) ((Toric.Edge L → F2) × E) ℂ :=
  timeOrderedExp (pairHamiltonian _ (stepSet L 6) (H.HB 6) H.HD) 1

variable [NeZero L] [Nonempty E]

/-- The Hamiltonians give noise periods with locally bounded amplitudes. -/
theorem exists_periodNoise (hg : ∀ s s', 0 ≤ g s s') {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hsum : ∀ l, ∑ s, (g l s + g s l) ≤ ρ ^ 2) :
    ∃ N : PeriodNoise L E ρ, N.U = H.U ∧ N.D = H.D := by
  classical
  have hs : ∀ k l, ∑ s ∈ stepSet L k, (g l s + g s l) ≤ ρ ^ 2 := fun k l =>
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun s _ _ =>
      add_nonneg (hg _ _) (hg _ _)).trans (hsum l)
  have h1 : ∀ k, ∃ K : Finset (Slot L) → Matrix (Bits L × E) (Bits L × E) ℂ, k < 6 →
      Amplitudes (R := Unit) (stepSet L k) ρ (fun Φ _ => K Φ) (fun _ => H.U k)
        fun _ => layerOp k := by
    intro k
    by_cases hk : k < 6
    · obtain ⟨K, hK⟩ := amplitudes_pairs (q := fun s => stepOf s = k) (ls := slots L)
        isLabelling_wirePauli slots_nodup (stepSet_nonempty hk.le) (H.period k hk) hρ0 hρ1 (hs k)
      exact ⟨K, fun _ => hK⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose K hK using h1
  obtain ⟨K', hK'⟩ := amplitudes_pairs (q := fun s => stepOf s = 6) (ls := slots L)
    isLabelling_slotData slots_nodup (stepSet_nonempty le_rfl) H.period_data hρ0 hρ1 (hs 6)
  exact ⟨⟨H.U, H.D, K, K', hK, hK'⟩, rfl, rfl⟩

end PairHamiltonian

/-- **A translation-invariant local memory for the toric code with direct interactions of all pairs
of locations.** The machine and the bound are those of `hamiltonian_memory`. In each of the seven
noise periods of a round, qubits and one environment `E` of any finite dimension evolve with
`1 ⊗ HB t + ∑ s s', H s s' t`. The term `H s s' t` acts on the qubits of the locations `s` and `s'`
of this period and on the environment, and has norm at most `g s s'`. The norms of all terms at one
location have a sum of at most `exp(-2A)`, `A ≥ 578`, where a period has the length `1`. -/
theorem pair_memory [NeZero L] (hL : 5000 ≤ L) :
    ∃ (B : Type) (_ : Fintype B) (M : InvariantMachine 2 B) (ℓ : ℕ),
      Fintype.card B ≤ 2 ^ (2 * Nat.log 2 L ^ 2) ∧ ℓ ≤ L ∧
      ∀ (T : ℕ) (A : ℝ), 578 ≤ A → ∀ g : Slot L → Slot L → ℝ, (∀ s s', 0 ≤ g s s') →
        (∀ l, ∑ s, (g l s + g s l) ≤ Real.exp (-(2 * A))) →
        ∀ (E : Type) [Fintype E] [DecidableEq E] (H : Fin T → PairHamiltonian L E g),
        ∀ ψ ∈ (toricCode L (le_trans (by norm_num) hL)).toStabCode.codeSpace, star ψ ⬝ᵥ ψ = 1 →
        ∀ e : E → ℂ, star e ⬝ᵥ e = 1 →
          traceDistance (vecMulVec ψ (star ψ))
            (periodState M ℓ (fun t => (H t).U) (fun t => (H t).D) ψ e) ≤
              192 * (T * (L : ℝ) ^ 2 * Real.exp (-(A * (L : ℝ) ^ ((1 : ℝ) / 7) / 8))) := by
  obtain ⟨B, hB, M, ℓ, h1, h2, h3⟩ := period_memory hL
  refine ⟨B, hB, M, ℓ, h1, h2, fun T A hA g hg hsum E _ _ H ψ hψ hψ1 e he => ?_⟩
  have : Nonempty E := by
    by_contra hno
    rw [not_nonempty_iff] at hno
    simp [dotProduct] at he
  have hρ : Real.exp (-A) ^ 2 = Real.exp (-(2 * A)) := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  choose N hU hD using fun t => (H t).exists_periodNoise hg (Real.exp_nonneg (-A))
    (Real.exp_le_one_iff.2 (by linarith)) (by simpa only [hρ] using hsum)
  have h4 := h3 T A hA E N ψ hψ hψ1 e he
  simpa only [hU, hD] using h4

/-! ### Power laws -/

section Distance

variable [NeZero L]

/-- The distance of the sites of two locations on the torus, in the maximum norm. -/
def siteDist (s s' : Slot L) : ℕ :=
  max (ringDist (siteAt s.anchor 0) (siteAt s'.anchor 0))
    (ringDist (siteAt s.anchor 1) (siteAt s'.anchor 1))

theorem siteDist_comm (s s' : Slot L) : siteDist s s' = siteDist s' s := by
  unfold siteDist
  rw [ringDist_comm (siteAt s.anchor 0), ringDist_comm (siteAt s.anchor 1)]

/-- The number of locations at the distance `r` grows linearly. -/
theorem card_siteDist_le (l : Slot L) (r : ℕ) :
    #{s | siteDist l s = r} ≤ 256 * (r + 1) := by
  classical
  set I : Finset ℤ := Icc (-(r : ℤ)) r with hI
  set J : Finset ℤ := {-(r : ℤ), (r : ℤ)} with hJ
  set Q : Finset ((ℤ × ℤ) × Op × Bool) := (I ×ˢ J ∪ J ×ˢ I) ×ˢ univ with hQ
  have h1 : #{s | siteDist l s = r} ≤ #Q := by
    refine card_le_card_of_injOn (fun s =>
      (((siteAt s.anchor 0 - siteAt l.anchor 0).valMinAbs,
        (siteAt s.anchor 1 - siteAt l.anchor 1).valMinAbs),
        (locOf ((0 : Fin 1), s)).2.2, isFinal s)) ?_ ?_
    · intro s hs
      have h2 : siteDist l s = r := (mem_filter.1 hs).2
      unfold siteDist ringDist at h2
      rw [mem_coe, hQ, mem_product, mem_union, mem_product, mem_product, hI, hJ, mem_Icc, mem_Icc,
        mem_insert, mem_insert, mem_singleton, mem_singleton]
      dsimp only
      exact ⟨by omega, mem_univ _⟩
    · intro a _ b _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨h4, h5⟩, h6, h7⟩ := h
      have e4 := sub_left_injective (ZMod.injective_valMinAbs h4)
      have e5 := sub_left_injective (ZMod.injective_valMinAbs h5)
      refine (Prod.mk.inj (locOf_injective (a₁ := ((0 : Fin 1), a)) (a₂ := ((0 : Fin 1), b))
        (Prod.ext (Prod.ext ?_ (Prod.ext ?_ h6)) h7))).2
      · change (locOf _).1 = (locOf _).1
        rw [round_locOf, round_locOf]
      · change (locOf _).2.1 = (locOf _).2.1
        rw [site_locOf, site_locOf]
        funext i
        fin_cases i
        · exact e4
        · exact e5
  have hIc : #I = 2 * r + 1 := by rw [hI, Int.card_Icc]; omega
  have hJc : #J ≤ 2 := card_le_two
  have h2 : #(I ×ˢ J ∪ J ×ˢ I) ≤ (2 * r + 1) * 2 + 2 * (2 * r + 1) := by
    refine (card_union_le _ _).trans ?_
    rw [card_product, card_product, hIc]
    gcongr
  refine h1.trans ?_
  rw [hQ, card_product, card_univ, Fintype.card_prod, card_op, Fintype.card_bool]
  omega

/-- The sum `∑ r ≥ 0, (r + 1)^(1 - α)`, which is finite for `α > 2`. -/
noncomputable def shellSum (α : ℝ) : ℝ := ∑' r : ℕ, ((r : ℝ) + 1) ^ (1 - α)

theorem summable_shell {α : ℝ} (hα : 2 < α) : Summable fun r : ℕ => ((r : ℝ) + 1) ^ (1 - α) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith : 1 - α < -1))
  simpa only [Nat.cast_add, Nat.cast_one] using h

/-- The total strength of a power law at one location. -/
theorem sum_powerLaw_le {α : ℝ} (hα : 2 < α) (l : Slot L) :
    ∑ s, (1 + (siteDist l s : ℝ)) ^ (-α) ≤ 256 * shellSum α := by
  classical
  rw [← sum_fiberwise_of_maps_to (t := univ.image (siteDist l)) (g := siteDist l)
    fun s _ => mem_image_of_mem _ (mem_univ s)]
  calc _ ≤ ∑ r ∈ univ.image (siteDist l), 256 * ((r : ℝ) + 1) ^ (1 - α) := by
        refine sum_le_sum fun r _ => ?_
        have hr : (0 : ℝ) < (r : ℝ) + 1 := by positivity
        calc _ = ∑ s with siteDist l s = r, ((r : ℝ) + 1) ^ (-α) :=
              sum_congr rfl fun s hs => by rw [(mem_filter.1 hs).2, add_comm]
          _ = #{s | siteDist l s = r} * ((r : ℝ) + 1) ^ (-α) := by
              rw [sum_const, nsmul_eq_mul]
          _ ≤ ((256 * (r + 1) : ℕ) : ℝ) * ((r : ℝ) + 1) ^ (-α) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr.le _)
              exact_mod_cast card_siteDist_le l r
          _ = _ := by
              rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_one]
              push_cast; ring
    _ = 256 * ∑ r ∈ univ.image (siteDist l), ((r : ℝ) + 1) ^ (1 - α) := by rw [mul_sum]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact (summable_shell hα).sum_le_tsum _ fun r _ => Real.rpow_nonneg (by positivity) _

/-- The total strength of all pairs at one location. -/
theorem sum_pair_powerLaw_le {α lam : ℝ} (hα : 2 < α) (hlam : 0 ≤ lam) (l : Slot L) :
    ∑ s, (lam * (1 + (siteDist l s : ℝ)) ^ (-α) + lam * (1 + (siteDist s l : ℝ)) ^ (-α)) ≤
      512 * lam * shellSum α := by
  calc _ = 2 * (lam * ∑ s, (1 + (siteDist l s : ℝ)) ^ (-α)) := by
        rw [mul_sum, mul_sum]
        exact sum_congr rfl fun s _ => by rw [siteDist_comm s l]; ring
    _ ≤ 2 * (lam * (256 * shellSum α)) := by gcongr; exact sum_powerLaw_le hα l
    _ = 512 * lam * shellSum α := by ring

end Distance

/-- **A translation-invariant local memory for the toric code with long-range interactions.** For
every `L ≥ 5000` there is one machine without positions and without a clock, with at most
`2 (log₂ L)²` bits for every site and latency at most `L`, such that the following holds for every
number `T` of rounds, every exponent `α > 2` and every strength `lam` with
`512 lam Z(α) ≤ exp(-2A)`, `A ≥ 578`, where `Z(α) = ∑ r ≥ 0, (r + 1)^(1 - α)` does not depend on
`L`.

In each of the seven noise periods of a round, qubits and one environment `E` of any finite
dimension evolve with `1 ⊗ HB t + ∑ s s', H s s' t`, where `HB t` is arbitrary. The term `H s s' t`
acts on the qubits of two locations `s` and `s'` of this period and on the environment, and has norm
at most `lam (1 + d(s, s'))^(-α)`, where `d` is the distance on the torus. Then the data qubits,
corrected by two copies of the machine, have trace distance at most `192 T L² exp(-A L^(1/7) / 8)`
to the encoded pure state `ψ`, for every initial state `e` of the environment.

The operations between the periods are ideal and instantaneous, and locations of different periods
interact only through the environment. -/
theorem power_law_memory [NeZero L] (hL : 5000 ≤ L) :
    ∃ (B : Type) (_ : Fintype B) (M : InvariantMachine 2 B) (ℓ : ℕ),
      Fintype.card B ≤ 2 ^ (2 * Nat.log 2 L ^ 2) ∧ ℓ ≤ L ∧
      ∀ (T : ℕ) (A : ℝ), 578 ≤ A → ∀ α lam : ℝ, 2 < α → 0 ≤ lam →
        512 * lam * shellSum α ≤ Real.exp (-(2 * A)) →
        ∀ (E : Type) [Fintype E] [DecidableEq E]
          (H : Fin T → PairHamiltonian L E fun s s' => lam * (1 + (siteDist s s' : ℝ)) ^ (-α)),
        ∀ ψ ∈ (toricCode L (le_trans (by norm_num) hL)).toStabCode.codeSpace, star ψ ⬝ᵥ ψ = 1 →
        ∀ e : E → ℂ, star e ⬝ᵥ e = 1 →
          traceDistance (vecMulVec ψ (star ψ))
            (periodState M ℓ (fun t => (H t).U) (fun t => (H t).D) ψ e) ≤
              192 * (T * (L : ℝ) ^ 2 * Real.exp (-(A * (L : ℝ) ^ ((1 : ℝ) / 7) / 8))) := by
  obtain ⟨B, hB, M, ℓ, h1, h2, h3⟩ := pair_memory hL
  refine ⟨B, hB, M, ℓ, h1, h2, fun T A hA α lam hα hlam hle E _ _ H => ?_⟩
  exact h3 T A hA _ (fun s s' => mul_nonneg hlam (Real.rpow_nonneg (by positivity) _))
    (fun l => (sum_pair_powerLaw_le hα hlam l).trans hle) E H
end LocalDecoder.Sweep.Circuit
