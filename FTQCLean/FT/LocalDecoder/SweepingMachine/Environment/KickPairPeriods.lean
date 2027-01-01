/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Environment.KickPeriods
import FTQCLean.FT.LocalDecoder.SweepingMachine.Environment.PowerLawMemory
import FTQCLean.FT.Hamiltonian.FaultPaths.ForcedSplit

/-!
# Noise periods with forced kicks and interactions of pairs

In every period, first the terms at the forced slots act (any strength), then one period with
interactions of all pairs of slots of the period (`PairHamiltonian`,
`PeriodEvents.amplitudes_pairs`), which may couple forced and other slots. For the bath of
`WeylDephasing.lean` the first part is the large kicks of the classical field, the second the
Ising unitary and the small kicks.

* `KickPairRound`: the Hamiltonians of a round.
* `KickPairRound.exists_forcedPeriodNoise`: **they give a `ForcedPeriodNoise` with the forced slots
  `F` and the rate `ρ`**, if the pair terms at every slot have a total strength at most `ρ²`.
-/

open Finset Matrix LocalFamilies BathAmplitudes BathFamilies PeriodAmplitudes NonMarkovianModel
  PeriodHamiltonian PeriodEvents
open scoped Kronecker

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant
open Toric.Extraction (Anc Bits Slot Wire dataPauli)
open scoped Matrix.Norms.L2Operator

variable {L : ℕ} {E : Type} [Fintype E] [DecidableEq E]

/-- **The Hamiltonians of a round with forced kicks and interactions of pairs.** -/
structure KickPairRound (L : ℕ) (E : Type) [Fintype E] [DecidableEq E]
    (g : Slot L → Slot L → ℝ) (F : Finset (Slot L)) where
  /-- the environment Hamiltonians of the forced parts -/
  HF : ℕ → ℝ → Matrix E E ℂ
  /-- the terms at the forced slots -/
  hF : Slot L → ℝ → Label → Matrix E E ℂ
  /-- the bounds of the forced terms, of any size -/
  ηF : ℕ → ℝ
  /-- the period with interactions of pairs -/
  P : PairHamiltonian L E g
  periodF : ∀ k < 6, IsPeriod wirePauli (periodPart L k (· ∈ F)) (HF k) hF (ηF k)
  dataF : IsPeriod slotData (periodPart L 6 (· ∈ F)) (HF 6) hF (ηF 6)

namespace KickPairRound

variable {g : Slot L → Slot L → ℝ} {F : Finset (Slot L)} (H : KickPairRound L E g F)

/-- The operator of the period `k < 6`: the forced part, then the pairs. -/
noncomputable def U (k : ℕ) : Matrix (Bits L × E) (Bits L × E) ℂ :=
  timeOrderedExp (hamiltonian wirePauli (periodPart L k (· ∈ F)) (H.HF k) H.hF) 1 * H.P.U k

/-- The operator of the last period. -/
noncomputable def D : Matrix ((Toric.Edge L → F2) × E) ((Toric.Edge L → F2) × E) ℂ :=
  timeOrderedExp (hamiltonian slotData (periodPart L 6 (· ∈ F)) (H.HF 6) H.hF) 1 * H.P.D

variable [NeZero L] [Nonempty E]

/-- The forced part, then a period with interactions of pairs on all slots of the period. -/
theorem forced_pairs_part {X ι : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Fintype ι]
    [DecidableEq ι] {P : Slot L → X → Pauli ι} (hP : IsLabelling P) (k : ℕ) (hk : k ≤ 6)
    {HF : ℝ → Matrix E E ℂ} {hF : Slot L → ℝ → X → Matrix E E ℂ} {ηF : ℝ}
    (hpF : IsPeriod P (periodPart L k (· ∈ F)) HF hF ηF)
    {HB : ℝ → Matrix E E ℂ} {Hp : Slot L → Slot L → ℝ → Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ}
    (hpA : IsPairPeriod (listOp P (fun s => stepOf s = k) (slots L)) (stepSet L k) HB Hp g)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hsum : ∀ l, ∑ s ∈ stepSet L k, (g l s + g s l) ≤ ρ ^ 2) :
    ∃ K : Finset (Slot L) → Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ,
      ForcedAmplitudes (R := Unit) (stepSet L k \ F) (stepSet L k ∩ F) ρ (fun Φ _ => K Φ)
        (fun _ => timeOrderedExp (hamiltonian P (periodPart L k (· ∈ F)) HF hF) 1 *
          timeOrderedExp (pairHamiltonian ι (stepSet L k) HB Hp) 1)
        fun _ => listOp P (fun s => stepOf s = k) (slots L) := by
  have : Nonempty (Slot L) := ⟨.finalIdle (.inl (0, 0))⟩
  obtain ⟨KF, hKF⟩ := amplitudes_hamiltonian (q := fun s => stepOf s = k ∧ s ∈ F)
    (ls := slots L) hP slots_nodup hpF
  obtain ⟨K, hK⟩ := amplitudes_pairs (q := fun s => stepOf s = k) (ls := slots L) hP slots_nodup
    (stepSet_nonempty hk) hpA hρ0 hρ1 hsum
  change Amplitudes (stepSet L k) ρ _ _ _ at hK
  rw [show stepSet L k = (stepSet L k \ F) ∪ (stepSet L k ∩ F) from
    (sdiff_union_inter _ _).symm] at hK
  have h2 := hK.toForced_split (disjoint_sdiff_inter _ _)
  change Amplitudes (periodPart L k (· ∈ F)) ηF _ _ _ at hKF
  rw [KickRound.periodPart_mem] at hKF
  have h3 := (forced_kicks_then hP (qF := fun s => stepOf s = k ∧ s ∈ F)
    (q := fun s => stepOf s = k) (fun s h => h.1)
    (fun s hs => ⟨(mem_filter.1 (mem_inter.1 hs).1).2, (mem_inter.1 hs).2⟩) hKF h2).reindex
    (Equiv.prodPUnit Unit).symm
  rw [← sdiff_union_inter (stepSet L k) F] at h3
  rw [sdiff_union_inter] at h3
  exact ⟨fun Φ => _, h3⟩

/-- **The Hamiltonians of a round give its noise with the forced slots `F` and the rate `ρ`.** -/
theorem exists_forcedPeriodNoise (hg : ∀ s s', 0 ≤ g s s') {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hsum : ∀ l, ∑ s, (g l s + g s l) ≤ ρ ^ 2) :
    ∃ N : ForcedPeriodNoise L E ρ F, N.U = H.U ∧ N.D = H.D := by
  have hs : ∀ k l, ∑ s ∈ stepSet L k, (g l s + g s l) ≤ ρ ^ 2 := fun k l =>
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun s _ _ =>
      add_nonneg (hg _ _) (hg _ _)).trans (hsum l)
  have h1 : ∀ k, ∃ K : Finset (Slot L) → Matrix (Bits L × E) (Bits L × E) ℂ, k < 6 →
      ForcedAmplitudes (R := Unit) (stepSet L k \ F) (stepSet L k ∩ F) ρ (fun Φ _ => K Φ)
        (fun _ => H.U k) fun _ => layerOp k := by
    intro k
    by_cases hk : k < 6
    · obtain ⟨K, hK⟩ := forced_pairs_part isLabelling_wirePauli k hk.le (H.periodF k hk)
        (H.P.period k hk) hρ0 hρ1 (hs k)
      exact ⟨K, fun _ => hK⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose K hK using h1
  obtain ⟨K', hK'⟩ := forced_pairs_part isLabelling_slotData 6 le_rfl H.dataF H.P.period_data hρ0
    hρ1 (hs 6)
  exact ⟨⟨H.U, H.D, K, K', hK, hK'⟩, rfl, rfl⟩

end KickPairRound

end LocalDecoder.Sweep.Circuit
