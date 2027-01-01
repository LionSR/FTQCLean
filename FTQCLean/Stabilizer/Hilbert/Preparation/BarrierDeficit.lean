/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Preparation.SyndromeDeficit
import FTQCLean.Stabilizer.Hilbert.Preparation.BarrierBand

/-!
# A square-root bound on the deficit below a logical barrier

With mean energy `E`, one logical pair surviving through height `b`
implies `b+1 ≤ 2E + 2√(sδtwE) + δ⌊s/2⌋`. This interpolates between
bounded mean and a fixed fraction of the barrier. The number of sites
and the amount of workspace do not enter.
-/

open Matrix Pauli Finset

namespace StabCode

variable {ι η κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]
    [Fintype κ] [DecidableEq κ] {S : StabCode ι} {G : κ → Pauli ι} {w δ s t a b : ℕ} {g : ℝ}
    {U : Matrix (ι ⊕ η → F2) (ι ⊕ η → F2) ℂ}

/-- The shortfall below the first excluded energy level. -/
theorem IsGeneratedBy.barrier_deficit (hG : S.IsGeneratedBy G)
    (hw : ∀ j, (G j).weight ≤ w) (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ)
    (hk : QCode.VolumeGap ι η F2 s t (2 ^ S.barrierQubits G b) g)
    (h : QCode.Spread U s t)
    (ha : 2 * a + δ * (s / 2) ≤ b) (x : ι ⊕ η → F2) (z : κ → F2) :
    DeficitBound (syndromeMass (fun j => GenPauli.inl (G j)) (QCode.prepared U x))
      (fun y => (hammingDist z y : ℝ))
        (↑(s * δ) * ↑(t * w) / g) ↑(s * δ) (a + 1 : ℝ) := by
  apply hG.syndrome_deficit hw hδ h
    (hG.protects_energyWindow hδ (Subset.refl (energyWindow z a)) ha)
    hk x z isUnitXOS_card
  intro y hy
  exact mem_energyWindow.2 (Nat.le_of_lt_succ (by exact_mod_cast hy))

/-- **Energy barrier at arbitrary width.** The spread appears through
a geometric mean in the fluctuation term. -/
theorem IsGeneratedBy.barrier_le_energy_sqrt (hG : S.IsGeneratedBy G)
    (hw : ∀ j, (G j).weight ≤ w) (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ)
    (hk : 0 < S.barrierQubits G b) (h : QCode.Spread U s t)
    (x : ι ⊕ η → F2) (z : κ → F2) :
    let E := checkEnergy (fun j => GenPauli.inl (G j)) (QCode.prepared U x) z
    (b : ℝ) + 1 ≤ 2 * E + 2 * Real.sqrt (↑(s * δ) * ↑(t * w) * E) + ↑(δ * (s / 2)) := by
  intro E
  by_cases hc : δ * (s / 2) ≤ b
  · let a := (b - δ * (s / 2)) / 2
    have hv : QCode.VolumeGap ι η F2 s t (2 ^ S.barrierQubits G b) (↑(0 : ℕ) + 1) := by
      apply QCode.VolumeGap.ball
      rw [hammingBallCard_zero]
      exact Nat.le_self_pow hk.ne' _
    have hd := hG.barrier_deficit hw hδ hv h (by unfold a; omega :
      2 * a + δ * (s / 2) ≤ b) x z
    simp only [Nat.cast_zero, zero_add, div_one] at hd
    have hB := hG.withWorkspace (η := η)
    have he : (a : ℝ) + 1 ≤ E + Real.sqrt (↑(s * δ) * ↑(t * w) * E) :=
      hd.le_mean_add_sqrt (by rw [sum_syndromeMass hB.isHermitian hB.commute,
        QCode.norm_prepared h.unitary, one_pow])
    have hn : b + 1 ≤ 2 * (a + 1) + δ * (s / 2) := by unfold a; omega
    have hr : (b : ℝ) + 1 ≤ 2 * ((a : ℝ) + 1) + ↑(δ * (s / 2)) := by exact_mod_cast hn
    linarith
  · have hn : b + 1 ≤ δ * (s / 2) := by omega
    have hr : (b : ℝ) + 1 ≤ ↑(δ * (s / 2)) := by exact_mod_cast hn
    have he : 0 ≤ E := checkEnergy_nonneg _ _ _
    exact hr.trans (le_add_of_nonneg_left (by positivity))

end StabCode
