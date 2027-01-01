/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Recovery.ErrorPrices

/-!
# Quantum recovery for a specified law of fault patterns

A lower bound on the price of the law holds for every quantum
decoder. A family of discarded patterns hitting all conflicts
gives a recovery with a half-diamond guarantee. This works for
dependent locations as well as independent trials.
-/

open Finset Matrix Pauli KrausFamily IndependentNoise Capacity

namespace StabCode

variable {ι κ B : Type} [Fintype ι] [DecidableEq ι] [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype κ] {S : StabCode ι} {t d c : ℕ} {U : Finset κ → Pauli ι}
  {V : Encoder S.codeSpace B} {D : KrausFamily (ι → F2) B}
  {μ : Finset κ → ℝ} {a b : ℝ}

/-- Recovered channel for a distribution of Pauli faults. -/
noncomputable def lawChannel (V : Encoder S.codeSpace B) (U : Finset κ → Pauli ι)
    (μ : Finset κ → ℝ) (D : KrausFamily (ι → F2) B) : KrausFamily B B :=
  D.comp (mixture μ fun X => toMatrix (U X) * V.toMatrix)

omit [Nonempty B] in
theorem lawChannel_isTP (V : Encoder S.codeSpace B) (U : Finset κ → Pauli ι) (hD : D.IsTP)
    (hn : ∀ X, 0 ≤ μ X) (hs : ∑ X, μ X = 1) : (lawChannel V U μ D).IsTP :=
  hD.comp (isTP_mixture (U := fun X => toMatrix (U X) * V.toMatrix)
    hn hs fun X => error_isometry V (U X))

/-- Infimum over arbitrary trace-preserving quantum decoders,
which may depend on the noise law. -/
noncomputable def lawOptimum (V : Encoder S.codeSpace B) (U : Finset κ → Pauli ι)
    (loss : KrausFamily B B → ℝ) (μ : Finset κ → ℝ) : ℝ :=
  sInf {r | ∃ D : KrausFamily (ι → F2) B, D.IsTP ∧ loss (lawChannel V U μ D) = r}

omit [Nonempty B] in
theorem lawOptimum_bounds (V : Encoder S.codeSpace B) (U : Finset κ → Pauli ι)
    (loss : KrausFamily B B → ℝ)
    (hl : ∀ L : KrausFamily B B, L.IsTP → 1 - entFidelity L.map ≤ loss L)
    (hu : ∀ L : KrausFamily B B, L.IsTP → loss L ≤ diamondNorm (LinearMap.id - L.map) / 2)
    (hn : ∀ X, 0 ≤ μ X) (hs : ∑ X, μ X = 1) (ha : Forces V U μ a)
    (hD : D.IsTP) (hb : diamondNorm (LinearMap.id - (lawChannel V U μ D).map) / 2 ≤ b) :
    a ≤ lawOptimum V U loss μ ∧ lawOptimum V U loss μ ≤ b := by
  let A := {r | ∃ D : KrausFamily (ι → F2) B, D.IsTP ∧ loss (lawChannel V U μ D) = r}
  have hm : loss (lawChannel V U μ D) ∈ A := ⟨D, hD, rfl⟩
  have he : a ∈ lowerBounds A := by
    rintro r ⟨D', hD', rfl⟩
    exact (ha D' hD').trans (hl _ (lawChannel_isTP V U hD' hn hs))
  exact ⟨le_csInf ⟨_, hm⟩ he, (csInf_le ⟨_, he⟩ hm).trans
    ((hu _ (lawChannel_isTP V U hD hn hs)).trans hb)⟩

theorem forces_of_prices (hd : S.DistGE d) (ht : t < d) (V : Encoder S.codeSpace B)
    (hn : ∀ X, 0 ≤ μ X) (hs : ∑ X, μ X = 1)
    (h : ∀ w, S.ErrorPrices t w → a ≤ ∑ X, μ X * w (U X)) :
    Forces V U μ a := by
  intro D hD
  rw [entFidelity_comp_mixture hn, ← hs, ← sum_sub_distrib]
  refine (h _ (errorPrices hd ht V hD)).trans (sum_le_sum fun X _ => ?_)
  rw [← mul_one_sub]
  refine mul_le_mul_of_nonneg_left ?_ (hn X)
  unfold errorPrice
  split
  · exact sub_nonneg.mpr (hD.score_le_one (error_isometry V (U X)))
  · exact le_rfl

end StabCode
