/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Loader.Risk
import FTQCLean.FT.Surface.Loader.Rate

/-!
# No fixed lookahead suffices for these private loaders

There is no small-noise condition on the later processing.
Distances and lookaheads can vary by bit. For fixed support
probability up to one half the worst-case word TV tends to
one, uniformly over the joint receiver.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader

open SurfaceComputation.Window FrameDem

open Filter

variable {p : ℝ}

theorem word_bound (hp : 0 < p) (hu : p ≤ 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ {k B : ℕ} {m : Fin k → ℕ}
      (D : Receiver m) (b : Fin k → ℕ), (∀ i, b i ≤ B) →
      ∃ x, 1 - (1 - c * p ^ (2 * (B + 2))) ^ k ≤
        statDist (D.law b p x) (Receiver.ideal x) := by
  have u : p ≤ 1 := by linarith
  obtain ⟨c,hc,one,lower⟩ := coefficient hp u
  refine ⟨c,hc,one,?_⟩
  intro k B m D b hb
  obtain ⟨x,h⟩ := D.worst b hp.le hu
  refine ⟨x, le_trans ?_ h⟩
  refine sub_le_sub_left ?_ _
  rw [show (1 - c * p ^ (2 * (B + 2))) ^ k =
      ∏ _ : Fin k, (1 - c * p ^ (2 * (B + 2))) by simp]
  refine prod_le_prod₀ (fun i _ => sub_nonneg.mpr (range hp.le u _ _).2) ?_
  intro i _
  exact sub_le_sub_left ((mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le u
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hb i) _))) hc.le).trans
    (lower (m i) (b i))) _

theorem fixed_failure (hp : 0 < p) (hu : p ≤ 1 / 2) (B : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ k₀, ∀ k ≥ k₀, ∀ (m b : Fin k → ℕ), (∀ i, b i ≤ B) →
      ∀ D : Receiver m, ∃ x,
        IsProbDist (D.law b p x) ∧ 1 - η < statDist (D.law b p x) (Receiver.ideal x) := by
  obtain ⟨c,hc,one,lower⟩ := word_bound hp hu
  have u : p ≤ 1 := by linarith
  have pos := mul_pos hc (pow_pos hp (2 * (B + 2)))
  have a : c * p ^ (2 * (B + 2)) ≤ 1 :=
    (mul_le_of_le_one_left (pow_nonneg hp.le _) one).trans (pow_le_one₀ hp.le u)
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr a) (sub_lt_self 1 pos)
  obtain ⟨k₀,hk⟩ := eventually_atTop.1 (t.eventually (gt_mem_nhds hη))
  refine ⟨k₀, fun k le m b hb D => ?_⟩
  obtain ⟨x,hx⟩ := lower D b hb
  exact ⟨x,D.law_prob b hp.le u x, (sub_lt_sub_left (hk k le) 1).trans_le hx⟩

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader
