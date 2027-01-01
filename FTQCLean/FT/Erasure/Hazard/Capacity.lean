/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Capacity.ReadCapacity
import FTQCLean.FT.Erasure.Hazard.Coupling

/-!
# Quantum capacity of overlapping loss triggers

For unions of independent loss footprints, sublinear maximum footprint
size is sufficient on the coding side. The pairing for the unrestricted
converse can come from the local product condition or from an explicit
construction. Both apply to nonstationary sequences of arrays.
-/

open Finset Filter PatternLoss
open scoped Topology

namespace HazardLoss

section

variable {ι β : Type*} [DecidableEq ι] [DecidableEq β]

/-- Each atom reads just its incident triggers. -/
theorem reads (H : β → Finset ι) {B : ℕ} (hB : 1 ≤ B) (h : ∀ j, (H j).card ≤ B) :
    PatternLoss.Reads (lost H) H (fun _ => B) :=
  PatternLoss.Reads.uniform hB h fun j i hi A => by rw [lost_insert, mem_union]; simp [hi]

end

variable {β : ℕ → Type} [∀ n, Fintype (β n)] [∀ n, DecidableEq (β n)]
  (H : ∀ n, β n → Finset (Fin n)) {p : ∀ n, β n → ℝ}
  {B : ℕ → ℕ} {ρ : ℝ}

/-- **Capacity of a paired sequence of loss unions.** A trigger can
affect a growing number of sites, provided its size is o(n). -/
theorem capacity_of_paired (hp : ∀ n j, 0 ≤ p n j) (hp' : ∀ n j, p n j ≤ 1)
    (hsize : ∀ᶠ n in atTop, 1 ≤ B n ∧ ∀ j, (H n j).card ≤ B n)
    (hB : Tendsto (fun n : ℕ => (B n : ℝ) / n) atTop (𝓝 0))
    (hρ : Tendsto (fun n : ℕ => (∑ i, rate (H n) (p n) i) / n) atTop (𝓝 ρ))
    (hq : ∀ᶠ n in atTop, Nonempty (ErasurePairing (lost (H n)) (faultWeight (p n)))) :
    IsGreatest {R : ℝ | Achievable (fun n => lost (H n)) (fun n => faultWeight (p n)) R}
      (1 - 2 * ρ) := by
  refine capacity_of_reads hp hp' (b := fun n _ => B n) (H := H)
    (hsize.mono fun n h => reads (H n) h.1 h.2) ?_ ?_ hq
  · refine hB.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
    field_simp
  exact hρ.congr' (Eventually.of_forall fun n => by rw [fraction, expected_card])

/-- The local product criterion handles arbitrary footprint geometry
and inhomogeneous probabilities. -/
theorem capacity_of_admissible (ha : ∀ n, Admissible (H n) (p n))
    (hsize : ∀ᶠ n in atTop, 1 ≤ B n ∧ ∀ j, (H n j).card ≤ B n)
    (hB : Tendsto (fun n : ℕ => (B n : ℝ) / n) atTop (𝓝 0))
    (hρ : Tendsto (fun n : ℕ => (∑ i, rate (H n) (p n) i) / n) atTop (𝓝 ρ)) :
    IsGreatest {R : ℝ | Achievable (fun n => lost (H n)) (fun n => faultWeight (p n)) R}
      (1 - 2 * ρ) :=
  capacity_of_paired H (fun n => (ha n).nonneg) (fun n => (ha n).le_one)
    hsize hB hρ (Eventually.of_forall fun n => (ha n).paired)

end HazardLoss
