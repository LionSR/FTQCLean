/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.DecisionLimits.Repeated

/-!
# Logical output obstruction at a constant parity deadline

This bound holds on the actual merged-patch circuit with a fixed
independent gate error rate. It is uniform in the distance and
in the length of the suffix. The decoder must return the logical
bit after w rounds. Retaining a statistic and deciding the bit
at the end is outside this class.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

variable {w k : ℕ} {p : ℝ}

noncomputable def expected (m : ℕ) (b y : F2) :=
  mass (Split.parityProj m y *ᵥ basis m b 0)

theorem ideal_bit (m : ℕ) (b y : F2) :
    expected m b y = if b = y then 1 else 0 := by
  obtain ⟨_, h, e⟩ := encoded m b
  rw [expected, e]
  split
  · exact h
  simp [mass]

noncomputable def ideal (m : ℕ) (b y : Bits k) := ∏ i, expected m (b i) (y i)

theorem ideal_word (m : ℕ) (b y : Bits k) : ideal m b y = if b = y then 1 else 0 := by
  unfold ideal
  simp_rw [ideal_bit]
  by_cases e : b = y
  · simp [e]
  obtain ⟨i, h⟩ := not_forall.mp (mt funext e)
  rw [ite_eq_right e]
  exact prod_eq_zero (mem_univ i) (ite_eq_right h)

theorem point {Y : Type} [Fintype Y] {d v : Y → ℝ} (hd : IsProbDist d) (hv : IsProbDist v)
    (x : Y) (hx : v x = 1) :
    1 - d x ≤ statDist d v := by
  classical
  have t := abs_sum_sub_le_statDist (hd.sum_eq_one.trans hv.sum_eq_one.symm) {x}
  rw [sum_singleton, sum_singleton, hx, abs_sub_comm] at t
  exact (le_abs_self _).trans t

theorem one_of (hp : 0 < p) (hu : p ≤ 1 / 2) (D : Decision m T w)
    {z : ℝ} (h : ∑ b, bitLaw D p b b ≤ 2 * z) :
    ∃ b, 1 - z ≤ statDist (bitLaw D p b) (expected m b) := by
  rw [F2.sum_eq] at h
  have c : ∃ b, bitLaw D p b b ≤ z := by
    by_contra! h'
    linarith [h' 0, h' 1]
  obtain ⟨b, hb⟩ := c
  have v : IsProbDist (expected m b) := by
    constructor
    · intro y
      exact mass_nonneg _
    simp [ideal_bit]
  exact ⟨b, (sub_le_sub_left hb _).trans (point (bit_prob D hp hu b) v b
    (by simp [ideal_bit]))⟩

theorem one (hp : 0 < p) (hu : p ≤ 1 / 2) (hw : w ≤ T + 1) (D : Decision m T w) :
    ∃ b, 1 - ceiling p w ≤ statDist (bitLaw D p b) (expected m b) :=
  one_of hp hu D (binary D hp hu hw)

theorem many_of (hp : 0 < p) (hu : p ≤ 1 / 2) {c : ℝ}
    (hc : 0 ≤ c) (upper : ∀ D : Decision m T w, ∑ b, bitLaw D p b b ≤ 2 * c)
    (S : Strategy m T w k) :
    ∃ b, 1 - c ^ k ≤ statDist (repeated p S b) (ideal m b) := by
  obtain ⟨b, hb⟩ := hard hp hu hc upper S
  have v : IsProbDist (ideal m b) := by
    constructor
    · intro y
      rw [ideal_word]
      split <;> norm_num
    simp [ideal_word]
  exact ⟨b, (sub_le_sub_left hb _).trans (point (normalized hp hu S b) v b
    (by simp [ideal_word]))⟩

theorem many (hp : 0 < p) (hu : p ≤ 1 / 2) (hw : w ≤ T + 1)
    (S : Strategy m T w k) :
    ∃ b, 1 - ceiling p w ^ k ≤ statDist (repeated p S b) (ideal m b) :=
  many_of hp hu (gap hp hu w).1.le (fun D => binary D hp hu hw) S

theorem uniform_failure (hp : 0 < p) (hu : p ≤ 1 / 2) (w : ℕ)
    {η : ℝ} (hη : 0 < η) :
    ∃ k₀, ∀ k ≥ k₀, ∀ (m T : ℕ), w ≤ T + 1 → ∀ S : Strategy m T w k,
      ∃ b, 1 - η < statDist (repeated p S b) (ideal m b) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (gap hp hu w).1.le (gap hp hu w).2
  obtain ⟨k₀, hk⟩ := Filter.eventually_atTop.1 (h.eventually (gt_mem_nhds hη))
  refine ⟨k₀, fun k h m T hw S => ?_⟩
  obtain ⟨b, hb⟩ := many hp hu hw S
  exact ⟨b, (sub_lt_sub_left (hk k h) _).trans_le hb⟩

end LatticeSurgery.Seam.Parallel.Merged.Deadline
