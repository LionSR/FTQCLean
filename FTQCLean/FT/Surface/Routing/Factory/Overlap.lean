/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Register.Thresholds.Timed

/-!
# Exact concurrency of live recursive T factories

The lifetime of a root starts at the first raw injection and stops
at the delivery boundary. Consecutive launches are one register
step apart. The preparation lead time must be included separately
when reserving wires for the complete production pipeline.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

namespace SpaceTime

open Relay (RowIndex PortIndex Seeds)

variable {K r n k : ℕ}

/-- The number of banks needed by jobs launched at stride s,
including a job that runs for a nonintegral number of strides. -/
def banks (d s : ℕ) := (d - 1) / s + 1

theorem banks_le {d s : ℕ} (hd : 0 < d) (hs : 0 < s) (m : ℕ) :
    banks d s ≤ m ↔ d ≤ m * s := by
  rw [banks, ← Nat.lt_iff_add_one_le, Nat.div_lt_iff_lt_mul hs]
  omega

theorem separate {t a b d s base : ℕ} (hd : 0 < d) (hs : 0 < s)
    (ha : base + a * s ≤ t ∧ t < base + a * s + d)
    (hb : base + b * s ≤ t ∧ t < base + b * s + d)
    (e : a % banks d s = b % banks d s) : a = b := by
  have h := (banks_le hd hs (banks d s)).mp le_rfl
  have l : a < b + banks d s :=
    Nat.lt_of_mul_lt_mul_right (show a * s < (b + banks d s) * s by
      rw [Nat.add_mul]; omega)
  have g : b < a + banks d s :=
    Nat.lt_of_mul_lt_mul_right (show b * s < (a + banks d s) * s by
      rw [Nat.add_mul]; omega)
  exact Nat.ModEq.eq_of_abs_lt e (by rw [abs_lt]; constructor <;> omega)

def overlap (K r : ℕ) := banks (duration K r) (span (K + 1))

theorem positive (K r : ℕ) : 0 < duration K r := by unfold duration; omega

theorem overlap_bound (K r : ℕ) : overlap K r ≤ 1 + 2 * K + 1146 * r := by
  apply (banks_le (positive K r) (nonempty _) _).mpr
  have h := growth_bound K
  have l : 6 ≤ span (K + 1) := by unfold span scan; omega
  rw [duration, roundTime, Nat.add_mul, Nat.add_mul, one_mul,
    Nat.mul_comm 1146 r, Nat.mul_assoc r]
  omega

def alive (K r k t : ℕ) : Finset (Fin (8 * k)) :=
  univ.filter fun j => launch K j ≤ t ∧ t < launch K j + duration K r

theorem root_bank {t : ℕ} {i j : Fin (8 * k)} (hi : i ∈ alive K r k t)
    (hj : j ∈ alive K r k t) (e : i.val % overlap K r = j.val % overlap K r) : i = j := by
  apply Fin.ext
  simp only [alive, mem_filter, mem_univ, true_and, launch, Nat.succ_mul] at hi hj
  exact separate (base := startupTime K + span (K + 1)) (t := t)
    (positive K r) (nonempty _) (by omega) (by omega) e

theorem concurrency (K r k t : ℕ) : #(alive K r k t) ≤ min (8 * k) (overlap K r) := by
  refine le_min (by simpa using card_le_univ (alive K r k t)) ?_
  let f : Fin (8 * k) → Fin (overlap K r) :=
    fun i => ⟨i.val % overlap K r, Nat.mod_lt _ (Nat.succ_pos _)⟩
  have h : Set.InjOn f ↑(alive K r k t) :=
    fun _ hi _ hj eq => root_bank hi hj (congrArg Fin.val eq)
  rw [← card_image_of_injOn h]
  simpa using card_le_univ ((alive K r k t).image f)


/-- The maximum is attained at the launch of the last job in the
first full bank, or the last launch if there are fewer jobs. -/
theorem attained (K r k : ℕ) :
    ∃ t, #(alive K r k t) = min (8 * k) (overlap K r) := by
  let m := min (8 * k) (overlap K r)
  let t := launch K (m - 1)
  refine ⟨t, le_antisymm (concurrency ..) ?_⟩
  let f := Fin.castLEEmb (show m ≤ 8 * k from min_le_left ..)
  have h : univ.map f ⊆ alive K r k t := by
    intro j hj
    obtain ⟨i, _, rfl⟩ := mem_map.mp hj
    have a : i.val ≤ m - 1 := by omega
    have b : m - 1 < overlap K r := by
      have p : 0 < overlap K r := Nat.succ_pos _
      have l : m ≤ overlap K r := min_le_right ..
      omega
    have g : (m - 1) * span (K + 1) < duration K r := by
      have d := (banks_le (positive K r) (nonempty (K + 1)) (m - 1)).not.mp (not_le.mpr b)
      exact lt_of_not_ge d
    rw [alive, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    change launch K i.val ≤ launch K (m - 1) ∧
      launch K (m - 1) < launch K i.val + duration K r
    simp only [launch, Nat.succ_mul]
    have := Nat.mul_le_mul_right (span (K + 1)) a
    omega
  simpa [m] using card_le_card h

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
