/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Relay.Network

/-!
# Capacity for simultaneous live-frame tests

Each level has 45 children and three panels of 21,774 instruction
ports. Each raw leaf has one terminal row per growth stage. Counting
the resulting origins before sampling is polynomial in the source
size and polylogarithmic per source instruction.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Relay

open Logical Bell

open Sweep.Latency (steps)
open Sweep.Latency.Concurrent (group supplyCost supplyCost_nonneg)
open Sweep.Latency.Concurrent.Live (q rate small)
open Sweep.Latency (steps_le)
open Sweep.Latency.Concurrent (ticks_le)

namespace Tree

theorem seeds_count (r : ℕ) : Fintype.card (Seeds r) = 45 ^ r := by
  induction r with
  | zero => exact Fintype.card_unit
  | succ r ih =>
    change Fintype.card (Retry × QRM15Point × Seeds r) = _
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, QRM15.card, ih, pow_succ]
    ring

theorem ports_count (r : ℕ) :
    Fintype.card (Ports r) + 21774 ≤ 21774 * 45 ^ r := by
  induction r with
  | zero =>
    change Fintype.card Empty + _ ≤ _
    rw [Fintype.card_eq_zero]
    norm_num
  | succ r ih =>
    change Fintype.card (Retry × (Addr ⊕ QRM15Point × Ports r)) + _ ≤ _
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum, addr_card, Fintype.card_prod,
      QRM15.card, pow_succ, ← mul_assoc]
    omega

end Tree

variable {K r n k N : ℕ} {T : ℝ}

theorem index_eq :
    Fintype.card (Index K r n k) =
      steps n (Timing.ticks K r) k + 8 * k * (Fintype.card (Tree.Ports r) + K * 45 ^ r) := by
  simp only [Index, Ledger.Index, PortIndex, Seeds, RowIndex, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Tree.seeds_count]
  ring

theorem time_rows (hd : ((K + 2 : ℕ) : ℝ) ≤ T) (hr : (3 : ℝ) ^ r ≤ T)
    (hs : Sweep.steps n k ≤ N) :
    (steps n (Timing.ticks K r) k : ℝ) ≤ 1148 * T * N := by
  have h := (steps_le n (Timing.ticks K r) k).trans (Nat.mul_le_mul_left _ hs)
  have h' := Nat.cast_le (α := ℝ) |>.mpr h
  rw [Nat.cast_mul] at h'
  exact h'.trans (mul_le_mul_of_nonneg_right (ticks_le hd hr) (by positivity))

theorem index_size (hd : ((K + 2 : ℕ) : ℝ) ≤ T) (hr : (3 : ℝ) ^ r ≤ T)
    (hs : Sweep.steps n k ≤ N) :
    (Fintype.card (Index K r n k) : ℝ) ≤
      1148 * T * N + ((8 * k : ℕ) : ℝ) * (21775 * T ^ 5) := by
  rw [index_eq, Nat.cast_add, Nat.cast_mul]
  refine add_le_add (time_rows hd hr hs) (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have ht : 1 ≤ T := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)).trans hr
  have hk : (K : ℝ) ≤ T := (Nat.cast_le.mpr (by omega : K ≤ K + 2)).trans hd
  have h45 : (45 : ℝ) ^ r ≤ T ^ 4 := by
    calc
      _ ≤ ((3 : ℝ) ^ 4) ^ r := by gcongr; norm_num
      _ = ((3 : ℝ) ^ r) ^ 4 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ T ^ 4 := by gcongr
  have h := (Nat.le_add_right ..).trans (Tree.ports_count r)
  have ha : (Fintype.card (Tree.Ports r) : ℝ) ≤ 21774 * (45 : ℝ) ^ r := by exact_mod_cast h
  push_cast
  calc
    _ ≤ 21774 * T ^ 4 + T * T ^ 4 :=
      add_le_add (ha.trans (by gcongr)) (by gcongr)
    _ ≤ 21775 * T ^ 5 := by linarith [pow_le_pow_right₀ ht (by decide : 4 ≤ 5)]

theorem work_le (n k : ℕ) : 8 * k ≤ Sweep.steps n k :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem index_cap (hd : ((K + 2 : ℕ) : ℝ) ≤ T) (hr : (3 : ℝ) ^ r ≤ T)
    (hs : Sweep.steps n k ≤ N) :
    (Fintype.card (Index K r n k) : ℝ) ≤ 190023 * T ^ 8 * N := by
  have ht : 1 ≤ T := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)).trans hr
  have hk := Nat.cast_le (α := ℝ) |>.mpr ((work_le n k).trans hs)
  have h1 : T ≤ T ^ 8 := le_self_pow₀ ht (by decide)
  have h5 := pow_le_pow_right₀ ht (by decide : 5 ≤ 8)
  calc
    _ ≤ _ := index_size hd hr hs
    _ ≤ 1148 * T ^ 8 * N + (N : ℝ) * (21775 * T ^ 8) := by gcongr
    _ ≤ _ := by linarith [show 0 ≤ T ^ 8 * N by positivity]

theorem checks_eq :
    checks K r n k = 8 * k +
      Fintype.card (PortIndex K r n k) * (1 + 4 * Fintype.card (Index K r n k)) ^ 2 := by
  simp only [checks, Ledger.Choice, Origin, Fintype.card_prod, Fintype.card_option,
    Fintype.card_bool, Index]
  ring

theorem checks_le {M : ℕ} (hM : 1 ≤ M) (hs : Fintype.card (Index K r n k) ≤ M) :
    checks K r n k ≤ 64 * M ^ 3 := by
  have hp : Fintype.card (PortIndex K r n k) ≤ M := by
    refine le_trans ?_ hs
    exact Fintype.card_le_of_injective (Sum.inl : PortIndex K r n k → Index K r n k)
      Sum.inl_injective
  have hk : 8 * k ≤ M := by
    have hs' : 8 * k ≤ steps n (Timing.ticks K r) k :=
      Nat.le_mul_of_pos_left _ (Nat.add_pos_left (by decide) _)
    rw [index_eq] at hs
    omega
  rw [checks_eq]
  have hb : 1 + 4 * Fintype.card (Index K r n k) ≤ 5 * M := by omega
  calc
    _ ≤ M + M * (5 * M) ^ 2 := Nat.add_le_add hk (Nat.mul_le_mul hp (Nat.pow_le_pow_left hb _))
    _ ≤ M ^ 3 + M * (5 * M) ^ 2 := by gcongr; exact Nat.le_self_pow (by decide) _
    _ = 26 * M ^ 3 := by ring
    _ ≤ 64 * M ^ 3 := by gcongr; norm_num

end LatticeSurgery.Seam.Parallel.Register.Factory.Relay
