/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.Network

/-!
# Counting source pairs including the fresh patches

Each ordinary port has eleven extra possible origins for the
purposes of the proof. The resulting factor is at most twelve
for the port and twelve for each of its two incoming patches.
This counts every source even when feed-forward chooses the inputs.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

open Sweep.Latency.Concurrent (supplyCost supplyCost_nonneg)
open Sweep.Latency.Concurrent.Live (q small)
open Route (Channel)

/-- Keep the large closed power symbolic during type checking.
Use `rate_eq` for the explicit preparation and extraction rates. -/
@[irreducible] noncomputable def rate : ℝ :=
  Initialization.physical (Sweep.Latency.Concurrent.Live.rate / 2)

theorem rate_eq : rate = Initialization.physical (Sweep.Latency.Concurrent.Live.rate / 2) := by
  unfold rate
  rfl

theorem rate_pos : 0 < rate := by
  rw [rate_eq]
  have h := Sweep.Latency.Concurrent.Live.rate_pos
  generalize Sweep.Latency.Concurrent.Live.rate = p at h ⊢
  exact Initialization.physical_pos (half_pos h)

theorem effective_le : Sweep.Latency.Concurrent.Live.rate ≤ 1 := by
  unfold Sweep.Latency.Concurrent.Live.rate q
  norm_num

theorem channel_size (A : Type) [Fintype A] :
    Fintype.card (Channel A) = 12 * Fintype.card A := by
  simp only [Channel, Extra, Fintype.card_prod, Fintype.card_option, Fintype.card_sum,
    Fintype.card_bool, Fintype.card_fin, Kind.count]
  ring

theorem choices (K : ℕ) (A B : Type) [Fintype A] [Fintype B] :
    Fintype.card (Relay.Ledger.Choice K (Channel A) B) ≤
      1728 * Fintype.card (Relay.Ledger.Choice K A B) := by
  simp only [Relay.Ledger.Choice, Bell.Origin, Relay.Ledger.Index, Fintype.card_prod,
    Fintype.card_option, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin, Kind.count]
  rw [show 6 + (3 + 2) + 1 = (12 : ℕ) from rfl, Nat.mul_comm (Fintype.card A) 12]
  let a := Fintype.card A
  let m := Fintype.card B * K
  have h : (12 * a + m) * (2 * 2) + 1 ≤ 12 * ((a + m) * (2 * 2) + 1) := by omega
  calc
    _ ≤ 12 * a * (12 * ((a + m) * (2 * 2) + 1) * (12 * ((a + m) * (2 * 2) + 1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul h h)
    _ = 1728 * (a * (((a + m) * (2 * 2) + 1) * ((a + m) * (2 * 2) + 1))) := by ring

noncomputable def budget (K r n k : ℕ) := 1728 * Relay.budget K r n k

open Relay (PortIndex Seeds)

theorem charged (K r n k : ℕ) :
    Fintype.card (Relay.Ledger.Choice K (Channel (PortIndex K r n k)) (Seeds r k)) *
      cost q (K + 2) + ((8 * k : ℕ) : ℝ) * supplyCost q K r ≤ budget K r n k := by
  have h := Nat.cast_le (α := ℝ) |>.mpr (choices K (PortIndex K r n k) (Seeds r k))
  rw [Nat.cast_mul, Nat.cast_ofNat] at h
  have hq : 0 ≤ q := by unfold q; positivity
  have h₁ := Relay.Tree.cost_nonneg K
  have h₂ := supplyCost_nonneg K r hq small
  rw [budget, Relay.budget, Relay.checks, Nat.cast_add,
    add_comm (((8 * k : ℕ) : ℝ)), ← mul_assoc, mul_add (1728 : ℝ), add_mul]
  exact add_le_add (mul_le_mul h (le_add_of_nonneg_right h₂) h₁ (by positivity))
    (mul_le_mul (le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 1728))
      (le_add_of_nonneg_left h₁) h₂ (by positivity))

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
