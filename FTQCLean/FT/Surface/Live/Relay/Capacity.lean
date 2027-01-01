/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Relay.Size

/-!
# Uniform parameter choice and cardinality of the physical ledger

The cubic comparison count changes the logarithmic constant.
Counting the actual reservations separately gives the same upper
bound as for the earlier register-only Bell construction. The bound
includes every factory hold, growth terminal and unused alternative.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Relay

open Logical Bell

open Sweep.Latency (steps)
open Sweep.Latency.Concurrent (group supplyCost supplyCost_nonneg)
open Sweep.Latency.Concurrent.Live (q rate small)
open Sweep.Latency.Concurrent.Live (distance_le)

theorem parameters :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (n k : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 →
      let N := max 1 (Sweep.steps n k)
      let t := 1 + Real.log (N / ε)
      ∃ K r : ℕ, ((K + 2 : ℕ) : ℝ) ≤ L * t ∧ (3 : ℝ) ^ r ≤ L * t ∧ budget K r n k ≤ ε := by
  have hq : 0 ≤ q := by unfold q; positivity
  obtain ⟨a, b, h⟩ := Register.choose (cR := 21774) (by norm_num) (by norm_num) hq small
  let A := 64 * (|a| + |b| + 1)
  have ha : 1 ≤ A := by unfold A; linarith [abs_nonneg a, abs_nonneg b]
  obtain ⟨L, hL, fit⟩ := Sweep.Latency.capacity A ha
  refine ⟨L, hL, ?_⟩
  intro n k ε hε he N t
  obtain ⟨M, hm, hl, cap⟩ := fit N ε (le_max_left ..) hε he
  have high : 1 ≤ 64 * M ^ 3 := Nat.mul_pos (by decide) (Nat.pow_pos hm)
  obtain ⟨d, r, hd, hd', hr', hall⟩ := h _ ε high hε he
  obtain ⟨K, rfl⟩ : ∃ K, d = K + 2 := ⟨d - 2, by omega⟩
  have hdM := hd'.trans (distance_le hm hε he)
  have hrM := hr'.trans (distance_le hm hε he)
  refine ⟨K, r, hdM.trans hl, hrM.trans hl, hall _ (checks_le hm ?_)⟩
  have hs := index_cap hdM hrM (show Sweep.steps n k ≤ N from le_max_right ..)
  exact (Nat.cast_le (α := ℝ)).mp (hs.trans cap)

section Volume

variable {K r n k : ℕ}

theorem tree_eq :
    Fintype.card (Layout.Tree 24 K r) =
      Fintype.card (Tree.Ports r) * Fintype.card (Layout.Instruction (K + 1)) +
        Fintype.card (Tree.Seeds r) * Fintype.card (Layout.SourceAddr 24 K) := by
  induction r with
  | zero =>
    change Fintype.card (Layout.SourceAddr 24 K) =
      Fintype.card Empty * _ + Fintype.card Unit * _
    rw [show Fintype.card Empty = 0 from Fintype.card_eq_zero, Fintype.card_unit,
      zero_mul, one_mul, zero_add]
  | succ r ih =>
    change Fintype.card (Retry × ((Addr × Layout.Instruction (K + 1)) ⊕
        QRM15Point × Layout.Tree 24 K r)) =
      Fintype.card (Retry × (Addr ⊕ QRM15Point × Tree.Ports r)) * _ +
        Fintype.card (Retry × QRM15Point × Tree.Seeds r) * _
    simp only [Fintype.card_sum, Fintype.card_prod, ih]
    ring

abbrev Core (K r n k : ℕ) := Ledger.Base K (PortIndex K r n k) (Seeds r k)
abbrev Pulses (K r n k : ℕ) := Endpoint (Index K r n k) (K + 1)

theorem core_le :
    Fintype.card (Core K r n k) ≤
      21 * Fintype.card (Sweep.Latency.Concurrent.Locations K r n k) := by
  have hp := (Ledger.Port.table (K + 1)).volume
  have hl := (Ledger.Growth.table K).volume
  rw [Fintype.card_prod, Memory.Extraction.beat_count] at hp hl
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod]
  refine le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ hp) (Nat.mul_le_mul_left _ hl)) ?_
  simp only [Sweep.Latency.Concurrent.Locations, PortIndex, Seeds, RowIndex, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin, tree_eq]
  exact le_of_eq (by ring)

theorem patch_count (K : ℕ) :
    Fintype.card (Patches (K + 1)) ≤ 4 * (K + 2) ^ 2 := by
  rw [Fintype.card_sum, card_surfaceQubit]
  nlinarith [Nat.zero_le K]

variable {N : ℕ} {T : ℝ}

theorem terminal_size (hd : ((K + 2 : ℕ) : ℝ) ≤ T) (hr : (3 : ℝ) ^ r ≤ T)
    (hs : Sweep.steps n k ≤ N) :
    (Fintype.card (Pulses K r n k) : ℝ) ≤
      11 * (1148 * 124 * N * T ^ 4 + 190023 * ((8 * k : ℕ) : ℝ) * T ^ 8) := by
  have ht : 1 ≤ T := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)).trans hr
  have hi := index_size hd hr hs
  have hp : (Fintype.card (Patches (K + 1)) : ℝ) ≤ 4 * T ^ 2 := by
    refine (Nat.cast_le.mpr (patch_count K)).trans ?_
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    gcongr
  rw [Fintype.card_prod, pulse_count, Fintype.card_prod, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_mul, mul_comm _ (11 : ℝ)]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul hi hp (by positivity)
    (by positivity)).trans ?_) (by norm_num)
  rw [add_mul]
  apply add_le_add
  · calc
      _ = 1148 * 4 * N * T ^ 3 := by ring
      _ ≤ _ := by gcongr <;> norm_num
  · calc
      _ = 87100 * ((8 * k : ℕ) : ℝ) * T ^ 7 := by ring
      _ ≤ _ := by gcongr <;> norm_num

theorem volume (hd : ((K + 2 : ℕ) : ℝ) ≤ T) (hr : (3 : ℝ) ^ r ≤ T)
    (hs : Sweep.steps n k ≤ N) :
    (Fintype.card (Location K r n k) : ℝ) ≤
      32 * (1148 * 124 * N * T ^ 4 + 190023 * ((8 * k : ℕ) : ℝ) * T ^ 8) := by
  have hc := Nat.cast_le (α := ℝ) |>.mpr (core_le (K := K) (r := r) (n := n) (k := k))
  rw [Nat.cast_mul, Nat.cast_ofNat] at hc
  have h := hc.trans (mul_le_mul_of_nonneg_left
    (Sweep.Latency.Concurrent.volume hd hr hs) (by norm_num))
  change (Fintype.card (Core K r n k ⊕ Pulses K r n k) : ℝ) ≤ _
  rw [Fintype.card_sum, Nat.cast_add]
  linarith [terminal_size hd hr hs]

end Volume

end LatticeSurgery.Seam.Parallel.Register.Factory.Relay
