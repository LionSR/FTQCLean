/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.Attempt.Witness

/-!
# Uniform parameters and physical size with stabilizer preparations

The extra comparison origins enlarge the required accuracy by a
constant factor. A preparation at width d takes O(d⁴) locations,
including the repeated scans and the folded phase layer for Y.
The bound charges all preparations even on unused alternatives.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

open Relay (Packet PortIndex RowIndex Roots)
open Relay (Seeds)
open Route (origins history comparison)

theorem parameters :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (n k : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 →
      let N := max 1 (Sweep.steps n k)
      let t := 1 + Real.log (N / ε)
      ∃ K r : ℕ, ((K + 2 : ℕ) : ℝ) ≤ L * t ∧ (3 : ℝ) ^ r ≤ L * t ∧ budget K r n k ≤ ε := by
  obtain ⟨L, hL, h⟩ := Relay.parameters
  have ha : 0 ≤ Real.log 1728 := Real.log_nonneg (by norm_num)
  refine ⟨L * (1 + Real.log 1728), one_le_mul_of_one_le_of_one_le hL (by linarith), ?_⟩
  intro n k ε hε he N t
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from le_max_left ..)
  have hn : (1 : ℝ) ≤ N / ε := (one_le_div hε).mpr (he.trans hN)
  obtain ⟨K, r, hd, hr, cap⟩ := h n k (ε / 1728) (by positivity) (by linarith)
  have e : L * (1 + Real.log (N / (ε / 1728))) ≤ L * (1 + Real.log 1728) * t := by
    rw [show (N : ℝ) / (ε / 1728) = N / ε * 1728 by ring,
      Real.log_mul (by linarith) (by norm_num), mul_assoc L (1 + _)]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    unfold t
    linarith [mul_nonneg ha (Real.log_nonneg hn)]
  exact ⟨K, r, hd.trans e, hr.trans e, by unfold budget; linarith⟩

theorem job_count (K : ℕ) (A B : Type) [Fintype A] [Fintype B] :
    Fintype.card (Job K A B) ≤ 15 * Fintype.card (Relay.Ledger.Index K A B) := by
  simp only [Job, Aim, Extra, Relay.Ledger.Index, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, Kind.count]
  nlinarith [Nat.zero_le (Fintype.card B * K)]

theorem extra_size (K : ℕ) (A B : Type) [Fintype A] [Fintype B] :
    Fintype.card (Event K A B) ≤
      11475 * (K + 2) ^ 4 * Fintype.card (Relay.Ledger.Index K A B) := by
  have e := Lots.volume (@Job.circuit K A B) Job.capacity
  exact e.trans ((Nat.mul_le_mul_right _ (job_count K A B)).trans_eq (by ring))

variable {K r n k : ℕ}

theorem split :
    Fintype.card (Location K r n k) = Fintype.card (Scanned.Location K r n k) +
      Fintype.card (Event K (PortIndex K r n k) (Seeds r k)) := by
  let : Fintype (PortIndex K r n k) := inferInstance
  let : Fintype (Seeds r k) := inferInstance
  exact Fintype.card_sum

theorem volume {N : ℕ} {T : ℝ} (hd : ((K + 2 : ℕ) : ℝ) ≤ T) (hr : (3 : ℝ) ^ r ≤ T)
    (hs : Sweep.steps n k ≤ N) :
    (Fintype.card (Location K r n k) : ℝ) ≤
      32 * (1148 * 124 * N * T ^ 4 + 190023 * ((8 * k : ℕ) : ℝ) * T ^ 8) +
      11475 * T ^ 4 * (1148 * T * N + ((8 * k : ℕ) : ℝ) * (21775 * T ^ 5)) := by
  rw [split, Nat.cast_add]
  refine add_le_add (Scanned.volume hd hr hs) ?_
  have e := Nat.cast_le (α := ℝ) |>.mpr (extra_size K (PortIndex K r n k) (Seeds r k))
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at e
  refine e.trans (mul_le_mul ?_ (Relay.index_size hd hr hs) (by positivity) (by positivity))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd _) (by norm_num)

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
