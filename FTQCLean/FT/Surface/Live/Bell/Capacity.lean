/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Bell.Ledger

/-!
# Distance, waiting time and occurrence count

A cubic increase in the number of tests is sufficient. We choose
parameters for that count and estimate the actual circuit volume
separately.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Sweep.Latency.Concurrent.Live

open Register.Factory.Relay (RowIndex)

/-!
## Charging all possible origins before conditioning

For S rows the two input origins give at most S(1 + 4S)² tests.
Cubic growth of the number of tests costs only a constant factor in
the logarithm used to choose distance and distillation depth.
-/

section Capacity

open LatticeSurgery.Seam.Parallel.Bell
open LatticeSurgery.Seam.Parallel.Memory.Extraction (Stamp DeviceDraw)
open LatticeSurgery.Seam.Parallel.Register.Logical
open SurfaceUniversal PatchRegister

variable {K r n k : ℕ} {Ω : Type}

theorem checks_eq :
    checks K r n k =
      let S := steps n (Timing.ticks K r) k
      S + S * (1 + 4 * S) ^ 2 := by
  simp only [checks, Choice, Origin, RowIndex, Fintype.card_prod, Fintype.card_option,
    Fintype.card_fin, Fintype.card_bool]
  ring

theorem checks_le {M : ℕ} (hM : 1 ≤ M)
    (hs : steps n (Timing.ticks K r) k ≤ M) : checks K r n k ≤ 64 * M ^ 3 := by
  rw [checks_eq]
  let S := steps n (Timing.ticks K r) k
  have hb : 1 + 4 * S ≤ 5 * M := by unfold S; omega
  calc
    _ ≤ M + M * (5 * M) ^ 2 := Nat.add_le_add hs (Nat.mul_le_mul hs (Nat.pow_le_pow_left hb _))
    _ ≤ M ^ 3 + M * (5 * M) ^ 2 := by gcongr; exact Nat.le_self_pow (by decide) _
    _ = 26 * M ^ 3 := by ring
    _ ≤ 64 * M ^ 3 := by gcongr; norm_num

theorem log_checks {M : ℕ} {ε : ℝ} (hM : 1 ≤ M) (hε : 0 < ε) (he : ε ≤ 1) :
    1 + Real.log (((64 * M ^ 3 : ℕ) : ℝ) / ε) ≤ 64 * (1 + Real.log (M / ε)) := by
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hp : (0 : ℝ) < M := zero_lt_one.trans_le hm
  have ha := Real.log_nonneg hm
  have hb := Real.log_nonpos hε.le he
  have hc := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 64)
  push_cast
  rw [Real.log_div (by positivity) hε.ne', Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_div hp.ne' hε.ne']
  push_cast
  linarith

theorem distance_le {a b ε : ℝ} {M : ℕ} (hM : 1 ≤ M) (hε : 0 < ε) (he : ε ≤ 1) :
    a * Real.log (((64 * M ^ 3 : ℕ) : ℝ) / ε) + b ≤
      (64 * (|a| + |b| + 1)) * (1 + Real.log (M / ε)) := by
  let x := Real.log (((64 * M ^ 3 : ℕ) : ℝ) / ε)
  have high : 1 ≤ 64 * M ^ 3 := Nat.mul_pos (by decide) (Nat.pow_pos hM)
  have hx : 0 ≤ x := Real.log_nonneg ((one_le_div hε).mpr (he.trans (by exact_mod_cast high)))
  calc
    a * x + b ≤ (|a| + |b| + 1) * (1 + x) := by
      linarith [mul_le_mul_of_nonneg_right (le_abs_self a) hx, le_abs_self b,
        abs_nonneg a, mul_nonneg (abs_nonneg b) hx]
    _ ≤ (|a| + |b| + 1) * (64 * (1 + Real.log (M / ε))) :=
      mul_le_mul_of_nonneg_left (log_checks hM hε he) (by positivity)
    _ = _ := by ring

end Capacity

/-!
## Choosing the distance before the adaptive run

Use the existing constructive choice at a cubic number of tests. A
single capacity estimate pays for every waiting row, delivery and
pair of possible input origins, without adding a factor to the actual
size of the quantum circuit.
-/

section Parameters

open LatticeSurgery.Seam.Parallel.Bell
open LatticeSurgery.Seam.Parallel.Memory.Extraction (Stamp DeviceDraw)
open LatticeSurgery.Seam.Parallel.Register.Logical
open SurfaceUniversal PatchRegister

variable {K r n k : ℕ} {Ω : Type}

theorem parameters :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (n k : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 →
      let N := max 1 (Sweep.steps n k)
      let t := 1 + Real.log (N / ε)
      ∃ K r : ℕ, ((K + 2 : ℕ) : ℝ) ≤ L * t ∧ (3 : ℝ) ^ r ≤ L * t ∧ budget K r n k ≤ ε := by
  have hq : 0 ≤ q := by unfold q; positivity
  obtain ⟨a, b, h⟩ := Register.choose (cR := 21774) (by norm_num) (by norm_num) hq small
  let A := 64 * (|a| + |b| + 1)
  have ha : 1 ≤ A := by unfold A; linarith [abs_nonneg a, abs_nonneg b]
  obtain ⟨L, hL, fit⟩ := Latency.capacity A ha
  refine ⟨L, hL, ?_⟩
  intro n k ε hε he N t
  obtain ⟨M, hm, hl, cap⟩ := fit N ε (le_max_left ..) hε he
  have high : 1 ≤ 64 * M ^ 3 := Nat.mul_pos (by decide) (Nat.pow_pos hm)
  obtain ⟨d, r, hd, hd', hr', hall⟩ := h _ ε high hε he
  obtain ⟨K, rfl⟩ : ∃ K, d = K + 2 := ⟨d - 2, by omega⟩
  have hdM := hd'.trans (distance_le hm hε he)
  have hrM := hr'.trans (distance_le hm hε he)
  refine ⟨K, r, hdM.trans hl, hrM.trans hl, hall _ (checks_le hm ?_)⟩
  have hlog := Real.log_nonneg ((one_le_div hε).mpr
    (he.trans (show (1 : ℝ) ≤ M by exact_mod_cast hm)))
  have hs := factorySize_le (one_le_mul_of_one_le_of_one_le ha (le_add_of_nonneg_right hlog))
    hdM hrM
  refine (steps_le ..).trans ?_
  refine (Nat.mul_le_mul (Nat.succ_le_succ (ticks_fit K r)) (show Sweep.steps n k ≤ N from
    le_max_right ..)).trans ?_
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_right hs (by positivity)).trans cap

end Parameters

/-!
## Counting the physical occurrences

The eleven new slots are reserved per patch coordinate and register
row, including unrealized rows. The polynomial number of comparisons
in the proof is not a physical replication of the register.
-/

section Volume

open LatticeSurgery.Seam.Parallel.Bell
open LatticeSurgery.Seam.Parallel.Memory.Extraction (Stamp DeviceDraw)
open LatticeSurgery.Seam.Parallel.Register.Logical
open SurfaceUniversal PatchRegister

variable {K r n k : ℕ} {Ω : Type}

theorem terminal_count : Fintype.card (Terminal K r n k) =
    Fintype.card (RowIndex K r n k × Patches (K + 1)) * 11 := by
  unfold Terminal Endpoint
  rw [Fintype.card_prod, pulse_count]

theorem count :
    Fintype.card (Location K r n k) ≤ 32 * Fintype.card (Locations K r n k) := by
  let map : (RowIndex K r n k × Patches (K + 1)) → Locations K r n k :=
    fun p => dataPort p.1 (memAt 0 p.2)
  have hi : Function.Injective map := by
    rintro ⟨i, q⟩ ⟨j, p⟩ h
    have h' : (i, memAt 0 q) = (j, memAt 0 p) := Sum.inl.inj h
    exact Prod.ext (Prod.mk.inj h').1 ((memAt 0).injective (Prod.mk.inj h').2)
  have t := Fintype.card_le_of_injective _ hi
  have b := (Syndrome.table K r n k).volume
  rw [Fintype.card_prod, Memory.Extraction.beat_count] at b
  unfold Location
  rw [Fintype.card_sum, terminal_count]
  unfold Syndrome.Location
  omega

theorem volume {N : ℕ} {T : ℝ} (hd : ((K + 2 : ℕ) : ℝ) ≤ T)
    (hr : (3 : ℝ) ^ r ≤ T) (hs : Sweep.steps n k ≤ N) :
    (Fintype.card (Location K r n k) : ℝ) ≤
      32 * (1148 * 124 * N * T ^ 4 + 190023 * ((8 * k : ℕ) : ℝ) * T ^ 8) := by
  refine (Nat.cast_le (α := ℝ) |>.mpr count).trans ?_
  rw [Nat.cast_mul, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (Concurrent.volume hd hr hs) (by norm_num)

end Volume

end LatticeSurgery.Seam.Parallel.Register.Factory.Sweep.Latency.Concurrent.Live
