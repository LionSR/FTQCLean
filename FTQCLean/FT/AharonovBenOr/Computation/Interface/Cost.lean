/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Interface.Ledger

/-!
# Charge constant changes in space, time, size and both boundary sizes
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel SignedClock RecordChronology

open Entrance

def enlargeBill (P : Polylog) (k : ℕ) : Polylog :=
  ⟨P.factor * (k + 1), P.degree, mul_pos P.pos (by positivity), P.degree_pos⟩

def expandBill (P : Budget) (s t v : ℕ) : Budget :=
  ⟨enlargeBill P.space s, enlargeBill P.time t, enlargeBill P.size v⟩

theorem charge_factors {v i j a b : ℕ} {P : Polylog} {ε : ℝ} (hv : 0 < v) (he : 0 < ε)
    (h : (a : ℝ) ≤ (b * i : ℕ) * P.cost v ε) :
    (↑(a * j) : ℝ) ≤ b * (enlargeBill P (i * j)).cost v ε := by
  have hn : 0 ≤ logSize v ε := by
    have hu : 1 ≤ (v : ℝ) := by exact_mod_cast hv
    refine Real.log_nonneg ((le_div_iff₀ (by positivity)).mpr ?_)
    rw [one_mul]
    exact (min_le_right _ _).trans (by linarith)
  have hc : 0 ≤ P.cost v ε := mul_nonneg P.pos.le (pow_nonneg hn _)
  have hs : P.cost v ε * (i * j) ≤ (enlargeBill P (i * j)).cost v ε := by
    simp only [enlargeBill, Polylog.cost, Nat.cast_mul]
    unfold Polylog.cost at hc
    linarith
  rw [Nat.cast_mul]
  rw [Nat.cast_mul] at h
  calc
    _ ≤ ((b : ℝ) * i * P.cost v ε) * j := mul_le_mul_of_nonneg_right h (by positivity)
    _ = b * (P.cost v ε * (i * j)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

theorem charge_target {v j a b : ℕ} {P : Polylog} {ε : ℝ} (hv : 0 < v) (he : 0 < ε)
    (h : (a : ℝ) ≤ b * P.cost v ε) :
    (↑(a * j) : ℝ) ≤ b * (enlargeBill P j).cost v ε := by
  simpa only [one_mul] using charge_factors (j := j) (i := 1) (b := b) (P := P)
    (a := a) hv he (by simpa only [mul_one] using h)

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
