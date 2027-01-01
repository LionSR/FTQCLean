/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Clocks.CriticalWindow

/-!
# Evaluating the high-width clock conditions

Choose the binary thresholds close to the two-thirds point
for the upper tails and slightly below the center for expansion.
The thresholds need not be optimal. When the test succeeds, the
ordinary interaction price is attained by the full circuit.
-/

open Finset F2.WeightFloor StabCode

namespace PauliReadout

variable {n r w c h d s z T D t u v : ℕ}

/-- Use the descending factorial for binomial coefficients during
kernel reduction too. -/
private def quickSum (r s : ℕ) := ∑ j ∈ range s, Nat.fast_choose r j * (s - j)

private theorem quickSum_eq (r s : ℕ) : quickSum r s = saving r s := by
  rw [saving, Nat.choose_eq_fast_choose]
  rfl

instance : Decidable (TailCap n r w d s z) :=
  decidable_of_iff (3 * s < 2 * d ∧ 2 * (r * w) + quickSum r s ≤
    (3 * n + 1) * s + (2 * d - 3 * s) * z) (by rw [quickSum_eq]; rfl)

instance : Decidable (LoadBound n r w d s z) := by unfold LoadBound; infer_instance

instance {B : ℕ} : Decidable (Broad n r w c B s) :=
  decidable_of_iff (r * c ≤ n ∧ (r - 4) * c + B ≤ w ∧ 6 < 3 * s ∧
    2 * (r * B + 3 * (n - r * c)) + quickSum r s ≤ (3 * (n - r * c) + 1) * s) (by
      rw [quickSum_eq]
      exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩,
        fun h => ⟨h.total, h.single, h.slope, h.union⟩⟩)

instance : Decidable (PeakWindow n r w c D h s t u) := by
  unfold PeakWindow
  infer_instance

instance : Decidable (CriticalWindow n r w c D h s t u v) := by
  unfold CriticalWindow
  infer_instance

/-- Threshold for the number of labels with high binary weight. -/
def tailLevel (d : ℕ) := (2 * d - 1) / 3 - 1

/-- Use the last doubling tick and two full ticks to service
busy sites and correct every sign. -/
def CriticalTest (n r w c T : ℕ) : Prop :=
  let h := Nat.clog 2 c - 1
  let D := T - (h + 3)
  T = D + (h + 1) + 2 ∧ CriticalWindow n r w c D h (r / 2 - 2)
    (tailLevel (D + 1)) (tailLevel (D + 2)) (tailLevel (D + 3))

instance : Decidable (CriticalTest n r w c T) := by unfold CriticalTest; infer_instance

theorem CriticalTest.direct (ht : CriticalTest n r w c T) (hp : PackedWeight n r w) :
    Direct n (n - r) (r * c) (r * (w + (c - 1))) T := by
  exact (ht.2.direct hp).mono le_rfl le_rfl le_rfl ht.1.ge

/-- A finite test of absolute optimality at every width above
the stated one. -/
theorem CriticalTest.fastest {A : ℕ} (ht : CriticalTest n r w c T)
    (hp : PackedWeight n r w) (he : 2 ^ r = 3 * n + 1)
    (hs : T = Nat.clog 2 c - 1 + r)
    (hw : (r - 1) * 2 ^ (Nat.clog 2 c - 1) < w) (ha : r * c ≤ A) :
    leastDepth n (n - r) A = T := by
  have hr := ht.1
  exact (ht.2.fastest hp he (by omega) hw ha).trans hs.symm

end PauliReadout
