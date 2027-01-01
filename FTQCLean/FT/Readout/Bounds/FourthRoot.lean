/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.FourthRoot.Rates
import FTQCLean.FT.Readout.PairedLatin.Frontier

/-!
# Fourth-root prices for direct syndrome readout

The converse even permits free correction of all ordering
signs. The finite upper bound uses an ordinary direct schedule.
The results are for ideal gates and unrestricted connectivity.
-/

open Filter Asymptotics Real StabCode.Work Symp.Checks.PairedLatin

namespace PauliReadout

variable {n k A G T : ℕ}

/-- A relaxed schedule still pays for every incidence of a basis. -/
theorem Relaxed.payload_bound (h : Relaxed n k A G T) : n + 2 * k + premium k ≤ G := by
  obtain ⟨S, M, _, _, _, _, hm, hk, hd, _, _, hg, _⟩ := h.basis
  exact StabCode.Work.lower ⟨S, M, hm, hd, hk, hg⟩

/-- Finite obstruction in terms of the gate count, without
auxiliary choices of a code, a peak or an excess parameter. -/
theorem Relaxed.fourth_lower (h : Relaxed n k A G T) :
    3 * (n + 2 * k) + 23 * k.sqrt + ((14 * k.sqrt - 1).sqrt + if k.sqrt = 0 then 0 else 1) ≤
      3 * G + 514 := by
  have := h.payload_bound
  have := premium_fourth_lower k
  omega

/-- For deadlines permitting the paired clock, the least gate
excess over all lengths and control budgets has the same
positive second-order term as the unconstrained minimum. -/
theorem freeExcess_fourth {T : ℕ → ℕ} (ht : ∀ᶠ k in atTop, ticks k ≤ T k) :
    (fun k => (freeExcess k (T k) : ℝ) - 23 / 3 * √(k : ℝ)) =Θ[atTop]
      (fun k => √√(k : ℝ)) :=
  correction_theta (f := fun k => freeExcess k (T k)) (ht.mono fun _ hk => freeExcess_paired hk)

/-- The same order holds at prescribed lengths with enough
room to run the paired design, even if they grow very quickly. -/
theorem deadlineGates_fourth {n A T : ℕ → ℕ}
    (h : ∀ᶠ k in atTop, k + room k ≤ n k ∧ n k - k ≤ A k ∧ ticks k ≤ T k) :
    (fun k => ((deadlineGates (n k) k (A k) (T k) - (n k + 2 * k) : ℕ) : ℝ) -
      23 / 3 * √(k : ℝ)) =Θ[atTop] (fun k => √√(k : ℝ)) := by
  apply correction_theta (f := fun k => deadlineGates (n k) k (A k) (T k) - (n k + 2 * k))
  filter_upwards [h] with k ⟨hn, ha, ht⟩
  obtain ⟨hl, hg, hu, _⟩ := paired_prices hn ha ht
  exact ⟨by omega, by omega⟩

end PauliReadout
