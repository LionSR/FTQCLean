/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TripartiteLatin.Budget
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.Saving

/-!
# Saving checks and layers at a controlled premium

All three budgets can be reduced at once. Longer registers are
allowed and need one further control for each padding site.
-/

open StabCode.Work Symp.Checks.TripartiteLatin

namespace PauliReadout

variable {k b ρ e n A t T : ℕ}

theorem Direct.of_latin_batches (p : BatchDesign k b ρ e) (hn : k + (3 * b + 2 * ρ + 1) ≤ n)
    (ha : n - k ≤ A) : Direct n k A (n + 2 * k + e) (3 * b + 2 * ρ + 1) := by
  have hh : Paced.Fits k 0 (3 * b + 2 * ρ + 1) (3 * b + 2 * ρ + 1) 0 e :=
    ⟨_, le_rfl, Paced.of_latin_batches p⟩
  simpa using hh.direct (by omega) hn (by omega : n - k + 0 ≤ A)

theorem Paced.saving (s : Saving k t ρ) :
    Paced (k + (3 * t + 1 - ρ)) k 0 (3 * t + 1 - ρ) 0
      (k + (3 * t + 1 - ρ) + 2 * k + batchPrice k t ρ) := by
  rw [← s.checks]
  exact .of_latin_batches s.design

theorem Direct.saving (s : Saving k t ρ) (hn : k + (3 * t + 1 - ρ) ≤ n) (ha : n - k ≤ A) :
    Direct n k A (n + 2 * k + batchPrice k t ρ) (3 * t + 1 - ρ) := by
  rw [← s.checks] at hn ⊢
  exact .of_latin_batches s.design hn ha

/-- Use the next width and then recover the three checks it costs. -/
theorem Direct.next_width (hk : 262144 ≤ k.sqrt) (hq : 3 * k.sqrt ^ 2 + 4 * k.sqrt ≤ 3 * k)
    (hn : k + (3 * k.sqrt + 1) ≤ n) (ha : n - k ≤ A) :
    Direct n k A (n + 2 * k + batchPrice k (k.sqrt + 1) 3) (3 * k.sqrt + 1) := by
  have h := Direct.saving (Saving.at_next hk hq) (by omega : k + (3 * (k.sqrt + 1) + 1 - 3) ≤ n) ha
  rwa [show 3 * (k.sqrt + 1) + 1 - 3 = 3 * k.sqrt + 1 by omega] at h

/-- Free-length minimization is attained whenever one circuit exists. -/
theorem Direct.free_price (h : Direct n k A (n + 2 * k + e) T) :
    freeExcess k T ≤ e ∧ ∃ m B, Direct m k B (m + 2 * k + freeExcess k T) T := by
  have hg : e ∈ {c | ∃ m B, Direct m k B (m + 2 * k + c) T} := ⟨_, _, h⟩
  exact ⟨Nat.sInf_le hg, Nat.sInf_mem ⟨_, hg⟩⟩

end PauliReadout
