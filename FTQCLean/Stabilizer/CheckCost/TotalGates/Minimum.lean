/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TotalGates.Threshold

/-!
# The minimum total work at distance three

Minimize the incidence count itself over all physical lengths.
The extra `3⌊√k⌋+1` in the lower bound is a consequence of
the two-site obstruction. It cannot be inferred just from
the lower bound on the premium at a given length.
-/

open Symp.Checks.TripartiteLatin

namespace StabCode.Work

/-- Absolute minimum number of interactions. The register
length is unconstrained and each interaction costs one. -/
noncomputable def totalWork (k : ℕ) := sInf {G : ℕ | ∃ n, Work n k 3 G}

variable {n k G R e : ℕ}

theorem totalWork_le (h : Work n k 3 G) : totalWork k ≤ G := Nat.sInf_le ⟨_, h⟩

theorem totalWork_spec (k : ℕ) : ∃ n, Work n k 3 (totalWork k) :=
  Nat.sInf_mem (s := {G : ℕ | ∃ n, Work n k 3 G}) ⟨_, _, optimum k⟩

theorem totalWork_mono : Monotone totalWork := by
  intro k l h
  obtain ⟨_, hw⟩ := totalWork_spec l
  exact (hw.mono h le_rfl).totalWork_le

theorem Fits.total (h : Fits k R e) : totalWork k ≤ 3 * k + R + e := by
  obtain ⟨_, hn, hw⟩ := h
  exact hw.totalWork_le.trans (by omega)

theorem totalWork_tight (hk : 65536 ≤ k.sqrt) : totalWork k ≤ tightGates k :=
  (Fits.tight hk).total.trans (by unfold tightGates; omega)

/-- Each optimizing register has at least the length of the
tight circuit. It may attain a better premium at a greater length. -/
theorem totalWork_length (h : Work n k 3 (totalWork k)) (hp : 56 ≤ k.sqrt.sqrt.sqrt) :
    k + (3 * k.sqrt + 1) ≤ n := by
  have hr : 3136 ≤ k.sqrt.sqrt := Nat.le_sqrt.mp hp
  have ht : 9834496 ≤ k.sqrt := Nat.le_sqrt.mp hr
  exact h.tight_length (totalWork_tight (by omega)) hp

theorem totalWork_lower (hp : 56 ≤ k.sqrt.sqrt.sqrt) :
    3 * k + (3 * k.sqrt + 1) + premium k ≤ totalWork k := by
  obtain ⟨_, h⟩ := totalWork_spec k
  have := h.totalWork_length hp
  have := h.lower
  omega

/-- Two-sided integer bounds with matching square-root coefficient
`32/3` and a positive fourth-root correction. -/
theorem totalWork_bounds (hp : 56 ≤ k.sqrt.sqrt.sqrt) :
    9 * k + 32 * k.sqrt + (14 * k.sqrt - 1).sqrt + 1 ≤ 3 * totalWork k + 511 ∧
    3 * totalWork k ≤ 9 * k + 32 * k.sqrt + 12 * k.sqrt.sqrt +
      72 * k.sqrt.sqrt.sqrt + 506 := by
  have hr : 3136 ≤ k.sqrt.sqrt := Nat.le_sqrt.mp hp
  have ht : 9834496 ≤ k.sqrt := Nat.le_sqrt.mp hr
  have hk : 65536 ≤ k.sqrt := by omega
  have := totalWork_lower hp
  have hf := premium_fourth_lower k
  rw [ite_eq_right (by omega : k.sqrt ≠ 0)] at hf
  have := (Fits.economy hk).total
  have := economy_bound hk
  constructor <;> omega

end StabCode.Work
