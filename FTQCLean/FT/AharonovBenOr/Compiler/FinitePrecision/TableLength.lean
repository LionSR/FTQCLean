/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Growth

/-!
# The table contents fit the polynomial bound

The proof covers every candidate and the fallback empty word.
It requires only a positive offset, including on inputs that
fail the matrix precision contract.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision

noncomputable section

open scoped Matrix.Norms.L2Operator
open SolovayKitaev

variable {d n j k a b c m : ℕ} {Γ : Type}

local notation "N" => Fin d
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
local notation "SU" => Matrix.specialUnitaryGroup (Fin d) ℂ

namespace Data

variable {q : Data Γ d} {x : Input Γ d}

theorem short_trials (hb : 1 ≤ q.b) (hn : 12 * q.b ≤ n)
    (ih : ∀ j < n, Short (q.table x j) (q.limit j)) :
    Short (q.trials n (q.tables x n)) (q.limit n) := by
  let r := n / 2 + 3 * q.b - 1
  have h : Short (cascade (lookup (q.tables x n)) (n / 2) (3 * q.b))
      (3 * q.b * q.limit r) := by
    apply short_cascade
    intro i _ hi
    have hi' : i < n := by omega
    rw [lookup_tables _ _ hi']
    exact (ih i hi').mono (q.limit_mono (by unfold r; omega))
  exact (h.loops q.rev (d - 1)).mono (q.child_limit (by unfold r; omega))

theorem short_table (hb : 1 ≤ q.b) (x : Input Γ d) (n : ℕ) :
    Short (q.table x n) (q.limit n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [table, next]
    split
    · exact q.short_base n
    next hn =>
      have hp := short_trials hb (by omega : 12 * q.b ≤ n) ih
      intro w hw
      obtain ⟨offset, _, rfl⟩ := List.mem_map.mp hw
      exact hp.selection _ _ _ _

theorem every_trial (hb : 1 ≤ q.b) (x : Input Γ d) (hn : 12 * q.b ≤ n) :
    Short (q.trials n (q.tables x n)) (q.limit n) :=
  short_trials hb hn fun i _ => short_table hb x i

theorem short_advance (hb : 1 ≤ q.b) (x : Input Γ d) (y : ℕ → Grid d)
    (n : ℕ) (w : Word Γ) :
    (q.advance x y n w).length ≤ q.limit n + w.length := by
  have hs : Short ((q.table x n).map (· ++ w)) (q.limit n + w.length) := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    rw [List.length_append]
    exact Nat.add_le_add_right (short_table hb x n u hu) _
  exact hs.selection _ _ _ _

end Data

end

end FTQCLean.AharonovBenOr.FinitePrecision
