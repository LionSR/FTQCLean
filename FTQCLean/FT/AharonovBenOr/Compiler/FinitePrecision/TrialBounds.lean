/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.WordBounds

/-!
# Commutator tables have fixed cardinal bounds

The number of operands and the number of refinement levels
per commutator are constants once the gate family is chosen.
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

theorem loops_length (rev : Γ → Γ) (m : ℕ) (l : Table Γ) :
    (loops rev m l).length = (l.length * l.length) ^ m := by
  rw [loops, powers_length, cross_length]

theorem Short.loops {l : Table Γ} (h : Short l a) (rev : Γ → Γ) (m : ℕ) :
    Short (loops rev m l) (m * (4 * a)) := by
  apply Short.powers_bound
  intro w hw
  obtain ⟨u, hu, huv⟩ := List.mem_flatMap.mp hw
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp huv
  have ha := h u hu
  have hb := h v hv
  simp only [loopWord, List.length_append, invert, List.length_map, List.length_reverse]
  omega

theorem cascade_length {t : ℕ → Table Γ} (h : ∀ i, j ≤ i → i < j + a → (t i).length ≤ k) :
    (cascade t j a).length ≤ k ^ a := by
  induction a with
  | zero => simp [cascade]
  | succ a ih =>
    rw [cascade, chain, cross_length, pow_succ']
    exact Nat.mul_le_mul (h (j + a) (by omega) (by omega)) (ih fun i hj hi => h i hj (by omega))

theorem short_cascade {t : ℕ → Table Γ} (h : ∀ i, j ≤ i → i < j + a → Short (t i) k) :
    Short (cascade t j a) (a * k) := by
  induction a with
  | zero => simp [cascade, Short]
  | succ a ih =>
    rw [cascade, Nat.succ_mul, Nat.add_comm (a * k)]
    exact (h (j + a) (by omega) (by omega)).chain (ih fun i hj hi => h i hj (by omega))

namespace Data

variable (q : Data Γ d) (x : Input Γ d)

def count := max q.base.length q.keys.length

def trialsCount := (q.count ^ (3 * q.b) * q.count ^ (3 * q.b)) ^ (d - 1)

theorem table_count (n : ℕ) : (q.table x n).length ≤ q.count := by
  rw [table, next]
  split
  · exact le_max_left _ _
  rw [retain, List.length_map]
  exact le_max_right _ _

theorem trials_count (hn : 12 * q.b ≤ n) :
    (q.trials n (q.tables x n)).length ≤ q.trialsCount := by
  rw [trials, loops_length, trialsCount]
  have h : (cascade (lookup (q.tables x n)) (n / 2) (3 * q.b)).length ≤ q.count ^ (3 * q.b) := by
    apply cascade_length
    intro i _ hi
    rw [lookup_tables _ _ (by omega : i < n)]
    exact table_count _ _ _
  exact Nat.pow_le_pow_left (Nat.mul_le_mul h h) _

end Data

end

end FTQCLean.AharonovBenOr.FinitePrecision
