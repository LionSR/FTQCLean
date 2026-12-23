/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Search

/-!
# Indexing the previously computed tables

A call to the recursive step reads only entries that the
forward iteration already stored.
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision

variable {d n j k a b c m : ℕ} {Γ : Type}

namespace Data

theorem table_append (q : Data Γ d) (x : Input Γ d) (n : ℕ) :
    q.tables x (n + 1) = q.tables x n ++ [q.table x n] := by
  rw [tables]
  rfl

theorem tables_length (q : Data Γ d) (x : Input Γ d) (n : ℕ) :
    (q.tables x n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [table_append, List.length_append, ih, List.length_singleton]

theorem lookup_tables (q : Data Γ d) (x : Input Γ d) (hi : j < n) :
    lookup (q.tables x n) j = q.table x j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [table_append]
    have hl := q.tables_length x n
    by_cases hj : j < n
    · unfold lookup
      rw [List.getElem?_append_left (by omega)]
      exact ih hj
    have he : j = n := by omega
    subst j
    unfold lookup
    rw [List.getElem?_append_right (by omega), hl, Nat.sub_self]
    rfl

end Data

end FTQCLean.AharonovBenOr.FinitePrecision
