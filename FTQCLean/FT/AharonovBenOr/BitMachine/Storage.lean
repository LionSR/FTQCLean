/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BitMachine.Magnitude
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Resource

/-!
# Polynomial bit bounds for the dynamic tables and final words
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : ℕ}

theorem record_mono (h : n ≤ m) (h' : i ≤ j) : recordBound n i ≤ recordBound m j :=
  Nat.succ_le_succ (Nat.mul_le_mul h (Nat.add_le_add_right (Nat.mul_le_mul_left _ h') _))

variable {q : Data (Fin m) d}

def historyBound (q : Data (Fin m) d) (k : ℕ) :=
  recordBound k (recordBound q.count (recordBound (q.limit k) m))

theorem table_size (hb : 1 ≤ q.b) (x : Input (Fin m) d) (h : n ≤ k) :
    (table m (q.table x n)).length ≤ recordBound q.count (recordBound (q.limit k) m) :=
  (table_bound (Data.short_table hb x n)).trans
    (record_mono (q.table_count x n) (record_mono (q.limit_mono h) le_rfl))

theorem history_size (hb : 1 ≤ q.b) (x : Input (Fin m) d) (h : n ≤ k) :
    (history m (q.tables x n)).length ≤ historyBound q k := by
  refine (lists_bound (n := recordBound q.count (recordBound (q.limit k) m)) ?_).trans
    (record_mono (le_trans (q.tables_length x n).le h) le_rfl)
  intro l hl
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hl
  have hi' : i < n := hi.trans_eq (q.tables_length x n)
  have he := q.lookup_tables x hi'
  rw [lookup, List.getElem?_eq_getElem hi, Option.getD_some] at he
  rw [he]
  exact table_size hb x (hi'.le.trans h)

theorem output_size (hb : 1 ≤ q.b) (x : Input (Fin m) d) (y : ℕ → Grid d) (h : n ≤ k) :
    (word m (q.compile x y n)).length ≤ recordBound (q.size k) m :=
  (word_bound _).trans
    (record_mono ((Data.short_output hb x y n).trans (q.size_mono h)) le_rfl)

theorem Bound.limit {a k : α → ℕ} (hk : Bound a k) (q : Data (Fin m) d) :
    Bound a fun x => q.limit (k x) :=
  (Bound.const _ q.baseline).mul (hk.succ.pow (3 * q.fan))

theorem Bound.history {a k : α → ℕ} (hk : Bound a k) (q : Data (Fin m) d) :
    Bound a fun x => historyBound q (k x) :=
  hk.record ((Bound.const _ q.count).record ((hk.limit q).record (Bound.const _ m)))

theorem Bound.output {a k : α → ℕ} (hk : Bound a k) (q : Data (Fin m) d) :
    Bound a fun x => recordBound (q.size (k x)) m :=
  (hk.succ.mul (hk.limit q)).record (Bound.const _ m)

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
