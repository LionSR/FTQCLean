/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Register.Parallel.Memory

/-!
# Eight matching layers for one syndrome basis

Each nonzero entry of a binary check matrix gives one data-controlled CNOT.
A fixed injection at each end labels the edge by one row port and one column
port. Equal labels form a matching. The injections depend only on the matrix.
The same construction applies to both patch check matrices.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction

/-- Bounds from a pair of open surface patches, separately in each basis. -/
structure Scan (P C : Type) [Fintype P] [Fintype C] where
  check : Matrix C P F2
  row : check.RowWeightLe 4
  col : check.ColWeightLe 2

abbrev Color := Fin 4 × Fin 2

def order : List Color :=
  (List.finRange 4).flatMap fun a => (List.finRange 2).map fun b => (a, b)

theorem order_perm : order.Perm (Finset.univ : Finset Color).toList := by
  apply List.perm_of_nodup_nodup_toFinset_eq
  · decide
  · exact nodup_toList _
  · ext ⟨i, j⟩
    simp [order]

namespace Scan

variable {P C : Type} [Fintype P] [Fintype C]

variable (S : Scan P C)

noncomputable def rowPort (c : C) : {q // S.check c q ≠ 0} ↪ Fin 4 :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_subtype, Fintype.card_fin]
    exact S.row c))

noncomputable def colPort (q : P) : {c // S.check c q ≠ 0} ↪ Fin 2 :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_subtype, Fintype.card_fin]
    exact S.col q))

abbrev Edge := {e : C × P // S.check e.1 e.2 ≠ 0}

noncomputable def color (b : S.Edge) : Color :=
  (S.rowPort b.val.1 ⟨b.val.2, b.property⟩, S.colPort b.val.2 ⟨b.val.1, b.property⟩)

theorem unique_edge {a b : S.Edge} (same : S.color a = S.color b)
    (hit : a.val.1 = b.val.1 ∨ a.val.2 = b.val.2) : a = b := by
  rcases a with ⟨⟨c, q⟩, h⟩
  rcases b with ⟨⟨d, r⟩, k⟩
  change c = d ∨ q = r at hit
  apply Subtype.ext
  rcases hit with rfl|rfl
  · exact Prod.ext rfl (congrArg Subtype.val ((S.rowPort c).injective
      (congrArg Prod.fst same)))
  · exact Prod.ext (congrArg Subtype.val ((S.colPort q).injective
      (congrArg Prod.snd same))) rfl

noncomputable def mask (t : Color) : Matrix C P F2 :=
  Matrix.of fun c q =>
    if h : S.check c q ≠ 0 then
      if S.color ⟨(c, q), h⟩ = t then S.check c q else 0
    else 0

theorem mask_zero (t : Color) {c : C} {q : P} (h : S.check c q = 0) :
    S.mask t c q = 0 := by
  simp [mask, h]

theorem mask_edge (t : Color) {c : C} {q : P} (h : S.mask t c q ≠ 0) :
    ∃ e : S.check c q ≠ 0, S.color ⟨(c, q), e⟩ = t := by
  have e : S.check c q ≠ 0 := fun k => h (S.mask_zero t k)
  exact ⟨e, by simpa [mask, e] using h⟩

theorem mask_one (b : S.Edge) : S.mask (S.color b) b.val.1 b.val.2 = 1 := by
  have h := (F2.eq_zero_or_eq_one _).resolve_left b.property
  simp [mask, h]

theorem row_unique {t : Color} {c : C} {q r : P}
    (h : S.mask t c q ≠ 0) (k : S.mask t c r ≠ 0) : q = r := by
  obtain ⟨a, ha⟩ := S.mask_edge t h
  obtain ⟨b, hb⟩ := S.mask_edge t k
  exact congrArg (fun e : S.Edge => e.val.2) (S.unique_edge (ha.trans hb.symm) (.inl rfl))

theorem col_unique {t : Color} {c d : C} {q : P}
    (h : S.mask t c q ≠ 0) (k : S.mask t d q ≠ 0) : c = d := by
  obtain ⟨a, ha⟩ := S.mask_edge t h
  obtain ⟨b, hb⟩ := S.mask_edge t k
  exact congrArg (fun e : S.Edge => e.val.1) (S.unique_edge (ha.trans hb.symm) (.inr rfl))

noncomputable def partialCheck (ts : List Color) : Matrix C P F2 := (ts.map S.mask).sum

theorem partial_nil : S.partialCheck [] = 0 := rfl

theorem partial_cons (t : Color) (ts : List Color) :
    S.partialCheck (t :: ts) = S.mask t + S.partialCheck ts := by
  simp [partialCheck]

theorem partial_zero (ts : List Color) {c : C} {q : P} (h : S.check c q = 0) :
    S.partialCheck ts c q = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [partial_cons, Matrix.add_apply, S.mask_zero t h, ih, zero_add]

theorem partial_all : S.partialCheck order = S.check := by
  rw [partialCheck, (order_perm.map _).sum_eq, Finset.sum_map_toList]
  ext c q
  by_cases h : S.check c q = 0
  · simp [Matrix.sum_apply, S.mask_zero _ h, h]
  · simp [Matrix.sum_apply, mask, h]

end Scan

end LatticeSurgery.Seam.Parallel.Memory.Extraction
