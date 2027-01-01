/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.FowlerCircuit.Repeated.Tables

/-!
# The rates of the kinds of lines of the circuit with repeated measurements

The matching graph for the circuit of `1009.3686`, Fig. 1, has seven kinds of lines
(`LineKinds.lean`). This file bounds the rate of every line by a number that depends only on its
kind (`repeatedRate_le`). The bounds depend on numbers `g, i, f, s, q` that bound the failure
probabilities of the operations (`OpRates.IsBounded`). At the open boundaries the rates are at most
twice as large.

## Main definitions

* `OpRates.IsBounded`: bounds for the failure probabilities.
* `repeatedRates b g i f s q`: the bounds for the rates of the lines by their kinds.

## Main statements

* `repeatedRate_le`: **the rate of every line**.
-/

open Finset

namespace FowlerCircuit

variable {m T : ℕ} {b : CheckBasis} {e : OpRates} {S : Finset (RepeatedReport b m T)}

/-- The numbers `g, i, f, s, q` bound the failure probabilities: `g` for a gate, `i` for a waiting
qubit, `f` for a final measurement and for a preparation, `s` for the measurement and the
preparation of an ancilla together, and `q` for a wrong report. -/
structure OpRates.IsBounded (e : OpRates) (g i f s q : ℝ) : Prop where
  /-- The gates. -/
  gate_le : e.gate ≤ g
  /-- The waiting qubits. -/
  idle_le : e.idle ≤ i
  /-- The final measurements. -/
  final_le : e.project + e.misread ≤ f
  /-- The preparations. -/
  prep_le : e.prep ≤ f
  /-- An ancilla in the first and last round. -/
  time_le : e.project + e.misread + e.prep ≤ s
  /-- The wrong reports. -/
  misread_le : e.misread ≤ q
  /-- A waiting qubit is not much worse than a gate. -/
  idle_le_gate : i ≤ 6 / 5 * g

/-- **The bounds for the rates of the lines by their kinds.** The second argument says whether the
line lies in the first or last row. -/
noncomputable def repeatedRates (b : CheckBasis) (g i f s q : ℝ) : LineKind → Bool → ℝ
  | .h, side => match b with
    | .Z => if side then 16 / 15 * g + 2 / 3 * i + max (4 / 15 * g + 2 / 3 * i) f
        else 16 / 15 * g + max (16 / 15 * g + 2 / 3 * i) f
    | .X => 4 / 15 * g + max (4 / 15 * g + 2 / 3 * i) f
  | .v, _ => match b with
    | .Z => 4 / 15 * g + max (4 / 15 * g + 2 / 3 * i) f
    | .X => 16 / 15 * g + max (16 / 15 * g + 2 / 3 * i) f
  | .s, side => if side then 4 / 5 * g + 2 / 3 * i + s else 16 / 15 * g + s
  | .hs, side => match b with
    | .Z => 8 / 15 * g
    | .X => if side then 4 / 5 * g + 2 / 3 * i else 16 / 15 * g
  | .vs, _ => match b with
    | .Z => 16 / 15 * g
    | .X => 8 / 15 * g
  | .ds, _ => 8 / 15 * g
  | .long, _ => q

theorem repeatedRates_nonneg {g i f s q : ℝ} (hg : 0 ≤ g) (hi : 0 ≤ i) (hs : 0 ≤ s) (hq : 0 ≤ q)
    (k : LineKind) (x : Bool) : 0 ≤ repeatedRates b g i f s q k x := by
  have h1 : 0 ≤ max (16 / 15 * g + 2 / 3 * i) f := le_max_of_le_left (by positivity)
  have h2 : 0 ≤ max (4 / 15 * g + 2 / 3 * i) f := le_max_of_le_left (by positivity)
  cases k <;> cases x <;> cases b <;> simp only [repeatedRates, Bool.false_eq_true, ite_false,
    ite_true] <;> positivity

/-- **The rate of every line** is at most the bound for its kind, up to a factor of two at the open
boundaries. -/
theorem repeatedRate_le (he : e.IsValid) {g i f s q : ℝ} (hb : e.IsBounded g i f s q) (hm : 1 ≤ m)
    (l : Sym2 (ℤ × ℤ × ℤ)) : repeatedRate e S l ≤
      (repeatedGraph b m T S).boundaryFactor 2 l *
        lineVal b m (repeatedRates b g i f s q) l := by
  have hG := isPatchGraph_repeatedGraph (S := S)
  have hge := he.gate_nonneg
  have hie := he.idle_nonneg
  have hg := hb.gate_le
  have hi := hb.idle_le
  have hgi := hb.idle_le_gate
  have hg0 : 0 ≤ g := hge.trans hg
  have hi0 : 0 ≤ i := hie.trans hi
  have hs := hb.time_le
  have hs0 : 0 ≤ s := by linarith [he.project_nonneg, he.misread_nonneg, he.prep_nonneg]
  have hq0 : 0 ≤ q := he.misread_nonneg.trans hb.misread_le
  refine hG.linkRate_le_lineVal (repeatedRates_nonneg hg0 hi0 hs0 hq0)
    (fun k u hu0 hum hv0 hvm => ?_) l
  -- the bounds in terms of the failure probabilities
  have hL : ∀ c : ℝ, 0 ≤ c → c * e.gate + 2 / 3 * e.idle ≤ max (c * g + 2 / 3 * i) f ∧
      e.project + e.misread ≤ max (c * g + 2 / 3 * i) f ∧ e.prep ≤ max (c * g + 2 / 3 * i) f :=
    fun c hc => ⟨le_max_of_le_left (by linarith [mul_le_mul_of_nonneg_left hg hc]),
      le_max_of_le_right hb.final_le, le_max_of_le_right hb.prep_le⟩
  have h16 := hL (16 / 15) (by norm_num)
  have h4 := hL (4 / 15) (by norm_num)
  obtain ⟨t, X, Y⟩ := u
  change repeatedRate e S _ ≤ _
  have hF : 0 ≤ max (16 / 15 * g + 2 / 3 * i) f := he.prep_nonneg.trans h16.2.2
  have hF' : 0 ≤ max (4 / 15 * g + 2 / 3 * i) f := he.prep_nonneg.trans h4.2.2
  cases k with
  | long =>
    exact hG.le_boundaryFactor_mul_of_le (repeatedRate_long_le he _) he.misread_nonneg
      hb.misread_le
  | s =>
    have h1 := repeatedRate_time_le (b := b) (S := S) he hm t X Y
    simp only [LineKind.dir, Prod.mk_add_mk, add_zero, true_and, repeatedRates, decide_eq_true_eq]
    have := he.project_nonneg
    have := he.misread_nonneg
    have := he.prep_nonneg
    refine hG.le_boundaryFactor_mul_of_le h1 ?_ ?_
    · split_ifs <;> positivity
    · split_ifs <;> linarith
  | h =>
    cases b
    · simp only [LineKind.dir, Prod.mk_add_mk, add_zero]
      exact hG.le_boundaryFactor_mul _ (repeatedRate_space_X_le he h4 t X Y) (by positivity)
        (by simp only [repeatedRates]; linarith) (by simp only; omega)
    · simp only [LineKind.dir, Prod.mk_add_mk, add_zero, true_and, repeatedRates,
        decide_eq_true_eq]
      refine hG.le_boundaryFactor_mul _ (repeatedRate_space_Z_le he hm h16 h4 t X Y) ?_ ?_
        (by simp only; omega)
      · split_ifs <;> positivity
      · split_ifs <;> linarith
  | v =>
    simp only [LineKind.dir, Prod.mk_add_mk, add_zero]
    cases b
    · exact hG.le_boundaryFactor_mul _ (repeatedRate_row_X_le he h16 t X Y) (by positivity)
        (by simp only [repeatedRates]; linarith) (by simp only; omega)
    · exact hG.le_boundaryFactor_mul_of_le (repeatedRate_row_Z_le he h4 t X Y) (by positivity)
        (by simp only [repeatedRates]; linarith)
  | hs =>
    cases b
    · simp only [LineKind.dir, Prod.mk_add_mk, add_zero, true_and, repeatedRates,
        decide_eq_true_eq]
      refine hG.le_boundaryFactor_mul _ (repeatedRate_spaceDiag_X_le he hg hi hgi hm t X Y) ?_ ?_
        (by simp only; omega)
      · split_ifs <;> positivity
      · split_ifs <;> linarith
    · simp only [LineKind.dir, Prod.mk_add_mk, add_zero]
      exact hG.le_boundaryFactor_mul _ (repeatedRate_spaceDiag_Z_le he hg hi hgi t X Y)
        (by positivity) (by simp only [repeatedRates]; linarith) (by simp only; omega)
  | vs =>
    simp only [LineKind.dir, Prod.mk_add_mk, add_zero]
    cases b
    · exact hG.le_boundaryFactor_mul_of_le (repeatedRate_rowDiag_X_le he t X Y) (by positivity)
        (by simp only [repeatedRates]; linarith)
    · exact hG.le_boundaryFactor_mul_of_le (repeatedRate_rowDiag_Z_le he t X Y) (by positivity)
        (by simp only [repeatedRates]; linarith)
  | ds =>
    cases b
    · simp only [LineKind.dir, Prod.mk_add_mk, ← sub_eq_add_neg]
      exact hG.le_boundaryFactor_mul_of_le (repeatedRate_antiDiag_X_le he t X Y) (by positivity)
        (by simp only [repeatedRates]; linarith)
    · simp only [LineKind.dir, Prod.mk_add_mk, ← sub_eq_add_neg]
      exact hG.le_boundaryFactor_mul _ (repeatedRate_antiDiag_Z_le he hg hi hgi t X Y)
        (by positivity) (by simp only [repeatedRates]; linarith) (by simp only; omega)

end FowlerCircuit
