/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.FowlerCircuit.Repeated.Rates

/-!
# The rates of the lines of the circuit with repeated measurements

The rates of the lines of the matching graph for the circuit of `1009.3686`, Fig. 1, with separate
failure probabilities of the operations (`FT/Surface/FowlerCircuit/Repeated/Rates.lean`). The rate
of a line is the sum of the rates of its wires and of the probability of a wrong report. The wires
of every line are counted in a table, as in `LinkRates.lean`.
`FT/Surface/FowlerCircuit/Repeated/Lines.lean` collects the bounds.
-/

open Finset

namespace FowlerCircuit

variable {m T : ℕ} {b : CheckBasis} {e : OpRates} {S : Finset (RepeatedReport b m T)}

/-! ### Tactics for tables -/

/-- Coordinates of the ends of a line, for a given basis. -/
local macro "link_coords" "at" hs:(ppSpace colGt ident)+ : tactic =>
  `(tactic| simp only [fresh, link_h_eq_some, link_v_eq_some, link_za_eq_some, link_xa_Z_eq_some,
    link_xa_X_eq_some, lag, Nat.reduceSub, Nat.reduceAdd, Sym2.eq_iff, Prod.mk.injEq] at $hs*)

/-- Two wires with the same line and the same name are equal. -/
local macro "wires_inj" : tactic =>
  `(tactic| (
    rintro ⟨n, q⟩ ⟨n', q'⟩ hn hn' hw hw' hφ
    cases q <;> cases q' <;> link_coords at hw hw' <;>
      simp only [repeatedName, Prod.mk.injEq, Qubit.h.injEq, Qubit.v.injEq, Qubit.xa.injEq,
        Qubit.za.injEq, reduceCtorEq, Fin.ext_iff, and_false] at hn hn' hφ ⊢ <;> omega))

/-- The rate of a named wire is at most the entry of the table. The arguments are the definition of
the table and facts on the step modulo eight. -/
local macro "table_entry" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    norm_num [lateRate, earlyRate, lag, Nat.add_mod, -Fin.val_eq_zero_iff, $hs,*]
    try split_ifs
    all_goals first | (exfalso; omega) | linarith))

/-- The entries of a table are nonnegative. -/
local macro "table_nonneg" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    intro k hk
    interval_cases k <;> simp only [$hs,*] <;> (try split_ifs) <;> positivity))

/-- The sum of the entries of a table. -/
local macro "table_sum" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    simp only [sum_range_succ, range_zero, sum_empty, $hs,*]
    split_ifs <;> first | (exfalso; omega) | linarith))

/-! ### Lines of one time layer with a large rate -/

/-- Bounds for the wires with the line `(t, X, Y)`, `(t, X + 1, Y)` in the basis `Z`. -/
noncomputable def spaceTable (e : OpRates) (m T : ℕ) (t X Y : ℤ) : ℕ → ℝ
  | 0 => if t = 0 then 0 else if X = 0 then 10 * e.idle else 4 * e.gate
  | 1 => if t = 0 then 0 else if Y = 0 then 10 * e.idle else 4 * e.gate
  | 2 => if t = T + 1 then 15 * e.project else 0
  | 3 => if t = 0 ∨ t = T + 1 then 0 else 10 * e.idle
  | 4 => if t = 0 then 15 * e.prep else 0
  | 6 => if t = T + 1 then 0 else (if Y = m then 10 * e.idle else 4 * e.gate) + 4 * e.gate
  | 8 => if t = T + 1 ∨ Y = m then 0 else 8 * e.gate
  | 10 => if t = 0 ∨ Y = 0 then 0
      else (if X = m then 10 * e.idle else 4 * e.gate) + 4 * e.gate
  | _ => 0

theorem sum_spaceTable_le (he : e.IsValid) (hm : 1 ≤ m) {F F' : ℝ}
    (hF : 16 / 15 * e.gate + 2 / 3 * e.idle ≤ F ∧ e.project + e.misread ≤ F ∧ e.prep ≤ F)
    (hF' : 4 / 15 * e.gate + 2 / 3 * e.idle ≤ F' ∧ e.project + e.misread ≤ F' ∧ e.prep ≤ F')
    (t X Y : ℤ) : (∑ k ∈ range 11, spaceTable e m T t X Y k) / 15 +
        (if t = T + 1 then e.misread else 0) ≤
      (if X = 0 ∨ X = m then 2 else 1) * (if Y = 0 ∨ Y = m then
        16 / 15 * e.gate + 2 / 3 * e.idle + F' else 16 / 15 * e.gate + F) := by
  have hg := he.gate_nonneg
  have hi := he.idle_nonneg
  have hpr := he.project_nonneg
  have hq := he.misread_nonneg
  have hp := he.prep_nonneg
  table_sum [spaceTable]

theorem repeatedRate_space_Z_le {S : Finset (RepeatedReport .Z m T)} (he : e.IsValid) (hm : 1 ≤ m)
    {F F' : ℝ} (hF : 16 / 15 * e.gate + 2 / 3 * e.idle ≤ F ∧ e.project + e.misread ≤ F ∧ e.prep ≤ F)
    (hF' : 4 / 15 * e.gate + 2 / 3 * e.idle ≤ F' ∧ e.project + e.misread ≤ F' ∧ e.prep ≤ F')
    (t X Y : ℤ) : repeatedRate e S s((t, X, Y), (t, X + 1, Y)) ≤
      (if X = 0 ∨ X = m then 2 else 1) * (if Y = 0 ∨ Y = m then
        16 / 15 * e.gate + 2 / 3 * e.idle + F' else 16 / 15 * e.gate + F) := by
  have hg := he.gate_nonneg
  have hi := he.idle_nonneg
  have hpr := he.project_nonneg
  have hq := he.misread_nonneg
  have hp := he.prep_nonneg
  refine (repeatedRate_le_of_table he t (spaceTable e m T t X Y) 11
    (M := if t = T + 1 then e.misread else 0) (by split_ifs <;> simp [hq])
    (by table_nonneg [spaceTable]) (by wires_inj) (fun k q hk hw => ?_)
    fun n q hn hr h => ?_).trans (sum_spaceTable_le he hm hF hF' t X Y)
  · cases q with
    | h X' Y' =>
      link_coords at hw
      obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = k + 4 - 8 * t := ⟨(k + 4 - 8 * t).toNat, by omega⟩
      have hname : repeatedName t (k + 1, (Qubit.h X' Y' : Qubit m 0)) = j := by
        simp only [repeatedName]; omega
      rw [hname]
      have hj7 : j < 7 := by omega
      refine ⟨by omega, ?_⟩
      have h1 : k % 8 = (j + 4) % 8 := by omega
      interval_cases j <;> table_entry [spaceTable, h1]
    | xa r X' Y' =>
      link_coords at hw
      rcases (by omega : k % 8 = 2 ∨ k % 8 = 4) with h1 | h1
      · have hname : repeatedName t (k + 1, (Qubit.xa r X' Y' : Qubit m 0)) = 8 := by
          simp only [repeatedName]; omega
        rw [hname]
        refine ⟨by omega, ?_⟩
        table_entry [spaceTable, h1]
      · have hname : repeatedName t (k + 1, (Qubit.xa r X' Y' : Qubit m 0)) = 10 := by
          simp only [repeatedName]; omega
        rw [hname]
        refine ⟨by omega, ?_⟩
        table_entry [spaceTable, h1]
    | _ => link_coords at hw; omega
  · cases q <;> simp only [IsRead] at hr <;>
      simp only [reportLink, link_h_eq_some, link_v_eq_some, reduceCtorEq, Option.some.injEq, lag,
        Sym2.eq_iff, Prod.mk.injEq] at h
    · rw [ite_eq_left (by omega)]
    · omega
    · omega

/-- Bounds for the wires with the line `(t, X, Y)`, `(t, X, Y + 1)` in the basis `X`. -/
noncomputable def rowTable (e : OpRates) (T : ℕ) (t X : ℤ) : ℕ → ℝ
  | 0 | 1 => if t = 0 then 0 else 4 * e.gate
  | 2 => if t = T + 1 then 15 * e.project else 0
  | 3 => if t = 0 ∨ t = T + 1 then 0 else 10 * e.idle
  | 4 => if t = 0 then 15 * e.prep else 0
  | 6 => if t = T + 1 then 0 else 8 * e.gate
  | 8 => if t = T + 1 then 0 else (if X = 0 then 10 * e.idle else 4 * e.gate) + 4 * e.gate
  | 10 => if t = 0 then 0 else 8 * e.gate
  | _ => 0

theorem repeatedRate_row_X_le {S : Finset (RepeatedReport .X m T)} (he : e.IsValid) {F : ℝ}
    (hF : 16 / 15 * e.gate + 2 / 3 * e.idle ≤ F ∧ e.project + e.misread ≤ F ∧ e.prep ≤ F)
    (t X Y : ℤ) : repeatedRate e S s((t, X, Y), (t, X, Y + 1)) ≤
      (if X = 0 ∨ X = m + 1 then 2 else 1) * (16 / 15 * e.gate + F) := by
  have hg := he.gate_nonneg
  have hi := he.idle_nonneg
  have hpr := he.project_nonneg
  have hq := he.misread_nonneg
  have hp := he.prep_nonneg
  refine (repeatedRate_le_of_table he t (rowTable e T t X) 11
    (M := if t = T + 1 then e.misread else 0) (by split_ifs <;> simp [hq])
    (by table_nonneg [rowTable]) (by wires_inj) (fun k q hk hw => ?_)
    fun n q hn hr h => ?_).trans (by table_sum [rowTable])
  · cases q with
    | v i Y' =>
      link_coords at hw
      obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = k + 4 - 8 * t := ⟨(k + 4 - 8 * t).toNat, by omega⟩
      have hname : repeatedName t (k + 1, (Qubit.v i Y' : Qubit m 0)) = j := by
        simp only [repeatedName]; omega
      rw [hname]
      have hj7 : j < 7 := by omega
      refine ⟨by omega, ?_⟩
      have h1 : k % 8 = (j + 4) % 8 := by omega
      interval_cases j <;> table_entry [rowTable, h1]
    | xa r X' Y' =>
      link_coords at hw
      rcases (by omega : k % 8 = 2 ∨ k % 8 = 4) with h1 | h1
      · have hname : repeatedName t (k + 1, (Qubit.xa r X' Y' : Qubit m 0)) = 8 := by
          simp only [repeatedName]; omega
        rw [hname]
        refine ⟨by omega, ?_⟩
        table_entry [rowTable, h1]
      · have hname : repeatedName t (k + 1, (Qubit.xa r X' Y' : Qubit m 0)) = 10 := by
          simp only [repeatedName]; omega
        rw [hname]
        refine ⟨by omega, ?_⟩
        table_entry [rowTable, h1]
    | _ => link_coords at hw; omega
  · cases q <;> simp only [IsRead] at hr <;>
      simp only [reportLink, link_h_eq_some, link_v_eq_some, reduceCtorEq, Option.some.injEq, lag,
        Sym2.eq_iff, Prod.mk.injEq] at h
    · omega
    · rw [ite_eq_left (by omega)]
    · omega

/-! ### Lines in the time direction -/

/-- Bounds for the wires with the line `(t, X, Y)`, `(t + 1, X, Y)`. -/
noncomputable def ancillaTimeTable (e : OpRates) (b : CheckBasis) (m : ℕ) (Y : ℤ) : ℕ → ℝ
  | 1 => 15 * e.prep
  | 3 => if b = .Z ∧ Y = 0 then 10 * e.idle else 4 * e.gate
  | 4 => if b = .X ∧ Y = 0 then 10 * e.idle else 4 * e.gate
  | 5 => if b = .X ∧ Y = m then 10 * e.idle else 4 * e.gate
  | 6 => if b = .Z ∧ Y = m then 10 * e.idle else 4 * e.gate
  | 7 => 15 * e.project
  | _ => 0

theorem repeatedRate_time_le (he : e.IsValid) (hm : 1 ≤ m) (t X Y : ℤ) :
    repeatedRate e S s((t, X, Y), (t + 1, X, Y)) ≤
      if Y = 0 ∨ Y = m then 4 / 5 * e.gate + 2 / 3 * e.idle + (e.project + e.misread + e.prep)
      else 16 / 15 * e.gate + (e.project + e.misread + e.prep) := by
  have hg := he.gate_nonneg
  have hi := he.idle_nonneg
  have hpr := he.project_nonneg
  have hq := he.misread_nonneg
  have hp := he.prep_nonneg
  refine (repeatedRate_le_of_table he t (ancillaTimeTable e b m Y) 8 (M := e.misread) hq
    (by table_nonneg [ancillaTimeTable]) (by cases b <;> wires_inj) (fun k q hk hw => ?_)
    fun n q hn hr h => le_rfl).trans
    (by cases b <;> table_sum [ancillaTimeTable, reduceCtorEq, false_and, true_and, ite_false])
  cases q with
  | za r i Y' =>
    link_coords at hw
    obtain ⟨j, hj⟩ : ∃ j : ℕ, j = (k + 1) % 8 := ⟨_, rfl⟩
    have hname : repeatedName t (k + 1, (Qubit.za r i Y' : Qubit m 0)) = j := by
      simp only [repeatedName]; omega
    rw [hname]
    have hj7 : j < 8 := by omega
    refine ⟨by omega, ?_⟩
    have h1 : k % 8 = (j + 7) % 8 := by omega
    cases b <;> interval_cases j <;> table_entry [ancillaTimeTable, h1]
  | _ => cases b <;> link_coords at hw <;> omega

/-! ### Lines of one time layer with a middle rate -/

/-- Bounds for the wires of a data qubit that waits in all steps with a small error. The number `c`
is the rate after the last `CNOT` gate. -/
noncomputable def dataTable (e : OpRates) (T : ℕ) (c : ℝ) (t : ℤ) : ℕ → ℝ
  | 1 => if t = 0 then 0 else c
  | 2 => if t = T + 1 then 15 * e.project else 0
  | 3 => if t = 0 ∨ t = T + 1 then 0 else 10 * e.idle
  | 4 => if t = 0 then 15 * e.prep else 0
  | 5 => if t = T + 1 then 0 else 4 * e.gate
  | _ => 0

theorem repeatedRate_row_Z_le {S : Finset (RepeatedReport .Z m T)} (he : e.IsValid) {F : ℝ}
    (hF : 4 / 15 * e.gate + 2 / 3 * e.idle ≤ F ∧ e.project + e.misread ≤ F ∧ e.prep ≤ F)
    (t X Y : ℤ) : repeatedRate e S s((t, X, Y), (t, X, Y + 1)) ≤ 4 / 15 * e.gate + F := by
  have hg := he.gate_nonneg
  have hi := he.idle_nonneg
  have hpr := he.project_nonneg
  have hq := he.misread_nonneg
  have hp := he.prep_nonneg
  refine (repeatedRate_le_of_table he t (dataTable e T (4 * e.gate) t) 6
    (M := if t = T + 1 then e.misread else 0) (by split_ifs <;> simp [hq])
    (by table_nonneg [dataTable]) (by wires_inj) (fun k q hk hw => ?_)
    fun n q hn hr h => ?_).trans (by table_sum [dataTable])
  · cases q with
    | v i Y' =>
      link_coords at hw
      obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = k + 3 - 8 * t := ⟨(k + 3 - 8 * t).toNat, by omega⟩
      have hname : repeatedName t (k + 1, (Qubit.v i Y' : Qubit m 0)) = j + 1 := by
        simp only [repeatedName]; omega
      rw [hname]
      have hj5 : j < 5 := by omega
      refine ⟨by omega, ?_⟩
      have h1 : k % 8 = (j + 5) % 8 := by omega
      interval_cases j <;> table_entry [dataTable, h1]
    | _ => link_coords at hw; omega
  · cases q <;> simp only [IsRead] at hr <;>
      simp only [reportLink, link_h_eq_some, link_v_eq_some, reduceCtorEq, Option.some.injEq, lag,
        Sym2.eq_iff, Prod.mk.injEq] at h
    · omega
    · rw [ite_eq_left (by omega)]
    · omega

theorem repeatedRate_space_X_le {S : Finset (RepeatedReport .X m T)} (he : e.IsValid) {F : ℝ}
    (hF : 4 / 15 * e.gate + 2 / 3 * e.idle ≤ F ∧ e.project + e.misread ≤ F ∧ e.prep ≤ F)
    (t X Y : ℤ) : repeatedRate e S s((t, X, Y), (t, X + 1, Y)) ≤
      (if X = 0 ∨ X = m then 2 else 1) * (4 / 15 * e.gate + F) := by
  have hg := he.gate_nonneg
  have hi := he.idle_nonneg
  have hpr := he.project_nonneg
  have hq := he.misread_nonneg
  have hp := he.prep_nonneg
  refine (repeatedRate_le_of_table he t
    (dataTable e T (if X = 0 then 10 * e.idle else 4 * e.gate) t) 6
    (M := if t = T + 1 then e.misread else 0) (by split_ifs <;> simp [hq])
    (by table_nonneg [dataTable]) (by wires_inj) (fun k q hk hw => ?_)
    fun n q hn hr h => ?_).trans (by table_sum [dataTable])
  · cases q with
    | h X' Y' =>
      link_coords at hw
      obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = k + 3 - 8 * t := ⟨(k + 3 - 8 * t).toNat, by omega⟩
      have hname : repeatedName t (k + 1, (Qubit.h X' Y' : Qubit m 0)) = j + 1 := by
        simp only [repeatedName]; omega
      rw [hname]
      have hj5 : j < 5 := by omega
      refine ⟨by omega, ?_⟩
      have h1 : k % 8 = (j + 5) % 8 := by omega
      interval_cases j <;> table_entry [dataTable, h1]
    | _ => link_coords at hw; omega
  · cases q <;> simp only [IsRead] at hr <;>
      simp only [reportLink, link_h_eq_some, link_v_eq_some, reduceCtorEq, Option.some.injEq, lag,
        Sym2.eq_iff, Prod.mk.injEq] at h
    · rw [ite_eq_left (by omega)]
    · omega
    · omega

/-! ### Diagonal lines -/

/-- Bounds for the wires in the middle of the `CNOT` steps. -/
noncomputable def diagonalTable (c c' c'' c₉ : ℝ) : ℕ → ℝ
  | 6 => c
  | 7 => c'
  | 8 => c''
  | 9 => c₉
  | _ => 0

/-- No wrong report acts on a diagonal line. -/
theorem not_reportLink_diagonal {n : ℕ} (hn : n < 8 * T + 8) {q : Qubit m 0} (hr : IsRead T n q)
    {t X Y dX dY : ℤ} (hd : dX ≠ 0 ∨ dY ≠ 0) :
    reportLink b T n q ≠ some s((t, X, Y), (t + 1, X + dX, Y + dY)) := by
  intro h
  have hl := lag_mem b
  cases q <;> simp only [IsRead] at hr <;>
    simp only [reportLink, link_h_eq_some, link_v_eq_some, reduceCtorEq, Option.some.injEq,
      Sym2.eq_iff, Prod.mk.injEq] at h <;> omega

theorem repeatedRate_rowDiag_Z_le {S : Finset (RepeatedReport .Z m T)} (he : e.IsValid)
    (t X Y : ℤ) : repeatedRate e S s((t, X, Y), (t + 1, X, Y + 1)) ≤ 16 / 15 * e.gate := by
  have hg := he.gate_nonneg
  refine (repeatedRate_le_of_table he t
    (diagonalTable (4 * e.gate) (4 * e.gate) (8 * e.gate) 0) 10 le_rfl
    (by table_nonneg [diagonalTable]) (by wires_inj) (fun k q hk hw => ?_)
    fun n q hn hr h => ?_).trans
    (by simp only [sum_range_succ, range_zero, sum_empty, diagonalTable]; linarith)
  · cases q with
    | v i Y' =>
      link_coords at hw
      obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = k - 2 - 8 * t := ⟨(k - 2 - 8 * t).toNat, by omega⟩
      have hname : repeatedName t (k + 1, (Qubit.v i Y' : Qubit m 0)) = j + 6 := by
        simp only [repeatedName]; omega
      rw [hname]
      have hj3 : j < 3 := by omega
      refine ⟨by omega, ?_⟩
      have h1 : k % 8 = (j + 2) % 8 := by omega
      interval_cases j <;> table_entry [diagonalTable, h1]
    | _ => link_coords at hw; omega
  · exact absurd (h.trans (by rw [add_zero]))
      (not_reportLink_diagonal hn hr (dX := 0) (dY := 1) (by norm_num))

theorem repeatedRate_spaceDiag_X_le {S : Finset (RepeatedReport .X m T)} (he : e.IsValid)
    {g i : ℝ} (hg' : e.gate ≤ g) (hi' : e.idle ≤ i) (hi : i ≤ 6 / 5 * g) (hm : 1 ≤ m)
    (t X Y : ℤ) : repeatedRate e S s((t, X, Y), (t + 1, X + 1, Y)) ≤
      (if X = 0 ∨ X = m then 2 else 1) *
        (if Y = 0 ∨ Y = m then 4 / 5 * g + 2 / 3 * i else 16 / 15 * g) := by
  have hg := he.gate_nonneg
  have hi0 := he.idle_nonneg
  refine (repeatedRate_le_of_table he t
    (diagonalTable (if X = m then 10 * e.idle else 4 * e.gate)
      (if Y = m then 10 * e.idle else 4 * e.gate)
      ((if Y = 0 then 10 * e.idle else 4 * e.gate) + 4 * e.gate) 0) 10 le_rfl
    (by table_nonneg [diagonalTable]) (by wires_inj) (fun k q hk hw => ?_)
    fun n q hn hr h => ?_).trans (by table_sum [diagonalTable])
  · cases q with
    | h X' Y' =>
      link_coords at hw
      obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = k - 2 - 8 * t := ⟨(k - 2 - 8 * t).toNat, by omega⟩
      have hname : repeatedName t (k + 1, (Qubit.h X' Y' : Qubit m 0)) = j + 6 := by
        simp only [repeatedName]; omega
      rw [hname]
      have hj3 : j < 3 := by omega
      refine ⟨by omega, ?_⟩
      have h1 : k % 8 = (j + 2) % 8 := by omega
      interval_cases j <;> table_entry [diagonalTable, h1]
    | _ => link_coords at hw; omega
  · exact absurd (h.trans (by rw [add_zero]))
      (not_reportLink_diagonal hn hr (dX := 1) (dY := 0) (by norm_num))

theorem repeatedRate_spaceDiag_Z_le {S : Finset (RepeatedReport .Z m T)} (he : e.IsValid)
    {g i : ℝ} (hg' : e.gate ≤ g) (hi' : e.idle ≤ i) (hi : i ≤ 6 / 5 * g) (t X Y : ℤ) :
    repeatedRate e S s((t, X, Y), (t + 1, X + 1, Y)) ≤
      (if X = 0 ∨ X = m then 2 else 1) * (8 / 15 * g) := by
  have hg := he.gate_nonneg
  have hi0 := he.idle_nonneg
  refine (repeatedRate_le_of_table he t
    (diagonalTable 0 ((if X = m then 10 * e.idle else 4 * e.gate) + 4 * e.gate) 0 0) 10 le_rfl
    (by table_nonneg [diagonalTable]) (by wires_inj) (fun k q hk hw => ?_)
    fun n q hn hr h => ?_).trans (by table_sum [diagonalTable])
  · cases q with
    | h X' Y' =>
      link_coords at hw
      have hname : repeatedName t (k + 1, (Qubit.h X' Y' : Qubit m 0)) = 7 := by
        simp only [repeatedName]; omega
      rw [hname]
      refine ⟨by omega, ?_⟩
      have h1 : k % 8 = 3 := by omega
      table_entry [diagonalTable, h1]
    | _ => link_coords at hw; omega
  · exact absurd (h.trans (by rw [add_zero]))
      (not_reportLink_diagonal hn hr (dX := 1) (dY := 0) (by norm_num))

theorem repeatedRate_rowDiag_X_le {S : Finset (RepeatedReport .X m T)} (he : e.IsValid)
    (t X Y : ℤ) : repeatedRate e S s((t, X, Y), (t + 1, X, Y + 1)) ≤ 8 / 15 * e.gate := by
  have hg := he.gate_nonneg
  refine (repeatedRate_le_of_table he t (diagonalTable 0 (8 * e.gate) 0 0) 10 le_rfl
    (by table_nonneg [diagonalTable]) (by wires_inj) (fun k q hk hw => ?_)
    fun n q hn hr h => ?_).trans
    (by simp only [sum_range_succ, range_zero, sum_empty, diagonalTable]; linarith)
  · cases q with
    | v X' Y' =>
      link_coords at hw
      have hname : repeatedName t (k + 1, (Qubit.v X' Y' : Qubit m 0)) = 7 := by
        simp only [repeatedName]; omega
      rw [hname]
      refine ⟨by omega, ?_⟩
      have h1 : k % 8 = 3 := by omega
      table_entry [diagonalTable, h1]
    | _ => link_coords at hw; omega
  · exact absurd (h.trans (by rw [add_zero]))
      (not_reportLink_diagonal hn hr (dX := 0) (dY := 1) (by norm_num))

theorem repeatedRate_antiDiag_Z_le {S : Finset (RepeatedReport .Z m T)} (he : e.IsValid)
    {g i : ℝ} (hg' : e.gate ≤ g) (hi' : e.idle ≤ i) (hi : i ≤ 6 / 5 * g) (t X Y : ℤ) :
    repeatedRate e S s((t, X, Y), (t + 1, X - 1, Y + 1)) ≤
      (if X = 1 ∨ X = m + 1 then 2 else 1) * (8 / 15 * g) := by
  have hg := he.gate_nonneg
  have hi0 := he.idle_nonneg
  refine (repeatedRate_le_of_table he t
    (diagonalTable 0 0 0 ((if X = 1 then 10 * e.idle else 4 * e.gate) + 4 * e.gate)) 10 le_rfl
    (by table_nonneg [diagonalTable]) (by wires_inj) (fun k q hk hw => ?_)
    fun n q hn hr h => ?_).trans (by table_sum [diagonalTable])
  · cases q with
    | xa r X' Y' =>
      link_coords at hw
      have h1 : k % 8 = 3 := by omega
      have hname : repeatedName t (k + 1, (Qubit.xa r X' Y' : Qubit m 0)) = 9 := by
        simp only [repeatedName]; omega
      rw [hname]
      refine ⟨by omega, ?_⟩
      table_entry [diagonalTable, h1]
    | _ => link_coords at hw; omega
  · exact absurd h (not_reportLink_diagonal hn hr (dX := -1) (dY := 1) (by norm_num))

theorem repeatedRate_antiDiag_X_le {S : Finset (RepeatedReport .X m T)} (he : e.IsValid)
    (t X Y : ℤ) : repeatedRate e S s((t, X, Y), (t + 1, X + 1, Y - 1)) ≤ 8 / 15 * e.gate := by
  have hg := he.gate_nonneg
  refine (repeatedRate_le_of_table he t (diagonalTable 0 0 0 (8 * e.gate)) 10 le_rfl
    (by table_nonneg [diagonalTable]) (by wires_inj) (fun k q hk hw => ?_)
    fun n q hn hr h => ?_).trans
    (by simp only [sum_range_succ, range_zero, sum_empty, diagonalTable]; linarith)
  · cases q with
    | xa r X' Y' =>
      link_coords at hw
      have h1 : k % 8 = 3 := by omega
      have hname : repeatedName t (k + 1, (Qubit.xa r X' Y' : Qubit m 0)) = 9 := by
        simp only [repeatedName]; omega
      rw [hname]
      refine ⟨by omega, ?_⟩
      table_entry [diagonalTable, h1]
    | _ => link_coords at hw; omega
  · exact absurd h (not_reportLink_diagonal hn hr (dX := 1) (dY := -1) (by norm_num))

/-- The long lines come from wrong reports only. -/
theorem repeatedRate_long_le (he : e.IsValid) (u : ℤ × ℤ × ℤ) :
    repeatedRate e S s(u, u + LineKind.dir b .long) ≤ e.misread := by
  have hnot : ∀ {n : ℕ} {q : Qubit m T}, link b n q ≠ some s(u, u + LineKind.dir b .long) := by
    intro n q h
    have h1 := sub_mem_directions_of_link h
    rw [add_sub_cancel_left] at h1
    revert h1
    cases b <;> decide
  exact (repeatedRate_le_of_table he 0 (fun _ => 0) 0 he.misread_nonneg (fun _ _ => le_rfl)
    (fun _ _ _ _ h => absurd h hnot) (fun _ _ _ h => absurd h hnot) fun _ _ _ _ _ => le_rfl).trans
    (by simp)

end FowlerCircuit
