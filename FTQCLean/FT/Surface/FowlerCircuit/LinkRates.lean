/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.FowlerCircuit.Rates

/-!
# The rates of the links of Fowler's circuit

The rate of a link of the matching graph is the sum of the rates of the wires with this link. The
noise has strength `h` in the two steps of a round with Hadamard gates and strength `p` in all other
steps. For `h = p` this is the circuit-level depolarizing noise of the eight-step circuit. For
`h = 0` it is the noise of the six-step circuit that prepares and measures the `X`-check ancillas in
the `X` basis.

| direction in the basis `Z` | direction in the basis `X` | bound, in units of `1/15` |
|---|---|---|
| `(0, 1, 0)` | `(0, 0, 1)` | `52 p + 20 h` |
| `(1, 0, 0)` | `(1, 0, 0)` | `52 p + 20 h` |
| `(0, 0, 1)` | `(0, 1, 0)` | `28 p + 20 h` |
| `(1, 0, 1)` | `(1, 1, 0)` | `16 p` |
| `(1, -1, 1)`, `(1, 1, 0)` | `(1, 1, -1)`, `(1, 0, 1)` | `8 p` |

The directions are `(t, X, Y)`, and the open boundaries are `X = 0` and `X = m + 1` in both cases.
In the coordinates of the patch the two columns agree; the two bases differ in the sides of the
patch that are open. There are two exceptions at the sides, where qubits wait in some of the `CNOT`
steps:

* the rates of links with an end on an open boundary are at most twice the values of the table;
* in the basis `X`, the links `(1, 1, 0)` at the closed sides `Y = 0` and `Y = m` have rate `22 p`.

Fowler (`1206.0800v2`, p. 3) bounds every line by `14 p / 5 = 42 p / 15` for the printed circuit.
The table has larger values; see `docs/paper-gaps/fowler_line_rates.tex`.

## Main statements

* `rate_space_Z_le`, `rate_row_X_le`, `rate_time_le`: the large rates.
* `rate_row_Z_le`, `rate_space_X_le`: the rates `28 p + 20 h`.
* `rate_rowDiag_Z_le`, `rate_spaceDiag_X_le`: the rates `16 p`.
* `rate_spaceDiag_Z_le`, `rate_antiDiag_Z_le`, `rate_rowDiag_X_le`, `rate_antiDiag_X_le`: the rates
  `8 p`.
-/

open Finset

namespace FowlerCircuit

variable {m T : ℕ} {b : CheckBasis}

/-- The rate of a link: the sum of the probabilities of the faults that act on it. -/
noncomputable def rate (b : CheckBasis) (m T : ℕ) (p h : ℝ) (e : Sym2 (ℤ × ℤ × ℤ)) : ℝ :=
  linkRate (matchingGraph b m T).lab ((circuit b m T).faultRate (strength p h)) e

/-- Names for the wires of a link near the time `t`. Steps count from the start of round `t` minus
three for data qubits and from the start of the round for ancillas with the role `za`, where the
wires before the preparation have names from `100` on; the wires of an ancilla with the role `xa`
start at `8`. -/
def wireName (t : ℤ) : ℕ × Qubit m T → ℕ
  | (n, .h _ _) | (n, .v _ _) => (n + 3 - 8 * t).toNat
  | (n, .za r _ _) => n - 8 * r + 100 * (8 * r - n)
  | (n, .xa r _ _) => 8 + (n - (8 * r + 3))

/-- **Rates from a table.** If the wires of a link have different names, then its rate is at most
the sum of the bounds for the named wires. -/
theorem rate_le_of_table {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) {e : Sym2 (ℤ × ℤ × ℤ)} (t : ℤ)
    (tab : ℕ → ℝ) (K : ℕ) (htab : ∀ k < K, 0 ≤ tab k)
    (hinj : ∀ w w' : ℕ × Qubit m T, link b w.1 w.2 = some e → link b w'.1 w'.2 = some e →
      wireName t w = wireName t w' → w = w')
    (hle : ∀ n (q : Qubit m T), link b (n + 1) q = some e →
      strength p h n * after b n q + strength p h (n + 1) * before b (n + 1) q ≤ 0 ∨
      wireName t (n + 1, q) < K ∧ strength p h n * after b n q +
        strength p h (n + 1) * before b (n + 1) q ≤ tab (wireName t (n + 1, q))) :
    rate b m T p h e ≤ (∑ k ∈ range K, tab k) / 15 := by
  rw [sum_div]
  refine linkRate_bind_le ((circuit b m T).faultRate_nonneg (strength_nonneg hp hh))
    (fun w => wireName t (w.1, w.2.role b)) (range K) (fun k => tab k / 15)
    (fun k hk => div_nonneg (htab k (mem_range.1 hk)) (by norm_num)) ?_ ?_
  · rintro ⟨n, q⟩ ⟨n', q'⟩ hw hw' hφ
    have h1 := hinj (n, q.role b) (n', q'.role b) hw hw' hφ
    simp only [Prod.mk.injEq] at h1 ⊢
    exact ⟨h1.1, by rw [← Qubit.role_role b q, h1.2, Qubit.role_role]⟩
  rintro ⟨n, q⟩ hw
  have hq : linkRate ((circuit b m T).wire (frame b))
      ((circuit b m T).faultRate (strength p h)) (n, q) = wireRate b p h n (q.role b) := by
    rw [wireRate, Qubit.role_role]
  rw [hq]
  obtain rfl | ⟨k, rfl⟩ : n = 0 ∨ ∃ k, n = k + 1 := by cases n <;> simp
  · exact Or.inl (wireRate_zero_le hp hh _)
  have hr := wireRate_succ_le (b := b) hp hh k (q.role b)
  rcases hle k _ hw with h0 | ⟨h1, h2⟩
  · exact Or.inl (hr.trans (div_nonpos_of_nonpos_of_nonneg h0 (by norm_num)))
  · exact Or.inr ⟨mem_range.2 h1, hr.trans (div_le_div_of_nonneg_right h2 (by norm_num))⟩

/-- Coordinates of the ends of a link, for a given basis. -/
local macro "link_coords" "at" hs:(ppSpace colGt ident)+ : tactic =>
  `(tactic| simp only [link_h_eq_some, link_v_eq_some, link_za_eq_some, link_xa_Z_eq_some,
    link_xa_X_eq_some, lag, Nat.reduceSub, Nat.reduceAdd, Sym2.eq_iff, Prod.mk.injEq] at $hs*)

/-- Two wires with the same link and the same name are equal. -/
local macro "wires_inj" : tactic =>
  `(tactic| (
    rintro ⟨n, q⟩ ⟨n', q'⟩ hw hw' hφ
    cases q <;> cases q' <;> link_coords at hw hw' <;>
      simp only [wireName, Prod.mk.injEq, Qubit.h.injEq, Qubit.v.injEq, Qubit.xa.injEq,
        Qubit.za.injEq, reduceCtorEq, Fin.ext_iff, and_false] at hφ ⊢ <;> omega))

/-- The rate of a named wire is at most the entry of the table. The arguments are the definition of
the table and facts on the step modulo eight. -/
local macro "table_entry" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    norm_num [after, before, lag, strength, Nat.add_mod, -Fin.val_eq_zero_iff, $hs,*]
    try split_ifs
    all_goals first | (exfalso; omega) | (apply sub_nonneg.1; ring_nf; positivity) | linarith))

/-- The entries of a table are nonnegative. -/
local macro "table_nonneg" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    intro k hk
    interval_cases k <;> simp only [$hs,*] <;> (try split_ifs) <;> positivity))

/-- The sum of the entries of a table. -/
local macro "table_sum" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    simp only [sum_range_succ, range_zero, sum_empty, $hs,*]
    split_ifs <;> first | (exfalso; omega) | (apply sub_nonneg.1; ring_nf; positivity)))

/-! ### Links with a large rate -/

/-- Bounds for the wires with the link `(t, X, Y)`, `(t, X + 1, Y)` in the basis `Z`. -/
def spaceTableZ (m T : ℕ) (p h : ℝ) (t X Y : ℤ) : ℕ → ℝ
  | 0 => (if X = 0 then 10 else 4) * p
  | 1 => (if Y = 0 then 10 else 4) * p
  | 2 => 10 * h + if t = T + 1 then 15 * p else 0
  | 3 => if t = 0 ∨ t = T + 1 then 0 else 10 * p
  | 4 => if t = T + 1 then 0 else if t = 0 then 15 * p else 10 * p
  | 5 => 10 * h
  | 6 => (if Y = m then 14 else 8) * p
  | 8 => if Y = m then 0 else 8 * p
  | 10 => if Y = 0 then 0 else (if X = m then 14 else 8) * p
  | _ => 0

/-- Basis `Z`: the rate of a link from one side to the other in one time layer. -/
theorem rate_space_Z_le {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (hm : 1 ≤ m) (t X Y : ℤ) :
    rate .Z m T p h s((t, X, Y), (t, X + 1, Y)) ≤
      (if X = 0 ∨ X = m then 2 else 1) * ((52 * p + 20 * h) / 15) := by
  refine (rate_le_of_table hp hh t (spaceTableZ m T p h t X Y) 11 (by table_nonneg [spaceTableZ])
    (by wires_inj) ?_).trans ?_
  swap
  · -- Bound the entries of the time steps and those of the sides separately.
    simp only [sum_range_succ, range_zero, sum_empty, spaceTableZ]
    have ht : (if t = T + 1 then 15 * p else 0) + (if t = 0 ∨ t = T + 1 then 0 else 10 * p) +
        (if t = T + 1 then 0 else if t = 0 then 15 * p else 10 * p) ≤ 20 * p := by
      split_ifs <;> first | (exfalso; omega) | linarith
    have hXY : (if X = 0 then 10 else 4) * p + (if Y = 0 then 10 else 4) * p +
        (if Y = m then 14 else 8) * p + (if Y = m then 0 else 8 * p) +
        (if Y = 0 then 0 else (if X = m then 14 else 8) * p) ≤
        (if X = 0 ∨ X = m then 38 else 32) * p := by
      split_ifs <;> first | (exfalso; omega) | linarith
    by_cases hc : X = 0 ∨ X = m
    · rw [ite_eq_left hc] at hXY ⊢
      linarith
    · rw [ite_eq_right hc] at hXY ⊢
      linarith
  intro k q hw
  cases q with
  | h X' Y' =>
    link_coords at hw
    obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = k + 4 - 8 * t := ⟨(k + 4 - 8 * t).toNat, by omega⟩
    have hname : wireName t (k + 1, (Qubit.h X' Y' : Qubit m T)) = j := by
      simp only [wireName]; omega
    rw [hname]
    have hj7 : j < 7 := by omega
    refine Or.inr ⟨by omega, ?_⟩
    have h1 : k % 8 = (j + 4) % 8 := by omega
    interval_cases j <;> table_entry [spaceTableZ, h1]
  | xa r X' Y' =>
    link_coords at hw
    rcases (by omega : k = 8 * r + 2 ∨ k = 8 * r + 4) with rfl | rfl
    · have hname : wireName t (8 * r + 2 + 1, (Qubit.xa r X' Y' : Qubit m T)) = 8 := by
        simp only [wireName]; omega
      rw [hname]
      refine Or.inr ⟨by omega, ?_⟩
      table_entry [spaceTableZ]
    · have hname : wireName t (8 * r + 4 + 1, (Qubit.xa r X' Y' : Qubit m T)) = 10 := by
        simp only [wireName]; omega
      rw [hname]
      refine Or.inr ⟨by omega, ?_⟩
      table_entry [spaceTableZ]
  | _ => link_coords at hw; omega

/-- Bounds for the wires with the link `(t, X, Y)`, `(t, X, Y + 1)` in the basis `X`. -/
def rowTableX (T : ℕ) (p h : ℝ) (t X : ℤ) : ℕ → ℝ
  | 0 | 1 => 4 * p
  | 2 => 10 * h + if t = T + 1 then 15 * p else 0
  | 3 => if t = 0 ∨ t = T + 1 then 0 else 10 * p
  | 4 => if t = T + 1 then 0 else if t = 0 then 15 * p else 10 * p
  | 5 => 10 * h
  | 6 | 10 => 8 * p
  | 8 => (if X = 0 then 14 else 8) * p
  | _ => 0

/-- Basis `X`: the rate of a link parallel to the open boundaries in one time layer. -/
theorem rate_row_X_le {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (t X Y : ℤ) :
    rate .X m T p h s((t, X, Y), (t, X, Y + 1)) ≤
      (if X = 0 ∨ X = m + 1 then 2 else 1) * ((52 * p + 20 * h) / 15) := by
  refine (rate_le_of_table hp hh t (rowTableX T p h t X) 11 (by table_nonneg [rowTableX])
    (by wires_inj) ?_).trans (by table_sum [rowTableX])
  intro k q hw
  cases q with
  | v i Y' =>
    link_coords at hw
    obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = k + 4 - 8 * t := ⟨(k + 4 - 8 * t).toNat, by omega⟩
    have hname : wireName t (k + 1, (Qubit.v i Y' : Qubit m T)) = j := by
      simp only [wireName]; omega
    rw [hname]
    have hj7 : j < 7 := by omega
    refine Or.inr ⟨by omega, ?_⟩
    have h1 : k % 8 = (j + 4) % 8 := by omega
    interval_cases j <;> table_entry [rowTableX, h1]
  | xa r X' Y' =>
    link_coords at hw
    rcases (by omega : k = 8 * r + 2 ∨ k = 8 * r + 4) with rfl | rfl
    · have hname : wireName t (8 * r + 2 + 1, (Qubit.xa r X' Y' : Qubit m T)) = 8 := by
        simp only [wireName]; omega
      rw [hname]
      refine Or.inr ⟨by omega, ?_⟩
      table_entry [rowTableX]
    · have hname : wireName t (8 * r + 4 + 1, (Qubit.xa r X' Y' : Qubit m T)) = 10 := by
        simp only [wireName]; omega
      rw [hname]
      refine Or.inr ⟨by omega, ?_⟩
      table_entry [rowTableX]
  | _ => link_coords at hw; omega

/-- Bounds for the wires with the link `(t, X, Y)`, `(t + 1, X, Y)`. -/
def timeTable (b : CheckBasis) (m : ℕ) (p h : ℝ) (Y : ℤ) : ℕ → ℝ
  | 1 => 15 * p
  | 2 => 10 * h
  | 3 => (if b = .Z ∧ Y = 0 then 10 else 4) * p
  | 4 => (if b = .X ∧ Y = 0 then 10 else 4) * p
  | 5 => (if b = .X ∧ Y = m then 10 else 4) * p
  | 6 => (if b = .Z ∧ Y = m then 10 else 4) * p
  | 7 => 10 * h + 15 * p
  | _ => 0

/-- The rate of a link in the time direction. -/
theorem rate_time_le {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (hm : 1 ≤ m) (t X Y : ℤ) :
    rate b m T p h s((t, X, Y), (t + 1, X, Y)) ≤ (52 * p + 20 * h) / 15 := by
  refine (rate_le_of_table hp hh t (timeTable b m p h Y) 8 (by table_nonneg [timeTable])
    (by cases b <;> wires_inj) ?_).trans
    (by cases b <;> table_sum [timeTable, reduceCtorEq, false_and, true_and, ite_false])
  intro k q hw
  cases q with
  | za r i Y' =>
    link_coords at hw
    by_cases hk : k < 8 * r
    · left
      have h1 : after b k (Qubit.za r i Y' : Qubit m T) = 0 := by
        simp only [after]
        rw [ite_eq_right (by omega), ite_eq_left hk]
      have h2 : before b (k + 1) (Qubit.za r i Y' : Qubit m T) = 0 := by
        simp only [before]
        rw [ite_eq_right (by omega)]
      simp [h1, h2]
    · obtain ⟨j, rfl⟩ : ∃ j, k = 8 * r + j := ⟨k - 8 * r, by omega⟩
      have hname : wireName t (8 * r + j + 1, (Qubit.za r i Y' : Qubit m T)) = j + 1 := by
        simp only [wireName]; omega
      rw [hname]
      have hj7 : j < 7 := by omega
      refine Or.inr ⟨by omega, ?_⟩
      cases b <;> interval_cases j <;> table_entry [timeTable]
  | _ => cases b <;> link_coords at hw <;> omega

/-! ### Links with a middle rate -/

/-- Bounds for the wires of a data qubit that waits in all steps with a small error. In the basis
`Z` these wires have the link `(t, X, Y)`, `(t, X, Y + 1)`, and in the basis `X` the link
`(t, X, Y)`, `(t, X + 1, Y)`. The number `c` is the rate after the last `CNOT` gate. -/
def waitTable (T : ℕ) (p h c : ℝ) (t : ℤ) : ℕ → ℝ
  | 1 => c * p
  | 2 => 10 * h + if t = T + 1 then 15 * p else 0
  | 3 => if t = 0 ∨ t = T + 1 then 0 else 10 * p
  | 4 => if t = T + 1 then 0 else if t = 0 then 15 * p else 10 * p
  | 5 => 10 * h + 4 * p
  | _ => 0

/-- Basis `Z`: the rate of a link parallel to the open boundaries in one time layer. -/
theorem rate_row_Z_le {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (t X Y : ℤ) :
    rate .Z m T p h s((t, X, Y), (t, X, Y + 1)) ≤ (28 * p + 20 * h) / 15 := by
  refine (rate_le_of_table hp hh t (waitTable T p h 4 t) 6 (by table_nonneg [waitTable])
    (by wires_inj) ?_).trans (by table_sum [waitTable])
  intro k q hw
  cases q with
  | v i Y' =>
    link_coords at hw
    obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = k + 3 - 8 * t := ⟨(k + 3 - 8 * t).toNat, by omega⟩
    have hname : wireName t (k + 1, (Qubit.v i Y' : Qubit m T)) = j + 1 := by
      simp only [wireName]; omega
    rw [hname]
    have hj5 : j < 5 := by omega
    refine Or.inr ⟨by omega, ?_⟩
    have h1 : k % 8 = (j + 5) % 8 := by omega
    interval_cases j <;> table_entry [waitTable, h1]
  | _ => link_coords at hw; omega

/-- Basis `X`: the rate of a link from one side to the other in one time layer. -/
theorem rate_space_X_le {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (t X Y : ℤ) :
    rate .X m T p h s((t, X, Y), (t, X + 1, Y)) ≤
      (if X = 0 ∨ X = m then 2 else 1) * ((28 * p + 20 * h) / 15) := by
  refine (rate_le_of_table hp hh t (waitTable T p h (if X = 0 then 10 else 4) t) 6
    (by table_nonneg [waitTable]) (by wires_inj) ?_).trans (by table_sum [waitTable])
  intro k q hw
  cases q with
  | h X' Y' =>
    link_coords at hw
    obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = k + 3 - 8 * t := ⟨(k + 3 - 8 * t).toNat, by omega⟩
    have hname : wireName t (k + 1, (Qubit.h X' Y' : Qubit m T)) = j + 1 := by
      simp only [wireName]; omega
    rw [hname]
    have hj5 : j < 5 := by omega
    refine Or.inr ⟨by omega, ?_⟩
    have h1 : k % 8 = (j + 5) % 8 := by omega
    interval_cases j <;> table_entry [waitTable, h1]
  | _ => link_coords at hw; omega

/-! ### Links with a small rate -/

/-- Bounds for the three wires of a data qubit in the middle of the `CNOT` steps. -/
def middleTable (p c c' c'' : ℝ) : ℕ → ℝ
  | 6 => c * p
  | 7 => c' * p
  | 8 => c'' * p
  | _ => 0

/-- Basis `Z`: the rate of a diagonal link parallel to the open boundaries. -/
theorem rate_rowDiag_Z_le {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (t X Y : ℤ) :
    rate .Z m T p h s((t, X, Y), (t + 1, X, Y + 1)) ≤ 16 * p / 15 := by
  refine (rate_le_of_table hp hh t (middleTable p 4 4 8) 9 (by table_nonneg [middleTable])
    (by wires_inj) ?_).trans
    (by simp only [sum_range_succ, range_zero, sum_empty, middleTable]; linarith)
  intro k q hw
  cases q with
  | v i Y' =>
    link_coords at hw
    obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = k - 2 - 8 * t := ⟨(k - 2 - 8 * t).toNat, by omega⟩
    have hname : wireName t (k + 1, (Qubit.v i Y' : Qubit m T)) = j + 6 := by
      simp only [wireName]; omega
    rw [hname]
    have hj3 : j < 3 := by omega
    refine Or.inr ⟨by omega, ?_⟩
    have h1 : k % 8 = (j + 2) % 8 := by omega
    interval_cases j <;> table_entry [middleTable, h1]
  | _ => link_coords at hw; omega

/-- Basis `X`: the rate of a diagonal link from one side to the other. At the closed sides the data
qubit waits in one of the `CNOT` steps. -/
theorem rate_spaceDiag_X_le {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (hm : 1 ≤ m) (t X Y : ℤ) :
    rate .X m T p h s((t, X, Y), (t + 1, X + 1, Y)) ≤
      (if X = 0 ∨ X = m then 2 else 1) * ((if Y = 0 ∨ Y = m then 22 else 16) * p / 15) := by
  refine (rate_le_of_table hp hh t (middleTable p (if X = m then 10 else 4)
    (if Y = m then 10 else 4) (if Y = 0 then 14 else 8)) 9 (by table_nonneg [middleTable])
    (by wires_inj) ?_).trans (by table_sum [middleTable])
  intro k q hw
  cases q with
  | h X' Y' =>
    link_coords at hw
    obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = k - 2 - 8 * t := ⟨(k - 2 - 8 * t).toNat, by omega⟩
    have hname : wireName t (k + 1, (Qubit.h X' Y' : Qubit m T)) = j + 6 := by
      simp only [wireName]; omega
    rw [hname]
    have hj3 : j < 3 := by omega
    refine Or.inr ⟨by omega, ?_⟩
    have h1 : k % 8 = (j + 2) % 8 := by omega
    interval_cases j <;> table_entry [middleTable, h1]
  | _ => link_coords at hw; omega

/-- Basis `Z`: the rate of the link `(t, X, Y)`, `(t + 1, X + 1, Y)`, one wire of a data qubit. -/
theorem rate_spaceDiag_Z_le {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (t X Y : ℤ) :
    rate .Z m T p h s((t, X, Y), (t + 1, X + 1, Y)) ≤
      (if X = 0 ∨ X = m then 2 else 1) * (8 * p / 15) := by
  refine (rate_le_of_table hp hh t (middleTable p 0 (if X = m then 14 else 8) 0) 8
    (by table_nonneg [middleTable]) (by wires_inj) ?_).trans (by table_sum [middleTable])
  intro k q hw
  cases q with
  | h X' Y' =>
    link_coords at hw
    have hname : wireName t (k + 1, (Qubit.h X' Y' : Qubit m T)) = 7 := by
      simp only [wireName]; omega
    rw [hname]
    refine Or.inr ⟨by omega, ?_⟩
    have h1 : k % 8 = 3 := by omega
    table_entry [middleTable, h1]
  | _ => link_coords at hw; omega

/-- Basis `X`: the rate of the link `(t, X, Y)`, `(t + 1, X, Y + 1)`, one wire of a data qubit. -/
theorem rate_rowDiag_X_le {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (t X Y : ℤ) :
    rate .X m T p h s((t, X, Y), (t + 1, X, Y + 1)) ≤ 8 * p / 15 := by
  refine (rate_le_of_table hp hh t (middleTable p 0 8 0) 8 (by table_nonneg [middleTable])
    (by wires_inj) ?_).trans
    (by simp only [sum_range_succ, range_zero, sum_empty, middleTable]; linarith)
  intro k q hw
  cases q with
  | v X' Y' =>
    link_coords at hw
    have hname : wireName t (k + 1, (Qubit.v X' Y' : Qubit m T)) = 7 := by
      simp only [wireName]; omega
    rw [hname]
    refine Or.inr ⟨by omega, ?_⟩
    have h1 : k % 8 = 3 := by omega
    table_entry [middleTable, h1]
  | _ => link_coords at hw; omega

/-- The bound for the one wire of an ancilla with a link that changes all three coordinates. -/
def ancillaTable (p c : ℝ) : ℕ → ℝ
  | 9 => c * p
  | _ => 0

/-- Basis `Z`: the rate of the link `(t, X, Y)`, `(t + 1, X - 1, Y + 1)`, one wire of an
ancilla. -/
theorem rate_antiDiag_Z_le {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (t X Y : ℤ) :
    rate .Z m T p h s((t, X, Y), (t + 1, X - 1, Y + 1)) ≤
      (if X = 1 ∨ X = m + 1 then 2 else 1) * (8 * p / 15) := by
  refine (rate_le_of_table hp hh t (ancillaTable p (if X = 1 then 14 else 8)) 10
    (by table_nonneg [ancillaTable]) (by wires_inj) ?_).trans (by table_sum [ancillaTable])
  intro k q hw
  cases q with
  | xa r X' Y' =>
    link_coords at hw
    obtain rfl : k = 8 * r + 3 := by omega
    have hname : wireName t (8 * r + 3 + 1, (Qubit.xa r X' Y' : Qubit m T)) = 9 := by
      simp only [wireName]; omega
    rw [hname]
    refine Or.inr ⟨by omega, ?_⟩
    table_entry [ancillaTable]
  | _ => link_coords at hw; omega

/-- Basis `X`: the rate of the link `(t, X, Y)`, `(t + 1, X + 1, Y - 1)`, one wire of an
ancilla. -/
theorem rate_antiDiag_X_le {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (t X Y : ℤ) :
    rate .X m T p h s((t, X, Y), (t + 1, X + 1, Y - 1)) ≤ 8 * p / 15 := by
  refine (rate_le_of_table hp hh t (ancillaTable p 8) 10 (by table_nonneg [ancillaTable])
    (by wires_inj) ?_).trans
    (by simp only [sum_range_succ, range_zero, sum_empty, ancillaTable]; linarith)
  intro k q hw
  cases q with
  | xa r X' Y' =>
    link_coords at hw
    obtain rfl : k = 8 * r + 3 := by omega
    have hname : wireName t (8 * r + 3 + 1, (Qubit.xa r X' Y' : Qubit m T)) = 9 := by
      simp only [wireName]; omega
    rw [hname]
    refine Or.inr ⟨by omega, ?_⟩
    table_entry [ancillaTable]
  | _ => link_coords at hw; omega

end FowlerCircuit
