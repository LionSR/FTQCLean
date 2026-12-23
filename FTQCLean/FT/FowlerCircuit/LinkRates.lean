/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FowlerCircuit.Rates

/-!
# The rates of the links of Fowler's circuit

The rate of a link of the matching graph is the sum of the rates of the wires with this link. The
noise has strength `h` in the two steps of a round with Hadamard gates and strength `p` in all other
steps. For `h = p` this is the circuit-level depolarizing noise of the eight-step circuit. For
`h = 0` it is the noise of the six-step circuit that prepares and measures the `X`-check ancillas in
the `X` basis.

| direction `(t, X, Y)` | bound, in units of `1/15` |
|---|---|
| `(0, 1, 0)`, `(1, 0, 0)` | `52 p + 20 h` |
| `(0, 0, 1)` | `28 p + 20 h` |
| `(1, 0, 1)` | `16 p` |
| `(1, -1, 1)`, `(1, 1, 0)` | `8 p` |

The bounds hold for all links off the boundaries `X = 0` and `X = m + 1`; there, waiting qubits can
raise the rate, but at most to twice these values (`rate_space_le`,
`rate_spaceDiag_le`, `rate_antiDiag_le`).

Fowler (`1206.0800v2`, p. 3) bounds every line by `14 p / 5 = 42 p / 15` for the printed circuit.
The table has larger values; see `docs/paper-gaps/fowler_line_rates.tex`.
-/

open Finset

namespace FowlerCircuit

variable {m T : ℕ}

/-- The rate of a link: the sum of the probabilities of the faults that act on it. -/
noncomputable def rate (m T : ℕ) (p h : ℝ) (e : Sym2 (ℤ × ℤ × ℤ)) : ℝ :=
  linkRate (matchingGraph m T).lab ((circuit m T).faultRate (strength p h)) e

/-- Names for the wires of a link near the time `t`. Steps count from the start of round `t` minus
three for data qubits and from the start of the round for `Z`-check ancillas, where the wires before
the preparation have names from `100` on; the wires of an `X`-check ancilla start at `8`. -/
def wireName (t : ℤ) : ℕ × Qubit m T → ℕ
  | (n, .h _ _) | (n, .v _ _) => (n + 3 - 8 * t).toNat
  | (n, .za r _ _) => n - 8 * r + 100 * (8 * r - n)
  | (n, .xa r _ _) => 8 + (n - (8 * r + 3))

/-- **Rates from a table.** If the wires of a link have different names,
    then its rate is at most the
sum of the bounds for the named wires. -/
theorem rate_le_of_table {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) {e : Sym2 (ℤ × ℤ × ℤ)} (t : ℤ)
    (tab : ℕ → ℝ) (K : ℕ) (htab : ∀ k < K, 0 ≤ tab k)
    (hinj : ∀ w w' : ℕ × Qubit m T, link w.1 w.2 = some e → link w'.1 w'.2 = some e →
      wireName t w = wireName t w' → w = w')
    (hle : ∀ n (q : Qubit m T), link (n + 1) q = some e →
      strength p h n * after n q + strength p h (n + 1) * before (n + 1) q ≤ 0 ∨
      wireName t (n + 1, q) < K ∧ strength p h n * after n q +
        strength p h (n + 1) * before (n + 1) q ≤ tab (wireName t (n + 1, q))) :
    rate m T p h e ≤ (∑ k ∈ range K, tab k) / 15 := by
  rw [sum_div]
  refine linkRate_bind_le ((circuit m T).faultRate_nonneg (strength_nonneg hp hh)) (wireName t)
    (range K) (fun k => tab k / 15) (fun k hk => div_nonneg (htab k (mem_range.1 hk)) (by norm_num))
    hinj ?_
  rintro ⟨n, q⟩ hw
  change wireRate p h n q ≤ 0 ∨ _ ∧ wireRate p h n q ≤ _
  obtain rfl | ⟨k, rfl⟩ : n = 0 ∨ ∃ k, n = k + 1 := by cases n <;> simp
  · exact Or.inl (wireRate_zero_le hp hh q)
  have hr := wireRate_succ_le hp hh k q
  rcases hle k q hw with h0 | ⟨h1, h2⟩
  · exact Or.inl (hr.trans (div_nonpos_of_nonpos_of_nonneg h0 (by norm_num)))
  · exact Or.inr ⟨mem_range.2 h1, hr.trans (div_le_div_of_nonneg_right h2 (by norm_num))⟩

theorem link_xa_eq_some {n : ℕ} {r : Fin (T + 1)} {X : Fin (m + 1)} {Y : Fin m}
    {e : Sym2 (ℤ × ℤ × ℤ)} : link n (.xa r X Y) = some e ↔
      n = 8 * r + 3 ∧ (s(((r : ℕ), (X : ℕ), (Y : ℕ)), ((r : ℕ), (X : ℕ) + 1,
          (Y : ℕ))) : Sym2 (ℤ × ℤ × ℤ)) = e ∨
      n = 8 * r + 4 ∧ (s(((r : ℕ), (X : ℕ) + 1, (Y : ℕ)), ((r : ℕ) + 1, (X : ℕ),
          (Y : ℕ) + 1)) : Sym2 (ℤ × ℤ × ℤ)) = e ∨
      n = 8 * r + 5 ∧
        (s(((r : ℕ) + 1, (X : ℕ), (Y : ℕ) + 1), ((r : ℕ) + 1, (X : ℕ) + 1,
            (Y : ℕ) + 1)) : Sym2 (ℤ × ℤ × ℤ)) = e := by
  simp only [link]
  split_ifs with h3 h4 h5
  · simp [h3]
  · simp [h4]
  · simp [h5]
  · simp [h3, h4, h5]

theorem link_h_eq_some {n : ℕ} {X Y : Fin (m + 1)} {e : Sym2 (ℤ × ℤ × ℤ)} :
    link n (.h X Y : Qubit m T) = some e ↔ n ≤ 8 * T + 7 ∧
      (s((((n + 3) / 8 : ℕ), (X : ℕ), (Y : ℕ)), (((n + 4) / 8 : ℕ), (X : ℕ) + 1,
          (Y : ℕ))) : Sym2 (ℤ × ℤ × ℤ)) = e := by
  simp only [link, Option.ite_none_right_eq_some, Option.some.injEq]

theorem link_v_eq_some {n : ℕ} {i Y : Fin m} {e : Sym2 (ℤ × ℤ × ℤ)} :
    link n (.v i Y : Qubit m T) = some e ↔ n ≤ 8 * T + 7 ∧
      (s((((n + 2) / 8 : ℕ), (i : ℕ) + 1, (Y : ℕ)),
        (((n + 5) / 8 : ℕ), (i : ℕ) + 1, (Y : ℕ) + 1)) : Sym2 (ℤ × ℤ × ℤ)) = e := by
  simp only [link, Option.ite_none_right_eq_some, Option.some.injEq]

theorem link_za_eq_some {n : ℕ} {r : Fin (T + 1)} {i : Fin m} {Y : Fin (m + 1)}
    {e : Sym2 (ℤ × ℤ × ℤ)} : link n (.za r i Y) = some e ↔ n ≤ 8 * r + 7 ∧
      (s(((r : ℕ), (i : ℕ) + 1, (Y : ℕ)), ((r : ℕ) + 1, (i : ℕ) + 1,
          (Y : ℕ))) : Sym2 (ℤ × ℤ × ℤ)) = e := by
  simp only [link, Option.ite_none_right_eq_some, Option.some.injEq]

/-- Coordinates of the ends of a link. -/
local macro "link_coords" "at" hs:(ppSpace colGt ident)+ : tactic =>
  `(tactic| simp only [link_h_eq_some, link_v_eq_some, link_za_eq_some, link_xa_eq_some,
    Sym2.eq_iff, Prod.mk.injEq] at $hs*)

/-- Two wires with the same link and the same name are equal. -/
local macro "wires_inj" : tactic =>
  `(tactic| (
    rintro ⟨n, q⟩ ⟨n', q'⟩ hw hw' hφ
    cases q <;> cases q' <;> link_coords at hw hw' <;>
      simp only [wireName, Prod.mk.injEq, Qubit.h.injEq, Qubit.v.injEq, Qubit.xa.injEq,
        Qubit.za.injEq, reduceCtorEq, Fin.ext_iff, and_false] at hφ ⊢ <;> omega))

/-- Bounds for the wires with the link `(t, X, Y)`, `(t, X + 1, Y)`. -/
def spaceTable (m T : ℕ) (p h : ℝ) (t X Y : ℤ) : ℕ → ℝ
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

/-- The rate of a link from one side to the other in one time layer. -/
theorem rate_space_le {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (hm : 1 ≤ m) (t X Y : ℤ) :
    rate m T p h s((t, X, Y), (t, X + 1, Y)) ≤
      (if X = 0 ∨ X = m then 2 else 1) * ((52 * p + 20 * h) / 15) := by
  refine (rate_le_of_table hp hh t (spaceTable m T p h t X Y) 11 ?_ (by wires_inj) ?_).trans ?_
  · intro k hk
    interval_cases k <;> simp only [spaceTable] <;> (try split_ifs) <;> positivity
  · intro k q hw
    cases q with
    | h X' Y' =>
      link_coords at hw
      refine Or.inr ?_
      obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = k + 4 - 8 * t := ⟨(k + 4 - 8 * t).toNat, by omega⟩
      have hname : wireName t (k + 1, (Qubit.h X' Y' : Qubit m T)) = j := by
        simp only [wireName]; omega
      rw [hname]
      have hj7 : j < 7 := by omega
      refine ⟨by omega, ?_⟩
      have h1 : k % 8 = (j + 4) % 8 := by omega
      have h2 : (k + 1) % 8 = (j + 5) % 8 := by omega
      interval_cases j <;> norm_num [after, before, strength, spaceTable, h1, h2,
        -Fin.val_eq_zero_iff] <;>
        split_ifs <;> first | (exfalso; omega) | linarith
    | v i Y' => link_coords at hw; omega
    | za r i Y' => link_coords at hw; omega
    | xa r X' Y' =>
      link_coords at hw
      refine Or.inr ?_
      rcases (by omega : k = 8 * r + 2 ∨ k = 8 * r + 4) with rfl | rfl
      · have hname : wireName t (8 * r + 2 + 1, (Qubit.xa r X' Y' : Qubit m T)) = 8 := by
          simp only [wireName]; omega
        rw [hname]
        refine ⟨by omega, ?_⟩
        norm_num [after, before, strength, spaceTable, Nat.add_mod,
          -Fin.val_eq_zero_iff]
        split_ifs <;> first | (exfalso; omega) | linarith
      · have hname : wireName t (8 * r + 4 + 1, (Qubit.xa r X' Y' : Qubit m T)) = 10 := by
          simp only [wireName]; omega
        rw [hname]
        refine ⟨by omega, ?_⟩
        norm_num [after, before, strength, spaceTable, Nat.add_mod,
          -Fin.val_eq_zero_iff]
        split_ifs <;> first | (exfalso; omega) | linarith
  · simp only [sum_range_succ, range_zero, sum_empty, spaceTable]
    split_ifs <;> first | (exfalso; omega) | linarith

/-- Bounds for the wires with the link `(t, X, Y)`, `(t + 1, X, Y)`. -/
def timeTable (m : ℕ) (p h : ℝ) (Y : ℤ) : ℕ → ℝ
  | 1 => 15 * p
  | 2 => 10 * h
  | 3 => (if Y = 0 then 10 else 4) * p
  | 4 | 5 => 4 * p
  | 6 => (if Y = m then 10 else 4) * p
  | 7 => 10 * h + 15 * p
  | _ => 0

/-- The rate of a link in the time direction. -/
theorem rate_time_le {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (hm : 1 ≤ m) (t X Y : ℤ) :
    rate m T p h s((t, X, Y), (t + 1, X, Y)) ≤ (52 * p + 20 * h) / 15 := by
  refine (rate_le_of_table hp hh t (timeTable m p h Y) 8 ?_ (by wires_inj) ?_).trans ?_
  · intro k hk
    interval_cases k <;> simp only [timeTable] <;> (try split_ifs) <;> positivity
  · intro k q hw
    cases q with
    | za r i Y' =>
      link_coords at hw
      by_cases hk : k < 8 * r
      · left
        have h1 : after k (Qubit.za r i Y' : Qubit m T) = 0 := by
          simp only [after]
          rw [ite_eq_right (by omega), ite_eq_left hk]
        have h2 : before (k + 1) (Qubit.za r i Y' : Qubit m T) = 0 := by
          simp only [before]
          rw [ite_eq_right (by omega)]
        simp [h1, h2]
      · obtain ⟨j, rfl⟩ : ∃ j, k = 8 * r + j := ⟨k - 8 * r, by omega⟩
        have hname : wireName t (8 * r + j + 1, (Qubit.za r i Y' : Qubit m T)) = j + 1 := by
          simp only [wireName]; omega
        rw [hname]
        have hj7 : j < 7 := by omega
        refine Or.inr ⟨by omega, ?_⟩
        interval_cases j <;> norm_num [after, before, strength, timeTable, Nat.add_mod,
          -Fin.val_eq_zero_iff] <;>
          (try split_ifs) <;> first | (exfalso; omega) | linarith
    | _ => link_coords at hw; omega
  · simp only [sum_range_succ, range_zero, sum_empty, timeTable]
    split_ifs <;> first | (exfalso; omega) | linarith

/-- Bounds for the wires with the link `(t, X, Y)`, `(t, X, Y + 1)`. -/
def rowTable (T : ℕ) (p h : ℝ) (t : ℤ) : ℕ → ℝ
  | 1 => 4 * p
  | 2 => 10 * h + if t = T + 1 then 15 * p else 0
  | 3 => if t = 0 ∨ t = T + 1 then 0 else 10 * p
  | 4 => if t = T + 1 then 0 else if t = 0 then 15 * p else 10 * p
  | 5 => 10 * h + 4 * p
  | _ => 0

/-- The rate of a link parallel to the boundaries. -/
theorem rate_row_le {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (t X Y : ℤ) :
    rate m T p h s((t, X, Y), (t, X, Y + 1)) ≤ (28 * p + 20 * h) / 15 := by
  refine (rate_le_of_table hp hh t (rowTable T p h t) 6 ?_ (by wires_inj) ?_).trans ?_
  · intro k hk
    interval_cases k <;> simp only [rowTable] <;> (try split_ifs) <;> positivity
  · intro k q hw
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
      have h2 : (k + 1) % 8 = (j + 6) % 8 := by omega
      interval_cases j <;> norm_num [after, before, strength, rowTable, h1, h2] <;>
        split_ifs <;> first | (exfalso; omega) | linarith
    | _ => link_coords at hw; omega
  · simp only [sum_range_succ, range_zero, sum_empty, rowTable]
    split_ifs <;> first | (exfalso; omega) | linarith

/-- Bounds for the wires with the link `(t, X, Y)`, `(t + 1, X, Y + 1)`. -/
def rowDiagTable (p : ℝ) : ℕ → ℝ
  | 6 | 7 => 4 * p
  | 8 => 8 * p
  | _ => 0

/-- The rate of a diagonal link parallel to the boundaries. -/
theorem rate_rowDiag_le {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (t X Y : ℤ) :
    rate m T p h s((t, X, Y), (t + 1, X, Y + 1)) ≤ 16 * p / 15 := by
  refine (rate_le_of_table hp hh t (rowDiagTable p) 9 ?_ (by wires_inj) ?_).trans ?_
  · intro k hk
    interval_cases k <;> simp only [rowDiagTable] <;> positivity
  · intro k q hw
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
      have h2 : (k + 1) % 8 = (j + 3) % 8 := by omega
      interval_cases j <;> norm_num [after, before, strength, rowDiagTable, h1, h2] <;>
        split_ifs <;> first | (exfalso; omega) | linarith
    | _ => link_coords at hw; omega
  · simp only [sum_range_succ, range_zero, sum_empty, rowDiagTable]
    linarith

/-- The rate of the link `(t, X, Y)`, `(t + 1, X + 1, Y)`: one wire of a data qubit. -/
theorem rate_spaceDiag_le {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (t X Y : ℤ) :
    rate m T p h s((t, X, Y), (t + 1, X + 1, Y)) ≤
      (if X = 0 ∨ X = m then 2 else 1) * (8 * p / 15) := by
  refine (rate_le_of_table hp hh t
    (fun k => if k = 7 then (if X = m then 14 else 8) * p else 0) 8 ?_ (by wires_inj) ?_).trans ?_
  · intro k hk
    split_ifs <;> positivity
  · intro k q hw
    cases q with
    | h X' Y' =>
      link_coords at hw
      have hname : wireName t (k + 1, (Qubit.h X' Y' : Qubit m T)) = 7 := by
        simp only [wireName]; omega
      rw [hname]
      refine Or.inr ⟨by omega, ?_⟩
      have h1 : k % 8 = 3 := by omega
      have h2 : (k + 1) % 8 = 4 := by omega
      norm_num [after, before, strength, h1, h2, -Fin.val_eq_zero_iff]
      split_ifs <;> first | (exfalso; omega) | linarith
    | _ => link_coords at hw; omega
  · rw [sum_ite_eq' (range 8) 7, ite_eq_left (by simp)]
    split_ifs <;> first | (exfalso; omega) | linarith

/-- The rate of the link `(t, X, Y)`, `(t + 1, X - 1, Y + 1)`: one wire of an ancilla. -/
theorem rate_antiDiag_le {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (t X Y : ℤ) :
    rate m T p h s((t, X, Y), (t + 1, X - 1, Y + 1)) ≤
      (if X = 1 ∨ X = m + 1 then 2 else 1) * (8 * p / 15) := by
  refine (rate_le_of_table hp hh t
    (fun k => if k = 9 then (if X = 1 then 14 else 8) * p else 0) 10 ?_ (by wires_inj) ?_).trans ?_
  · intro k hk
    split_ifs <;> positivity
  · intro k q hw
    cases q with
    | xa r X' Y' =>
      link_coords at hw
      obtain rfl : k = 8 * r + 3 := by omega
      have hname : wireName t (8 * r + 3 + 1, (Qubit.xa r X' Y' : Qubit m T)) = 9 := by
        simp only [wireName]; omega
      rw [hname]
      refine Or.inr ⟨by omega, ?_⟩
      norm_num [after, before, strength, Nat.add_mod, -Fin.val_eq_zero_iff]
      split_ifs <;> first | (exfalso; omega) | linarith
    | _ => link_coords at hw; omega
  · rw [sum_ite_eq' (range 10) 9, ite_eq_left (by simp)]
    split_ifs <;> first | (exfalso; omega) | linarith

end FowlerCircuit
