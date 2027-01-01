/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Clocks.Products

/-!
# The actual interactions of a direct Pauli clock

On a computational-basis branch of the control register, the data
operation is a time-ordered product of one-site Pauli letters. A
missing incidence contributes identity. If the controls of a check
hold a repeated bit, the binary coordinates of this product are the
same as for the product of selected whole checks.
-/

open Finset GenPauli

namespace PauliReadout

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {a : κ → ℕ} {d : ℕ} {M : κ → Pauli ι}

/-- One of `I,X,Y,Z`, with the conventional Hermitian sign.
The sign of the full check is accounted for separately. -/
def letter (P : Pauli ι) (i : ι) : Pauli ι :=
  ⟨Pi.single i (P.x i), Pi.single i (P.z i),
    if P.x i = 1 ∧ P.z i = 1 then 1 else 0⟩

omit [Fintype ι] in
theorem letter_cases (P : Pauli ι) (i : ι) :
    letter P i = 1 ∨ letter P i = X i ∨ letter P i = Pauli.Y i ∨ letter P i = Z i := by
  rcases F2.eq_zero_or_eq_one (P.x i) with hx | hx <;>
    rcases F2.eq_zero_or_eq_one (P.z i) with hz | hz
  · left; ext <;> simp [letter, hx, hz]
  · right; right; right; ext <;> simp [letter, hx, hz]
  · right; left; ext <;> simp [letter, hx, hz]
  · right; right; left; ext <;> simp [letter, hx, hz]

theorem letter_of_absent {P : Pauli ι} {i : ι} (hi : i ∉ P.support) : letter P i = 1 := by
  simp only [GenPauli.mem_support, not_or, not_not] at hi
  ext <;> simp [letter, hi.1, hi.2]

theorem letter_dot (P Q : Pauli ι) (i l : ι) :
    (letter P i).z ⬝ᵥ (letter Q l).x =
      if l = i then P.z i * Q.x i else 0 := by
  by_cases h : l = i
  · simp [h, letter]
  simp [letter, h]

/-- A controlled operation on a fixed control branch. -/
def select (P : Pauli ι) (b : F2) : Pauli ι := if b = 1 then P else 1

omit [Fintype ι] in
theorem letter_select (P : Pauli ι) (b : F2) (i : ι) :
    select (letter P i) b = letter (select P b) i := by
  unfold select
  split
  · rfl
  symm
  ext <;> simp [letter]

omit [Fintype ι] [DecidableEq ι] in
theorem selected_x (P : Pauli ι) (b : F2) (i : ι) :
    (select P b).x i = b * P.x i := by
  rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> simp [select]

omit [Fintype ι] [DecidableEq ι] in
theorem selected_z (P : Pauli ι) (b : F2) (i : ι) :
    (select P b).z i = b * P.z i := by
  rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> simp [select]

/-- Physical control wires indexed by check and local copy. -/
abbrev Wires (a : κ → ℕ) := Σ j, Fin (a j)

/-- A computational basis word constant within each control group. -/
def copies (a : κ → ℕ) (b : κ → F2) : Wires a → F2 := fun v => b v.1

omit [Fintype κ] in
theorem copies_injective (ha : ∀ j, 0 < a j) : Function.Injective (copies a) :=
  fun _ _ he => funext fun j => congrFun he ⟨j, ⟨0, ha j⟩⟩

namespace Schedule

/-- Interaction time of each factor, with irrelevant entries at
identity positions. -/
def tick (s : Schedule M a d) (e : κ × ι) := (s.link e.1 e.2).2

/-- Physical control used at that interaction. -/
def wire (s : Schedule M a d) (e : κ × ι) : Wires a := ⟨e.1, (s.link e.1 e.2).1⟩

/-- At equal times, nontrivial gates cannot share the same site. -/
theorem no_tie (s : Schedule M a d) {j k : κ} {i : ι} (hne : j ≠ k)
    (ht : s.tick (j, i) = s.tick (k, i)) :
    i ∉ (M j).support ∨ i ∉ (M k).support := by
  by_contra! hh
  exact hne (s.data i (mem_rows.mpr hh.1) (mem_rows.mpr hh.2) ht)

/-- The actual time-ordered product on branch `c`. Every nontrivial
factor is controlled by one physical wire and acts on one data site. -/
noncomputable def run (s : Schedule M a d) (c : Wires a → F2) :=
  ((order s.tick).map (fun e => select (letter (M e.1) e.2) (c (s.wire e)))).prod

theorem run_copies (s : Schedule M a d) (b : κ → F2) :
    s.run (copies a b) =
      ((order s.tick).map (fun e => letter (select (M e.1) (b e.1)) e.2)).prod := by
  simp only [run, copies, wire, letter_select]

theorem run_coordinates {r : ℕ} {M : Fin r → Pauli ι} {a : Fin r → ℕ}
    (s : Schedule M a d) (b : Fin r → F2) :
    (s.run (copies a b)).x = (serial (fun j => select (M j) (b j))).x ∧
    (s.run (copies a b)).z = (serial (fun j => select (M j) (b j))).z := by
  let P := fun j => select (M j) (b j)
  have hh := coordinates (fun e => letter (P e.1) e.2) (order_nodup s.tick)
  rw [order_all] at hh
  simp only [Fintype.sum_prod_type, letter, univ_sum_single] at hh
  rw [run_copies, (serial_coordinates P).1, (serial_coordinates P).2]
  exact hh

end Schedule

end PauliReadout
