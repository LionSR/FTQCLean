/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Resolution

/-!
# The Tseitin transformation

Every propositional formula `φ` over variables `V` is turned into a 3-CNF over the variables
`V ⊕ Form V`: each subformula `ψ` gets a fresh variable `⟦ψ⟧ = inr ψ`, constrained by at most
three clauses of width at most three to equal the gate applied to its children's variables.
Asserting `⟦φ⟧` gives the CNF `Tseitin.cnf φ`.

* `Tseitin.defs_sound`: any model of the definitional clauses evaluates every gate correctly,
  `a ⟦ψ⟧ = eval (a ∘ inl) ψ`.
* `Tseitin.satF_ext`: conversely, every assignment `b` of the original variables extends to a
  model of the definitional clauses (set `⟦ψ⟧ := eval b ψ`).
* `Tseitin.equisat`: `cnf φ` is satisfiable iff `φ` is.
* `Tseitin.card_defs_le`, `Tseitin.card_clause_le`: the CNF has at most `3 · size φ` clauses,
  each of at most three literals — so SAT reduces to 3-SAT in linear time.

## References

* G. S. Tseitin, *On the complexity of derivation in propositional calculus*, in *Studies in
  Constructive Mathematics and Mathematical Logic II* (1968), 115–125.
-/

namespace Tseitin

open Finset Resolution

/-- Propositional formulas. -/
inductive Form (V : Type*)
  | var : V → Form V
  | not : Form V → Form V
  | and : Form V → Form V → Form V
  | or : Form V → Form V → Form V
  deriving DecidableEq

variable {V : Type*} [DecidableEq V]

/-- Evaluation. -/
def eval (b : V → Bool) : Form V → Bool
  | .var x => b x
  | .not φ => !eval b φ
  | .and φ ψ => eval b φ && eval b ψ
  | .or φ ψ => eval b φ || eval b ψ

/-- The number of gates. -/
def size : Form V → ℕ
  | .var _ => 1
  | .not φ => size φ + 1
  | .and φ ψ => size φ + size ψ + 1
  | .or φ ψ => size φ + size ψ + 1

/-- The fresh variable of a subformula. -/
abbrev v (φ : Form V) : V ⊕ Form V := Sum.inr φ

/-- The definitional clauses. -/
def defs : Form V → Finset (Finset ((V ⊕ Form V) × Bool))
  | .var x => {{(v (.var x), false), (Sum.inl x, true)}, {(v (.var x), true), (Sum.inl x, false)}}
  | .not φ => defs φ ∪ {{(v (.not φ), false), (v φ, false)}, {(v (.not φ), true), (v φ, true)}}
  | .and φ ψ => defs φ ∪ defs ψ ∪
      {{(v (.and φ ψ), false), (v φ, true)}, {(v (.and φ ψ), false), (v ψ, true)},
        {(v (.and φ ψ), true), (v φ, false), (v ψ, false)}}
  | .or φ ψ => defs φ ∪ defs ψ ∪
      {{(v (.or φ ψ), true), (v φ, false)}, {(v (.or φ ψ), true), (v ψ, false)},
        {(v (.or φ ψ), false), (v φ, true), (v ψ, true)}}

/-- The Tseitin CNF of `φ`. -/
def cnf (φ : Form V) : Finset (Finset ((V ⊕ Form V) × Bool)) := insert {(v φ, true)} (defs φ)

/-- **Models of the definitional clauses compute every gate.** -/
theorem defs_sound (a : V ⊕ Form V → Bool) :
    ∀ φ : Form V, SatF a (defs φ) → a (v φ) = eval (a ∘ Sum.inl) φ := by
  intro φ
  induction φ with
  | var x =>
    intro h
    have h1 := h {(v (.var x), false), (Sum.inl x, true)} (by simp [defs])
    have h2 := h {(v (.var x), true), (Sum.inl x, false)} (by simp [defs])
    simp only [SatC, mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left] at h1 h2
    simp only [eval, Function.comp]
    cases hx : a (Sum.inl x) <;> cases hv : a (v (.var x)) <;> simp_all
  | not φ ih =>
    intro h
    have ih := ih fun C hC => h C (by simp [defs, hC])
    have h1 := h {(v (.not φ), false), (v φ, false)} (by simp [defs])
    have h2 := h {(v (.not φ), true), (v φ, true)} (by simp [defs])
    simp only [SatC, mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left] at h1 h2
    simp only [eval]
    rw [← ih]
    cases hx : a (v φ) <;> cases hv : a (v (.not φ)) <;> simp_all
  | and φ ψ ihφ ihψ =>
    intro h
    have ihφ := ihφ fun C hC => h C (by simp [defs, hC])
    have ihψ := ihψ fun C hC => h C (by simp [defs, hC])
    have h1 := h {(v (.and φ ψ), false), (v φ, true)} (by simp [defs])
    have h2 := h {(v (.and φ ψ), false), (v ψ, true)} (by simp [defs])
    have h3 := h {(v (.and φ ψ), true), (v φ, false), (v ψ, false)} (by simp [defs])
    simp only [SatC, mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left] at h1 h2 h3
    simp only [eval]
    rw [← ihφ, ← ihψ]
    cases hx : a (v φ) <;> cases hy : a (v ψ) <;> cases hv : a (v (.and φ ψ)) <;> simp_all
  | or φ ψ ihφ ihψ =>
    intro h
    have ihφ := ihφ fun C hC => h C (by simp [defs, hC])
    have ihψ := ihψ fun C hC => h C (by simp [defs, hC])
    have h1 := h {(v (.or φ ψ), true), (v φ, false)} (by simp [defs])
    have h2 := h {(v (.or φ ψ), true), (v ψ, false)} (by simp [defs])
    have h3 := h {(v (.or φ ψ), false), (v φ, true), (v ψ, true)} (by simp [defs])
    simp only [SatC, mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left] at h1 h2 h3
    simp only [eval]
    rw [← ihφ, ← ihψ]
    cases hx : a (v φ) <;> cases hy : a (v ψ) <;> cases hv : a (v (.or φ ψ)) <;> simp_all

/-- The canonical extension of an assignment. -/
def ext (b : V → Bool) : V ⊕ Form V → Bool
  | Sum.inl x => b x
  | Sum.inr φ => eval b φ

/-- **Every assignment extends to a model of the definitional clauses.** -/
theorem satF_ext (b : V → Bool) : ∀ φ : Form V, SatF (ext b) (defs φ) := by
  intro φ
  induction φ with
  | var x =>
    intro C hC
    simp only [defs, mem_insert, mem_singleton] at hC
    rcases hC with rfl | rfl <;> cases hx : b x <;> simp [SatC, ext, eval, hx]
  | not φ ih =>
    intro C hC
    simp only [defs, mem_union, mem_insert, mem_singleton] at hC
    rcases hC with hC | rfl | rfl
    · exact ih C hC
    all_goals cases hx : eval b φ <;> simp [SatC, ext, eval, hx]
  | and φ ψ ihφ ihψ =>
    intro C hC
    simp only [defs, mem_union, mem_insert, mem_singleton] at hC
    rcases hC with (hC | hC) | rfl | rfl | rfl
    · exact ihφ C hC
    · exact ihψ C hC
    all_goals cases hx : eval b φ <;> cases hy : eval b ψ <;> simp [SatC, ext, eval, hx, hy]
  | or φ ψ ihφ ihψ =>
    intro C hC
    simp only [defs, mem_union, mem_insert, mem_singleton] at hC
    rcases hC with (hC | hC) | rfl | rfl | rfl
    · exact ihφ C hC
    · exact ihψ C hC
    all_goals cases hx : eval b φ <;> cases hy : eval b ψ <;> simp [SatC, ext, eval, hx, hy]

/-- **The Tseitin CNF is equisatisfiable with the formula.** -/
theorem equisat (φ : Form V) : (∃ a, SatF a (cnf φ)) ↔ ∃ b, eval b φ = true := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a ∘ Sum.inl, ?_⟩
    rw [← defs_sound a φ fun C hC => ha C (mem_insert_of_mem hC)]
    have := ha _ (mem_insert_self _ _)
    simpa [SatC] using this
  · rintro ⟨b, hb⟩
    refine ⟨ext b, fun C hC => ?_⟩
    rcases mem_insert.1 hC with rfl | hC
    · simp [SatC, ext, hb]
    · exact satF_ext b φ C hC

/-- **Linear size**: at most three clauses per gate. -/
theorem card_defs_le : ∀ φ : Form V, #(defs φ) ≤ 3 * size φ
  | .var x => by
    simp only [defs, size]
    exact (card_insert_le _ _).trans (by simp)
  | .not φ => by
    simp only [defs, size]
    have := card_defs_le φ
    have := card_union_le (defs φ) {{(v (.not φ), false), (v φ, false)},
      {(v (.not φ), true), (v φ, true)}}
    have : #({{(v (.not φ), false), (v φ, false)}, {(v (.not φ), true), (v φ, true)}} :
      Finset (Finset ((V ⊕ Form V) × Bool))) ≤ 2 := card_le_two
    omega
  | .and φ ψ => by
    simp only [defs, size]
    have := card_defs_le φ
    have := card_defs_le ψ
    have h1 := card_union_le (defs φ ∪ defs ψ) {{(v (.and φ ψ), false), (v φ, true)},
      {(v (.and φ ψ), false), (v ψ, true)}, {(v (.and φ ψ), true), (v φ, false), (v ψ, false)}}
    have h2 := card_union_le (defs φ) (defs ψ)
    have h3 : #({{(v (.and φ ψ), false), (v φ, true)}, {(v (.and φ ψ), false), (v ψ, true)},
      {(v (.and φ ψ), true), (v φ, false), (v ψ, false)}} :
        Finset (Finset ((V ⊕ Form V) × Bool))) ≤ 3 := card_le_three
    omega
  | .or φ ψ => by
    simp only [defs, size]
    have := card_defs_le φ
    have := card_defs_le ψ
    have h1 := card_union_le (defs φ ∪ defs ψ) {{(v (.or φ ψ), true), (v φ, false)},
      {(v (.or φ ψ), true), (v ψ, false)}, {(v (.or φ ψ), false), (v φ, true), (v ψ, true)}}
    have h2 := card_union_le (defs φ) (defs ψ)
    have h3 : #({{(v (.or φ ψ), true), (v φ, false)}, {(v (.or φ ψ), true), (v ψ, false)},
      {(v (.or φ ψ), false), (v φ, true), (v ψ, true)}} :
        Finset (Finset ((V ⊕ Form V) × Bool))) ≤ 3 := card_le_three
    omega

/-- **Every clause has at most three literals.** -/
theorem card_clause_le : ∀ (φ : Form V), ∀ C ∈ defs φ, #C ≤ 3
  | .var x, C, hC => by
    simp only [defs, mem_insert, mem_singleton] at hC
    rcases hC with rfl | rfl <;> exact card_le_two.trans (by omega)
  | .not φ, C, hC => by
    simp only [defs, mem_union, mem_insert, mem_singleton] at hC
    rcases hC with hC | rfl | rfl
    · exact card_clause_le φ C hC
    all_goals exact card_le_two.trans (by omega)
  | .and φ ψ, C, hC => by
    simp only [defs, mem_union, mem_insert, mem_singleton] at hC
    rcases hC with (hC | hC) | rfl | rfl | rfl
    · exact card_clause_le φ C hC
    · exact card_clause_le ψ C hC
    · exact card_le_two.trans (by omega)
    · exact card_le_two.trans (by omega)
    · exact card_le_three
  | .or φ ψ, C, hC => by
    simp only [defs, mem_union, mem_insert, mem_singleton] at hC
    rcases hC with (hC | hC) | rfl | rfl | rfl
    · exact card_clause_le φ C hC
    · exact card_clause_le ψ C hC
    · exact card_le_two.trans (by omega)
    · exact card_le_two.trans (by omega)
    · exact card_le_three

end Tseitin
