/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Resolution
import FTQCLean.ForMathlib.Computability.NPComplete
import FTQCLean.ForMathlib.Computability.PolyTimeQuantifiers

/-!
# Satisfiability as a decision problem

The variables of a formula are natural numbers, written in unary, and a formula in conjunctive
normal form is a list of clauses, each a list of literals. Satisfaction is that of the finite set of
clauses, `Resolution.SatF`. For the problem with at most three literals in a clause, a clause is a
triple of literals; a literal can be repeated in a clause.

## Main definitions

* `Complexity.cnf`: the formula of a list of clauses.
* `Complexity.Sat`, `Complexity.Sat3`: satisfiability, and satisfiability with at most three
  literals in a clause.
* `Complexity.cnfCode`, `Complexity.cnf3Code`: the encodings of the instances.

## Main statements

* `Complexity.cnfCode_injective`, `Complexity.cnf3Code_injective`: an instance is determined by its
  encoding.
* `Complexity.inNP_sat`: satisfiability is in NP.
* `Complexity.sat3_reduces_sat`: satisfiability with at most three literals in a clause is a special
  case of satisfiability.
-/

open Resolution Turing

namespace FTQCLean.Complexity

open BitTime

/-- A variable with a sign. -/
abbrev Literal := ℕ × Bool

/-- The encoding of a literal, with the number of the variable in unary. -/
def literalCode : Literal → Bits := both unary flag

/-- The formula in conjunctive normal form of a list of clauses. -/
def cnf (F : List (List Literal)) : Finset (Finset Literal) := (F.map List.toFinset).toFinset

/-- **Satisfiability** of a formula in conjunctive normal form. -/
def Sat (F : List (List Literal)) : Prop := ∃ v : ℕ → Bool, SatF v (cnf F)

/-- The encoding of a list of clauses. -/
def cnfCode : List (List Literal) → Bits := lists (lists literalCode)

/-- **Satisfiability with at most three literals in a clause.** -/
def Sat3 (F : List (Fin 3 → Literal)) : Prop := Sat (F.map List.ofFn)

/-- The encoding of a list of triples of literals. -/
def cnf3Code : List (Fin 3 → Literal) → Bits := lists (array 3 literalCode)

theorem sat_iff {F : List (List Literal)} :
    Sat F ↔ ∃ v : ℕ → Bool, ∀ C ∈ F, ∃ l ∈ C, v l.1 = l.2 := by
  simp [Sat, SatF, SatC, cnf]

theorem sat3_iff {F : List (Fin 3 → Literal)} :
    Sat3 F ↔ ∃ v : ℕ → Bool, ∀ C ∈ F, ∃ i, v (C i).1 = (C i).2 := by
  simp only [Sat3, sat_iff, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    List.mem_ofFn, exists_exists_eq_and]

theorem literalCode_injective : Function.Injective literalCode :=
  both_inj unary_inj fun x y h => by simpa [flag] using h

/-- A list of clauses is determined by its encoding. -/
theorem cnfCode_injective : Function.Injective cnfCode :=
  lists_inj (lists_inj literalCode_injective)

/-- A list of triples of literals is determined by its encoding. -/
theorem cnf3Code_injective : Function.Injective cnf3Code :=
  lists_inj (array_inj 3 literalCode_injective)

/-- A list of triples has the encoding of the list of clauses that it stands for. -/
theorem cnf3Code_eq (F : List (Fin 3 → Literal)) : cnf3Code F = cnfCode (F.map List.ofFn) := by
  unfold cnf3Code cnfCode
  induction F with
  | nil => rfl
  | cons C F ih =>
    rw [List.map_cons, lists, lists, ih]
    rfl

theorem sat3_reduces_sat : Reduces cnf3Code Sat3 cnfCode Sat :=
  ⟨fun F => F.map List.ofFn, ((Fast.identity _).change_output cnf3Code_eq).machine,
    fun _ => Iff.rfl⟩

/-- The value of a variable in the assignment written as a list of bits. -/
def value (w : Bits) (x : ℕ) : Bool := w[x]?.getD false

theorem lt_length_cnfCode {F : List (List Literal)} {C : List Literal} {l : Literal} (hC : C ∈ F)
    (hl : l ∈ C) : l.1 < (cnfCode F).length := by
  have h1 := (size_of_mem literalCode hl).trans (size_of_mem (lists literalCode) hC)
  rw [literalCode, both, pair_length, unary_length] at h1
  exact lt_of_lt_of_le (by omega) h1

/-- **Satisfiability is in NP**: the certificate is an assignment. -/
theorem inNP_sat : InNP cnfCode Sat := by
  have hv : Fast₂ (both cnfCode raw) literalCode flag
      fun y l => decide (value y.2 l.1 = l.2) := by
    have h1 : Fast (both (both cnfCode raw) literalCode) flag
        fun z => value z.1.2 z.2.1 :=
      Fast₂.getD.comp ((Fast₂.get flag).comp
        (Fast.readBits.comp (Fast.snd.comp Fast.fst)) (Fast.fst.comp Fast.snd)) (Fast.const false)
    exact Fast₂.mk ((Fast₂.bool (fun x y => decide (x = y)) flag).comp h1
      (Fast.snd.comp Fast.snd))
  have hF : Fast (both cnfCode raw) (lists (lists literalCode)) Prod.fst := Fast.fst
  have hR : Fast (both cnfCode raw) flag
      fun y => y.1.all fun C => C.any fun l => decide (value y.2 l.1 = l.2) :=
    Fast.list_all hF (Fast₂.mk (Fast.list_any Fast.snd
      (Fast₂.mk (hv.comp (Fast.fst.comp Fast.fst) Fast.snd))))
  refine ⟨Polynomial.X, _, hR.machine, fun F => ?_⟩
  simp only [sat_iff, Polynomial.eval_X, List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨(List.range (cnfCode F).length).map v, by simp, fun C hC => ?_⟩
    obtain ⟨l, hl, h⟩ := hv C hC
    refine ⟨l, hl, ?_⟩
    rw [value, List.getElem?_map, List.getElem?_range (lt_length_cnfCode hC hl)]
    exact h
  · rintro ⟨w, -, hw⟩
    exact ⟨value w, hw⟩

end FTQCLean.Complexity
