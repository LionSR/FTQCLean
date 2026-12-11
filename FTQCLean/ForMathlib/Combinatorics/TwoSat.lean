/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Logic.Relation
import Mathlib.Order.Antisymmetrization
import Mathlib.Order.Extension.Linear

/-!
# 2-SAT and the implication graph

A 2-CNF formula is a set of clauses `a ∨ b` of literals over variables `V`. Each clause gives
two implications `¬a → b` and `¬b → a`; `TwoSat.Reach F` is reachability in this implication
graph.

* `TwoSat.Reach.sound`: every satisfying assignment respects reachability;
* `TwoSat.sat_iff`: **Aspvall–Plass–Tarjan** — `F` is satisfiable iff no variable `x` has both
  `x ⇝ ¬x` and `¬x ⇝ x` (i.e. `x` and `¬x` lie in different strongly connected components).

The satisfying assignment sets a literal true iff its strongly connected component comes after
that of its negation in a linear extension of the (acyclic) condensation.
-/

namespace TwoSat

variable {V : Type*}

/-- A literal: a variable with a polarity. -/
abbrev Lit (V : Type*) := V × Bool

/-- Negation of a literal. -/
def neg (l : Lit V) : Lit V := (l.1, !l.2)

@[simp] theorem neg_neg (l : Lit V) : neg (neg l) = l := by simp [neg]

/-- Value of a literal under an assignment. -/
def eval (σ : V → Bool) (l : Lit V) : Prop := σ l.1 = l.2

theorem eval_neg (σ : V → Bool) (l : Lit V) : eval σ (neg l) ↔ ¬ eval σ l := by
  simp only [eval, neg]; cases σ l.1 <;> cases l.2 <;> simp

/-- A 2-CNF formula: a set of clauses. -/
abbrev Formula (V : Type*) := Set (Lit V × Lit V)

/-- `σ` satisfies `F`. -/
def Sat (F : Formula V) (σ : V → Bool) : Prop := ∀ c ∈ F, eval σ c.1 ∨ eval σ c.2

/-- Edges of the implication graph. -/
def Edge (F : Formula V) (u v : Lit V) : Prop :=
  ∃ c ∈ F, (u = neg c.1 ∧ v = c.2) ∨ (u = neg c.2 ∧ v = c.1)

/-- Reachability in the implication graph. -/
def Reach (F : Formula V) : Lit V → Lit V → Prop := Relation.ReflTransGen (Edge F)

/-- Satisfying assignments propagate truth along implications. -/
theorem Reach.sound {F : Formula V} {σ : V → Bool} (hσ : Sat F σ) {u v : Lit V}
    (h : Reach F u v) (hu : eval σ u) : eval σ v := by
  induction h with
  | refl => exact hu
  | tail _ he ih =>
    obtain ⟨c, hc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := he
    · rcases hσ c hc with h | h
      · exact absurd h ((eval_neg σ _).mp ih)
      · exact h
    · rcases hσ c hc with h | h
      · exact h
      · exact absurd h ((eval_neg σ _).mp ih)

/-- The implication preorder on literals. -/
def ImpLit (_F : Formula V) := Lit V

instance (F : Formula V) : Preorder (ImpLit F) where
  le := Reach F
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans

/-- Position of a literal in a linear extension of the condensation. -/
noncomputable def key (F : Formula V) (l : Lit V) :
    LinearExtension (Antisymmetrization (ImpLit F) (· ≤ ·)) :=
  toLinearExtension (toAntisymmetrization (· ≤ ·) (show ImpLit F from l))

theorem key_mono {F : Formula V} {u v : Lit V} (h : Reach F u v) : key F u ≤ key F v :=
  toLinearExtension.monotone (toAntisymmetrization_mono (α := ImpLit F) h)

theorem key_eq {F : Formula V} {u v : Lit V} (h : key F u = key F v) :
    Reach F u v ∧ Reach F v u :=
  (toAntisymmetrization_eq (α := ImpLit F) (r := (· ≤ ·)) _ _).mp h

/-- **2-SAT criterion** (Aspvall–Plass–Tarjan). -/
theorem sat_iff (F : Formula V) :
    (∃ σ, Sat F σ) ↔ ∀ x : V, ¬ (Reach F (x, true) (x, false) ∧ Reach F (x, false) (x, true)) := by
  constructor
  · rintro ⟨σ, hσ⟩ x ⟨h1, h2⟩
    cases hx : σ x
    · exact absurd (h2.sound hσ (by simp [eval, hx])) (by simp [eval, hx])
    · exact absurd (h1.sound hσ (by simp [eval, hx])) (by simp [eval, hx])
  · intro h
    classical
    -- no literal shares its component with its negation
    have hne : ∀ l : Lit V, key F (neg l) ≠ key F l := fun l he => by
      obtain ⟨h1, h2⟩ := key_eq he
      obtain ⟨x, b⟩ := l
      cases b
      · exact h x ⟨h1, h2⟩
      · exact h x ⟨h2, h1⟩
    refine ⟨fun x => decide (key F (x, false) < key F (x, true)), fun c hc => ?_⟩
    -- a literal is true iff it comes after its negation
    have htrue : ∀ l : Lit V, eval (fun x => decide (key F (x, false) < key F (x, true))) l ↔
        key F (neg l) < key F l := fun l => by
      obtain ⟨x, b⟩ := l
      cases b
      · simp only [eval, neg, Bool.not_false, decide_eq_false_iff_not, not_lt]
        exact ⟨fun hle => lt_of_le_of_ne hle (hne (x, false)), le_of_lt⟩
      · simp [eval, neg]
    by_contra hcon
    push Not at hcon
    obtain ⟨ha, hb⟩ := hcon
    rw [htrue, not_lt] at ha hb
    have ha' : key F c.1 < key F (neg c.1) := lt_of_le_of_ne ha (hne c.1).symm
    have hb' : key F c.2 < key F (neg c.2) := lt_of_le_of_ne hb (hne c.2).symm
    have e1 : key F (neg c.1) ≤ key F c.2 :=
      key_mono (Relation.ReflTransGen.single ⟨c, hc, Or.inl ⟨rfl, rfl⟩⟩)
    have e2 : key F (neg c.2) ≤ key F c.1 :=
      key_mono (Relation.ReflTransGen.single ⟨c, hc, Or.inr ⟨rfl, rfl⟩⟩)
    exact absurd (ha'.trans (e1.trans_lt (hb'.trans_le e2))) (lt_irrefl _)

end TwoSat
