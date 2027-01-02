/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Phase polynomials over `ℤ/8` and their low-order moments

A diagonal gate on the qubits `D` whose phases are eighth roots of unity is described by its
phase function `φ : (D → ZMod 2) → ZMod 8`: the basis state `|x⟩` acquires `ω ^ φ x` with
`ω = e^{2πi/8}`. A `{CNOT, X, T}` circuit produces a phase function of the form
`∑ⱼ kⱼ · [ℓⱼ(x)]`, a sum of *terms*, where `ℓⱼ` is an affine form over `𝔽₂` and `[b] ∈ {0,1}`
reads a bit as an element of `ℤ/8`.

The order-one, -two and -three moments of a phase function are read off by the finite
differences `Δ1`, `Δ2`, `Δ3` at the indicator vectors of sets of at most three qubits. For a
single term `k · [ℓ]` with linear part `y`,

* `4 · Δ1 = 4k · [y_a]`,
* `2 · Δ2 = 4k · [y_a y_b]` for `a ≠ b`,
* `Δ3 = 4k · [y_a y_b y_c]` for distinct `a, b, c`,

so these quantities depend only on the parity of `k`: this is Fact 9 (`fact:moment`) of
Mazumder, arXiv:2610.01024v3 (the moments of a gate are the same for every circuit).
-/

namespace TCount

open Finset

variable {D : Type*}

/-- A bit read as an element of `ℤ/8`. -/
def bitZ8 (z : ZMod 2) : ZMod 8 := (z.val : ZMod 8)

/-- The parity of an element of `ℤ/8`. -/
def odd8 (k : ZMod 8) : ZMod 2 := ZMod.castHom (show 2 ∣ 8 by norm_num) (ZMod 2) k

/-- `z ↦ 4 · [z]`, an additive map `ℤ/2 → ℤ/8`. -/
def four (z : ZMod 2) : ZMod 8 := 4 * bitZ8 z

lemma four_add (u v : ZMod 2) : four (u + v) = four u + four v := by
  revert u v; decide

lemma four_zero : four 0 = 0 := by decide

lemma four_injective {u v : ZMod 2} (h : four u = four v) : u = v := by
  revert u v; decide

lemma four_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    four (∑ i ∈ s, f i) = ∑ i ∈ s, four (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [four_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, four_add, ih]

lemma two_mul_four (u : ZMod 2) : 2 * four u = 0 := by revert u; decide

/-- An affine form over `𝔽₂` in the variables `D`. -/
structure Aff (D : Type*) where
  /-- linear part -/
  lin : D → ZMod 2
  /-- constant part -/
  const : ZMod 2

section Eval

variable [Fintype D]

namespace Aff

/-- Value of an affine form. -/
def eval (ℓ : Aff D) (x : D → ZMod 2) : ZMod 2 := ℓ.const + ∑ i, ℓ.lin i * x i

instance : Add (Aff D) := ⟨fun ℓ ℓ' => ⟨ℓ.lin + ℓ'.lin, ℓ.const + ℓ'.const⟩⟩
instance : Zero (Aff D) := ⟨⟨0, 0⟩⟩

/-- The coordinate form `x ↦ x d`. -/
def var [DecidableEq D] (d : D) : Aff D := ⟨Pi.single d 1, 0⟩

/-- The constant form `1`. -/
def one : Aff D := ⟨0, 1⟩

@[simp] lemma eval_add (ℓ ℓ' : Aff D) (x : D → ZMod 2) :
    (ℓ + ℓ').eval x = ℓ.eval x + ℓ'.eval x := by
  change (ℓ.const + ℓ'.const) + ∑ i, (ℓ.lin i + ℓ'.lin i) * x i = _
  simp only [eval, add_mul, sum_add_distrib]; ring

@[simp] lemma eval_zero (x : D → ZMod 2) : (0 : Aff D).eval x = 0 := by
  change (0 : ZMod 2) + ∑ i, (0 : D → ZMod 2) i * x i = 0; simp

@[simp] lemma eval_var [DecidableEq D] (d : D) (x : D → ZMod 2) : (var d).eval x = x d := by
  simp [eval, var, Pi.single_apply]

@[simp] lemma eval_one (x : D → ZMod 2) : (one : Aff D).eval x = 1 := by
  simp [eval, one]

end Aff

/-- A term `k · [ℓ]` of a phase polynomial. -/
structure Term (D : Type*) where
  /-- coefficient in `ℤ/8` -/
  coeff : ZMod 8
  /-- the affine parity -/
  form : Aff D

/-- Value of a term. -/
def Term.eval (τ : Term D) (x : D → ZMod 2) : ZMod 8 := τ.coeff * bitZ8 (τ.form.eval x)

/-- Value of a phase polynomial given as a list of terms. -/
def evalTerms (L : List (Term D)) (x : D → ZMod 2) : ZMod 8 := (L.map fun τ => τ.eval x).sum

@[simp] lemma evalTerms_nil (x : D → ZMod 2) : evalTerms ([] : List (Term D)) x = 0 := rfl

@[simp] lemma evalTerms_cons (τ : Term D) (L : List (Term D)) (x : D → ZMod 2) :
    evalTerms (τ :: L) x = τ.eval x + evalTerms L x := by simp [evalTerms]

@[simp] lemma evalTerms_append (L L' : List (Term D)) (x : D → ZMod 2) :
    evalTerms (L ++ L') x = evalTerms L x + evalTerms L' x := by simp [evalTerms]

/-- The number of terms with odd coefficient: the `T`-count of the phase polynomial. -/
def oddCount (L : List (Term D)) : ℕ := L.countP fun τ => odd8 τ.coeff = 1

end Eval

/-! ### Finite differences -/

section Differences

variable [DecidableEq D]

/-- First difference at `a`. -/
def Δ1 (f : (D → ZMod 2) → ZMod 8) (a : D) : ZMod 8 := f (F2.indicator {a}) - f (F2.indicator ∅)

/-- Second difference at `a, b`. -/
def Δ2 (f : (D → ZMod 2) → ZMod 8) (a b : D) : ZMod 8 :=
  f (F2.indicator {a, b}) - f (F2.indicator {a}) - f (F2.indicator {b}) + f (F2.indicator ∅)

/-- Third difference at `a, b, c`. -/
def Δ3 (f : (D → ZMod 2) → ZMod 8) (a b c : D) : ZMod 8 :=
  f (F2.indicator {a, b, c}) - f (F2.indicator {a, b}) - f (F2.indicator {a, c}) -
    f (F2.indicator {b, c})
    + f (F2.indicator {a}) + f (F2.indicator {b}) + f (F2.indicator {c}) - f (F2.indicator ∅)

lemma Δ1_add_const (f : (D → ZMod 2) → ZMod 8) (c : ZMod 8) (a : D) :
    Δ1 (fun x => f x + c) a = Δ1 f a := by simp only [Δ1]; ring

lemma Δ2_add_const (f : (D → ZMod 2) → ZMod 8) (c : ZMod 8) (a b : D) :
    Δ2 (fun x => f x + c) a b = Δ2 f a b := by simp only [Δ2]; ring

lemma Δ3_add_const (f : (D → ZMod 2) → ZMod 8) (c : ZMod 8) (a b c' : D) :
    Δ3 (fun x => f x + c) a b c' = Δ3 f a b c' := by simp only [Δ3]; ring

lemma lin_ind [Fintype D] (y : D → ZMod 2) (S : Finset D) : ∑ i, y i * F2.indicator S i = ∑ i ∈ S,
    y i := by
  simp [F2.indicator, mul_ite]

/-- `4 Δ1` of a term. -/
lemma four_Δ1_term [Fintype D] (τ : Term D) (a : D) :
    4 * Δ1 τ.eval a = four (odd8 τ.coeff * τ.form.lin a) := by
  simp only [Δ1, Term.eval, Aff.eval, lin_ind, sum_singleton, sum_empty, add_zero]
  generalize τ.coeff = k; generalize τ.form.const = e; generalize τ.form.lin a = u
  revert k e u; decide

/-- `2 Δ2` of a term. -/
lemma two_Δ2_term [Fintype D] (τ : Term D) {a b : D} (hab : a ≠ b) :
    2 * Δ2 τ.eval a b = four (odd8 τ.coeff * (τ.form.lin a * τ.form.lin b)) := by
  simp only [Δ2, Term.eval, Aff.eval, lin_ind, sum_singleton, sum_empty, add_zero,
    sum_pair hab]
  generalize τ.coeff = k; generalize τ.form.const = e; generalize τ.form.lin a = u
  generalize τ.form.lin b = v
  revert k e u v; decide

/-- `Δ3` of a term. -/
lemma Δ3_term [Fintype D] (τ : Term D) {a b c : D} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Δ3 τ.eval a b c =
      four (odd8 τ.coeff * (τ.form.lin a * τ.form.lin b * τ.form.lin c)) := by
  have h3 : ∑ i ∈ ({a, b, c} : Finset D), τ.form.lin i =
      τ.form.lin a + τ.form.lin b + τ.form.lin c := by
    rw [sum_insert (by simp [hab, hac]), sum_pair hbc]; ring
  simp only [Δ3, Term.eval, Aff.eval, lin_ind, sum_singleton, sum_empty, add_zero,
    sum_pair hab, sum_pair hac, sum_pair hbc, h3]
  generalize τ.coeff = k; generalize τ.form.const = e; generalize τ.form.lin a = u
  generalize τ.form.lin b = v; generalize τ.form.lin c = w
  revert k e u v w; decide

lemma Δ1_add (f g : (D → ZMod 2) → ZMod 8) (a : D) :
    Δ1 (fun x => f x + g x) a = Δ1 f a + Δ1 g a := by simp only [Δ1]; ring

lemma Δ2_add (f g : (D → ZMod 2) → ZMod 8) (a b : D) :
    Δ2 (fun x => f x + g x) a b = Δ2 f a b + Δ2 g a b := by simp only [Δ2]; ring

lemma Δ3_add (f g : (D → ZMod 2) → ZMod 8) (a b c : D) :
    Δ3 (fun x => f x + g x) a b c = Δ3 f a b c + Δ3 g a b c := by simp only [Δ3]; ring

variable [Fintype D]

/-- `4 Δ1` of a phase polynomial: the order-one moment. -/
lemma four_Δ1_evalTerms (L : List (Term D)) (a : D) :
    4 * Δ1 (evalTerms L) a = four (L.map fun τ => odd8 τ.coeff * τ.form.lin a).sum := by
  induction L with
  | nil => simp [Δ1, four_zero]
  | cons τ L ih =>
    have : evalTerms (τ :: L) = fun x => τ.eval x + evalTerms L x := by
      funext x; simp
    rw [this, Δ1_add, mul_add, ih, four_Δ1_term, List.map_cons, List.sum_cons, four_add]

/-- `2 Δ2` of a phase polynomial: the order-two moment. -/
lemma two_Δ2_evalTerms (L : List (Term D)) {a b : D} (hab : a ≠ b) :
    2 * Δ2 (evalTerms L) a b =
      four (L.map fun τ => odd8 τ.coeff * (τ.form.lin a * τ.form.lin b)).sum := by
  induction L with
  | nil => simp [Δ2, four_zero]
  | cons τ L ih =>
    have : evalTerms (τ :: L) = fun x => τ.eval x + evalTerms L x := by
      funext x; simp
    rw [this, Δ2_add, mul_add, ih, two_Δ2_term τ hab, List.map_cons, List.sum_cons, four_add]

/-- `Δ3` of a phase polynomial: the order-three moment. -/
lemma Δ3_evalTerms (L : List (Term D)) {a b c : D} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    Δ3 (evalTerms L) a b c = four (L.map fun τ =>
      odd8 τ.coeff * (τ.form.lin a * τ.form.lin b * τ.form.lin c)).sum := by
  induction L with
  | nil => simp [Δ3, four_zero]
  | cons τ L ih =>
    have : evalTerms (τ :: L) = fun x => τ.eval x + evalTerms L x := by
      funext x; simp
    rw [this, Δ3_add, ih, Δ3_term τ hab hac hbc, List.map_cons, List.sum_cons, four_add]

end Differences

/-- Weighting by the parity of the coefficient is the same as restricting to the odd terms. -/
lemma sum_odd8_mul (L : List (Term D)) (g : Term D → ZMod 2) :
    (L.map fun τ => odd8 τ.coeff * g τ).sum =
      ((L.filter fun τ => odd8 τ.coeff = 1).map g).sum := by
  induction L with
  | nil => rfl
  | cons τ L ih =>
    rw [List.map_cons, List.sum_cons, ih, List.filter_cons]
    have : odd8 τ.coeff = 0 ∨ odd8 τ.coeff = 1 := by
      generalize odd8 τ.coeff = z; revert z; decide
    rcases this with h | h <;> simp [h]

lemma oddCount_eq_length (L : List (Term D)) :
    oddCount L = (L.filter fun τ => odd8 τ.coeff = 1).length := by
  simp [oddCount, List.countP_eq_length_filter]

end TCount
