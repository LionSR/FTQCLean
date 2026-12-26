/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.TCount.CCZBlocks

/-!
# Hadamard-free circuits for products of `CCZ` gates with `6m + 1` `T` gates

* `TCount.Circuit.realize`: every phase polynomial is implemented by a Hadamard-free circuit
  with one clean ancilla whose `T`-count is the number of odd coefficients.
* `TCount.cczList_terms`: for any list of `m` triples of qubits `(a, b, c)`, the phase
  `∑ 4 x_a x_b x_c` has a phase polynomial with `6m + 1` odd coefficients. This is the
  splicing construction of arXiv:2610.01024v3, Lemma 39 case (i) (Campbell–Howard,
  PRA 95, 022316 (2017), Corollary 1): the phase polynomial of the new block replaces its term
  `[x_a]` by the old polynomial lifted by `x_a`.
* `TCount.Circuit.cczLayer_tCount_eq`: the minimum `T`-count of a Hadamard-free circuit with
  clean ancillas implementing `m ≥ 1` disjoint `CCZ` gates is exactly `6m + 1`
  (arXiv:2610.01024v3, Theorem 1).
-/

namespace TCount

open Finset

variable {D : Type*} [Fintype D] [DecidableEq D]

lemma odd8_add (u v : ZMod 8) : odd8 (u + v) = odd8 u + odd8 v := map_add _ u v
lemma odd8_sub (u v : ZMod 8) : odd8 (u - v) = odd8 u - odd8 v := map_sub _ u v
lemma odd8_mul (u v : ZMod 8) : odd8 (u * v) = odd8 u * odd8 v := map_mul _ u v
lemma odd8_one : odd8 1 = 1 := by decide
lemma odd8_two : odd8 2 = 0 := by decide
lemma odd8_neg_one : odd8 (-1) = 1 := by decide

omit [Fintype D] [DecidableEq D] in
lemma oddCount_append (L L' : List (Term D)) : oddCount (L ++ L') = oddCount L + oddCount L' := by
  simp [oddCount, List.countP_append]

lemma bitZ8_add (u v : ZMod 2) : bitZ8 (u + v) = bitZ8 u + bitZ8 v - 2 * bitZ8 u * bitZ8 v := by
  revert u v; decide

/-- Lift every parity of a phase polynomial by `x_a`. -/
def liftTerms (a : D) (L : List (Term D)) : List (Term D) :=
  L.map fun τ => ⟨τ.coeff, τ.form + Aff.var a⟩

/-- Sum of the coefficients. -/
def coeffSum (L : List (Term D)) : ZMod 8 := (L.map Term.coeff).sum

lemma evalTerms_liftTerms (a : D) (L : List (Term D)) (x : D → ZMod 2) :
    evalTerms (liftTerms a L) x =
      evalTerms L x + coeffSum L * bitZ8 (x a) - 2 * bitZ8 (x a) * evalTerms L x := by
  induction L with
  | nil => simp [liftTerms, coeffSum]
  | cons τ L ih =>
    simp only [liftTerms, List.map_cons, coeffSum, List.sum_cons] at ih ⊢
    rw [evalTerms_cons, evalTerms_cons, ih]
    simp only [Term.eval, Aff.eval_add, Aff.eval_var, bitZ8_add]
    ring

omit [Fintype D] in
lemma oddCount_liftTerms (a : D) (L : List (Term D)) : oddCount (liftTerms a L) = oddCount L := by
  simp [oddCount, liftTerms, List.countP_map, Function.comp_def]

/-- The six terms of the seven-term `CCZ` polynomial on `a, b, c` other than `[x_a]`. -/
def sixTerms (a b c : D) : List (Term D) :=
  [⟨1, Aff.var b⟩, ⟨1, Aff.var c⟩, ⟨-1, Aff.var a + Aff.var b⟩, ⟨-1, Aff.var a + Aff.var c⟩,
    ⟨-1, Aff.var b + Aff.var c⟩, ⟨1, Aff.var a + Aff.var b + Aff.var c⟩]

lemma evalTerms_sixTerms (a b c : D) (x : D → ZMod 2) :
    evalTerms (sixTerms a b c) x + bitZ8 (x a) = four (x a * x b * x c) := by
  simp only [sixTerms, evalTerms_cons, evalTerms_nil, Term.eval, Aff.eval_add, Aff.eval_var]
  generalize x a = u; generalize x b = v; generalize x c = w
  revert u v w; decide

/-- The phase `∑ 4 x_a x_b x_c` over a list of triples. -/
def cczListPhase (blocks : List (D × D × D)) (x : D → ZMod 2) : ZMod 8 :=
  (blocks.map fun t => four (x t.1 * x t.2.1 * x t.2.2)).sum

omit [Fintype D] [DecidableEq D] in
lemma two_mul_cczListPhase (blocks : List (D × D × D)) (x : D → ZMod 2) :
    2 * cczListPhase blocks x = 0 := by
  induction blocks with
  | nil => simp [cczListPhase]
  | cons t blocks ih =>
    simp only [cczListPhase, List.map_cons, List.sum_cons] at ih ⊢
    rw [mul_add, ih, two_mul_four, add_zero]

omit [DecidableEq D] in
/-- **Splicing**: a phase polynomial for `∑_{(a,b,c)} 4 x_a x_b x_c` over `m` triples with
`6m + 1` odd coefficients (arXiv:2610.01024v3, Lemma 39 (i); Campbell–Howard, Corollary 1). -/
theorem cczList_terms (blocks : List (D × D × D)) :
    ∃ (L : List (Term D)) (c : ZMod 8), oddCount L = 6 * blocks.length + 1 ∧
      odd8 (coeffSum L) = 1 ∧ ∀ x, evalTerms L x = cczListPhase blocks x + c := by
  classical
  induction blocks with
  | nil => exact ⟨[⟨1, Aff.one⟩], 1, rfl, rfl, fun x => by simp [Term.eval, cczListPhase]; rfl⟩
  | cons t blocks ih =>
    obtain ⟨L, c, hodd, hK, hL⟩ := ih
    obtain ⟨a, b, c'⟩ := t
    let corr : Term D := ⟨1 - coeffSum L + 2 * c, Aff.var a⟩
    refine ⟨sixTerms a b c' ++ liftTerms a L ++ [corr], c, ?_, ?_, ?_⟩
    · have hcorr : odd8 corr.coeff = 0 := by
        simp only [corr, odd8_add, odd8_sub, odd8_mul, odd8_one, odd8_two, hK]
        ring
      rw [oddCount_append, oddCount_append, oddCount_liftTerms, hodd]
      have h6 : oddCount (sixTerms a b c') = 6 := by
        simp [oddCount, sixTerms, odd8_one, odd8_neg_one]
      have h1 : oddCount [corr] = 0 := by simp [oddCount, hcorr]
      rw [h6, h1, List.length_cons]
      ring
    · have hsum : coeffSum (sixTerms a b c' ++ liftTerms a L ++ [corr]) =
          (1 + 1 + -1 + -1 + -1 + 1) + coeffSum L + (1 - coeffSum L + 2 * c) := by
        simp only [coeffSum, List.map_append, List.sum_append, sixTerms, liftTerms, List.map_map,
          Function.comp_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, corr]
        ring
      rw [hsum]
      simp only [odd8_add, odd8_sub, odd8_mul, odd8_one, odd8_two, odd8_neg_one, hK]
      generalize odd8 c = z; revert z; decide
    · intro x
      have h6 := evalTerms_sixTerms a b c' x
      have hE := hL x
      have h2 := two_mul_cczListPhase blocks x
      simp only [evalTerms_append, evalTerms_liftTerms, evalTerms_cons, evalTerms_nil, corr,
        Term.eval, Aff.eval_var, cczListPhase, List.map_cons, List.sum_cons] at hE h2 ⊢
      rw [hE]
      linear_combination h6 - bitZ8 (x a) * h2

namespace Circuit

noncomputable section

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- The ancilla wire. -/
abbrev anc : D ⊕ Unit := Sum.inr ()

/-- `CNOT`s from the data wires in the support of `y` onto the ancilla. -/
def parityGates (y : D → ZMod 2) : List D → List (Gate (D ⊕ Unit))
  | [] => []
  | d :: l => (if y d = 1 then [Gate.cnot (Sum.inl d) anc Sum.inl_ne_inr] else []) ++
      parityGates y l

/-- Compute an affine parity onto the ancilla (XOR). -/
def affGates (ℓ : Aff D) : List (Gate (D ⊕ Unit)) :=
  parityGates ℓ.lin (univ : Finset D).toList ++ (if ℓ.const = 1 then [Gate.x anc] else [])

/-- The gates for one term: compute the parity, apply `T^k`, uncompute. -/
def termGates (τ : Term D) : List (Gate (D ⊕ Unit)) :=
  affGates τ.form ++ [Gate.phase τ.coeff anc] ++ affGates τ.form

/-- The circuit for a phase polynomial. -/
def realize (L : List (Term D)) : List (Gate (D ⊕ Unit)) := L.flatMap termGates

/-- Basis state with data `x`, ancilla bit `v`, phase `p`. -/
def st (x : D → ZMod 2) (v : ZMod 2) (p : ZMod 8) : BState (D ⊕ Unit) :=
  ⟨Sum.elim x fun _ => v, p⟩

omit [Fintype D] in
lemma run_parityGates (y : D → ZMod 2) (l : List D) (x : D → ZMod 2) (v : ZMod 2)
    (p : ZMod 8) :
    run (parityGates y l) (st x v p) = st x (v + (l.map fun d => y d * x d).sum) p := by
  induction l generalizing v with
  | nil => simp [parityGates]
  | cons d l ih =>
    simp only [parityGates, run_append, List.map_cons, List.sum_cons]
    have hy : y d = 0 ∨ y d = 1 := by generalize y d = z; revert z; decide
    rcases hy with h | h
    · simp only [h, zero_ne_one, ite_false, run_nil, zero_mul, zero_add]
      exact ih v
    · simp only [h, ite_true, run_cons, run_nil, one_mul]
      have : (Gate.cnot (Sum.inl d) anc Sum.inl_ne_inr).apply (st x v p) = st x (v + x d) p := by
        simp only [Gate.apply, st, BState.mk.injEq, and_true]
        funext w
        rcases w with w | ⟨⟩
        · simp
        · simp
      rw [this, ih]; congr 1; ring

lemma run_affGates (ℓ : Aff D) (x : D → ZMod 2) (v : ZMod 2) (p : ZMod 8) :
    run (affGates ℓ) (st x v p) = st x (v + ℓ.eval x) p := by
  simp only [affGates, run_append, run_parityGates]
  have hsum : ((univ : Finset D).toList.map fun d => ℓ.lin d * x d).sum = ∑ i, ℓ.lin i * x i := by
    exact Finset.sum_map_toList _ _
  rw [hsum]
  have hc : ℓ.const = 0 ∨ ℓ.const = 1 := by generalize ℓ.const = z; revert z; decide
  rcases hc with h | h
  · simp only [h, zero_ne_one, ite_false, run_nil, Aff.eval, zero_add]
  · simp only [h, ite_true, run_cons, run_nil, Aff.eval]
    simp only [Gate.apply, st, BState.mk.injEq, and_true]
    funext w
    rcases w with w | ⟨⟩
    · simp
    · simp; ring

lemma run_termGates (τ : Term D) (x : D → ZMod 2) (p : ZMod 8) :
    run (termGates τ) (st x 0 p) = st x 0 (p + τ.eval x) := by
  simp only [termGates, run_append, run_affGates, run_cons, run_nil, zero_add]
  have : (Gate.phase τ.coeff anc).apply (st x (τ.form.eval x) p) =
      st x (τ.form.eval x) (p + τ.eval x) := by
    simp [Gate.apply, st, Term.eval]
  rw [this, run_affGates]
  congr 1
  generalize τ.form.eval x = z; revert z; decide

lemma run_realize (L : List (Term D)) (x : D → ZMod 2) (p : ZMod 8) :
    run (realize L) (st x 0 p) = st x 0 (p + evalTerms L x) := by
  induction L generalizing p with
  | nil => simp [realize]
  | cons τ L ih =>
    simp only [realize, List.flatMap_cons, run_append] at ih ⊢
    rw [run_termGates, ih, evalTerms_cons, add_assoc]

omit [Fintype D] [DecidableEq D] in
lemma tCount_parityGates (y : D → ZMod 2) (l : List D) : tCount (parityGates y l) = 0 := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    simp only [parityGates, tCount_append, ih]
    split <;> rfl

omit [DecidableEq D] in
lemma tCount_realize (L : List (Term D)) : tCount (realize L) = oddCount L := by
  induction L with
  | nil => rfl
  | cons τ L ih =>
    simp only [realize, List.flatMap_cons] at ih ⊢
    rw [tCount_append, ih]
    simp only [oddCount, List.countP_cons]
    simp only [termGates, affGates, tCount_append, tCount_parityGates]
    have : tCount (if τ.form.const = 1 then [Gate.x (anc (D := D))] else []) = 0 := by
      split <;> rfl
    rw [this]
    simp only [tCount, List.countP_cons, List.countP_nil, Gate.isT]
    rw [← oddCount]
    by_cases h : odd8 τ.coeff = 1 <;> simp [h, Nat.add_comm]

/-- **Realization**: every phase polynomial is implemented, with one clean ancilla, by a
Hadamard-free circuit whose `T`-count is its number of odd coefficients. -/
theorem realize_implements {L : List (Term D)} {φ : (D → ZMod 2) → ZMod 8} {c : ZMod 8}
    (hL : ∀ x, evalTerms L x = φ x + c) : Implements (realize L) φ ∧
      tCount (realize L) = oddCount L := by
  refine ⟨⟨c, fun x => ?_⟩, tCount_realize L⟩
  have h := run_realize L x 0
  rw [zero_add, hL] at h
  exact h

/-- **`T`-count of a layer of `m` disjoint `CCZ` gates** (arXiv:2610.01024v3, Theorem 1;
Campbell–Howard, PRA 95, 022316 (2017), Corollary 1 for the construction). For `m ≥ 1`:
some Hadamard-free `{CNOT, X, T}` circuit with one clean ancilla implements `CCZ^{⊗m}` exactly
with `6m + 1` `T` gates, and every Hadamard-free circuit with clean ancillas implementing it
uses at least `6m + 1`. -/
theorem cczLayer_tCount_eq {m : ℕ} (hm : 1 ≤ m) :
    (∃ C : List (Gate ((Fin m × Fin 3) ⊕ Unit)),
      Implements C (cczPhase (layerBlocks m)) ∧ tCount C = 6 * m + 1) ∧
    ∀ {A : Type} [DecidableEq A] (C : List (Gate ((Fin m × Fin 3) ⊕ A))),
      Implements C (cczPhase (layerBlocks m)) → 6 * m + 1 ≤ tCount C := by
  refine ⟨?_, fun C hC => cczLayer_tCount_ge hm hC⟩
  let blocks : List ((Fin m × Fin 3) × (Fin m × Fin 3) × (Fin m × Fin 3)) :=
    List.ofFn fun i => ((i, 0), (i, 1), (i, 2))
  obtain ⟨L, c, hodd, -, hL⟩ := cczList_terms blocks
  have hphase : ∀ x, cczListPhase blocks x = cczPhase (layerBlocks m) x := by
    intro x
    rw [cczPhase_layer, cczListPhase, List.map_ofFn, List.sum_ofFn]
    rfl
  obtain ⟨himpl, hcount⟩ := realize_implements (L := L) (c := c) fun x => by rw [hL, hphase]
  refine ⟨realize L, himpl, ?_⟩
  rw [hcount, hodd, List.length_ofFn]

end

end Circuit

end TCount
