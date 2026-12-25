/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Computability.PolyTimeMachine

/-!
# Reductions in polynomial time and NP-complete problems

A decision problem is a predicate `A` on a type of instances `α` together with an encoding
`a : α → List Bool` of the instances. Computability in polynomial time is Mathlib's
`Turing.TM2ComputableInPolyTime`.

## Main definitions

* `Complexity.InP`: the problem is decided in polynomial time.
* `Complexity.InNP`: the instances with answer yes are those that have a certificate of polynomial
  length, checked in polynomial time.
* `Complexity.Reduces`: reductions in polynomial time (many-one reductions).
* `Complexity.IsNPHard`, `Complexity.IsNPComplete`.

## Main statements

* `Complexity.Reduces.trans`: reductions compose.
* `Complexity.InNP.of_reduces`, `Complexity.IsNPHard.of_reduces`: membership in NP goes down, and
  hardness goes up, along a reduction.
* `Complexity.IsNPHard.inP_of_inNP`: if a problem hard for NP is decided in polynomial time, then
  so is every problem in NP.

## References

* S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Chapter 2.
-/

open Turing Polynomial

namespace FTQCLean.Complexity

open BitTime

variable {α β γ : Type} {a : α → List Bool} {b : β → List Bool} {c : γ → List Bool}
  {A : α → Prop} {B : β → Prop} {C : γ → Prop}

/-- A decision problem that is decided in polynomial time. -/
def InP (a : α → List Bool) (A : α → Prop) : Prop :=
  ∃ f : α → Bool, Nonempty (TM2ComputableInPolyTime a flag f) ∧ ∀ x, A x ↔ f x = true

/-- **The class NP**: the answer is yes for `x` exactly when there is a certificate, of length at
most a polynomial in the length of the encoding of `x`, that a check computable in polynomial time
accepts together with `x`. -/
def InNP (a : α → List Bool) (A : α → Prop) : Prop :=
  ∃ (p : ℕ[X]) (R : α × List Bool → Bool),
    Nonempty (TM2ComputableInPolyTime (both a raw) flag R) ∧
      ∀ x, A x ↔ ∃ w : List Bool, w.length ≤ p.eval (a x).length ∧ R (x, w) = true

/-- **Reductions in polynomial time**: a function computable in polynomial time that maps the
instances of one problem to instances of the other with the same answer. -/
def Reduces (a : α → List Bool) (A : α → Prop) (b : β → List Bool) (B : β → Prop) : Prop :=
  ∃ f : α → β, Nonempty (TM2ComputableInPolyTime a b f) ∧ ∀ x, A x ↔ B (f x)

/-- **Hardness for NP**: every problem in NP reduces to this one in polynomial time. -/
def IsNPHard (b : β → List Bool) (B : β → Prop) : Prop :=
  ∀ (α : Type) (a : α → List Bool) (A : α → Prop), InNP a A → Reduces a A b B

/-- **NP-complete problems**: the hard problems that are themselves in NP. -/
structure IsNPComplete (b : β → List Bool) (B : β → Prop) : Prop where
  /-- The problem is in NP. -/
  inNP : InNP b B
  /-- Every problem in NP reduces to it. -/
  isNPHard : IsNPHard b B

theorem Reduces.refl (a : α → List Bool) (A : α → Prop) : Reduces a A a A :=
  ⟨id, (Fast.identity a).machine, fun _ => Iff.rfl⟩

/-- **Reductions compose.** -/
theorem Reduces.trans (h : Reduces a A b B) (g : Reduces b B c C) : Reduces a A c C := by
  obtain ⟨f, hf, he⟩ := h
  obtain ⟨k, hk, hc⟩ := g
  exact ⟨fun x => k (f x), computable_comp hk hf, fun x => (he x).trans (hc (f x))⟩

theorem InP.of_reduces (h : Reduces a A b B) (hB : InP b B) : InP a A := by
  obtain ⟨f, hf, he⟩ := h
  obtain ⟨k, hk, hc⟩ := hB
  exact ⟨fun x => k (f x), computable_comp hk hf, fun x => (he x).trans (hc (f x))⟩

/-- A problem that reduces to a problem in NP is in NP. -/
theorem InNP.of_reduces (h : Reduces a A b B) (hB : InNP b B) : InNP a A := by
  obtain ⟨f, hf, he⟩ := h
  obtain ⟨p, R, hR, hc⟩ := hB
  have hf' := fast_iff.2 hf
  have hR' := fast_iff.2 hR
  obtain ⟨q, hq⟩ := hf'.size
  -- the check also tests the length of the certificate, in terms of the length of `f x`
  have hl : Fast (both a raw) flag fun y : α × List Bool =>
      decide (y.2.length ≤ p.eval (b (f y.1)).length) :=
    Fast₂.le.comp ((Fast.input_length raw).comp Fast.snd)
      ((Fast.polynomial p).comp ((Fast.input_length b).comp (hf'.comp Fast.fst)))
  refine ⟨p.comp q, fun y => decide (y.2.length ≤ p.eval (b (f y.1)).length) && R (f y.1, y.2),
    (hl.and (hR'.comp ((hf'.comp Fast.fst).pair Fast.snd))).machine, fun x => ?_⟩
  rw [he x, hc (f x)]
  constructor
  · rintro ⟨w, h1, h2⟩
    refine ⟨w, h1.trans ?_, by simp [h1, h2]⟩
    rw [eval_comp]
    exact monotone_eval p (hq x)
  · rintro ⟨w, -, h2⟩
    simpa using ⟨w, by simpa using h2⟩

/-- A problem to which a hard problem reduces is hard. -/
theorem IsNPHard.of_reduces (hA : IsNPHard a A) (h : Reduces a A b B) : IsNPHard b B :=
  fun _ _ _ hC => (hA _ _ _ hC).trans h

/-- **If a problem hard for NP is decided in polynomial time, so is every problem in NP.** -/
theorem IsNPHard.inP_of_inNP (hB : IsNPHard b B) (h : InP b B) (hA : InNP a A) : InP a A :=
  h.of_reduces (hB _ _ _ hA)

end FTQCLean.Complexity
