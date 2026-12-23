/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Timing

/-!
# A Turing decision table for a fixed finite row of observed symbols
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

variable [DecidableEq E] {a : E → Bits} {b : F → Bits} {c : I → Bits}

def Tests (a : E → Bits) := ∀ i, Fast a flag (fun j => decide (j = i))

theorem flag_tests : Tests flag :=
  fun i => Fast.bool (fun j => decide (j = i)) flag

theorem symbol_tests (e : E ≃ Fin n) : Tests (symbol e) := by
  intro i
  have h : Fast (symbol e) unary (fun x => (e x).val) :=
    (Fast.identity _).change_output (fun _ => rfl)
  apply (Fast₂.eq.comp h (Fast.const (e i).val)).of_eq
  intro j
  exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, ← Fin.ext_iff, e.injective.eq_iff])

theorem Tests.vector (ha : Tests a) (f : I → S → E) (hf : ∀ j, Fast c a (fun x => f x j))
    (v : S → E) : Fast c flag (fun x => decide (f x = v)) := by
  let e := Fintype.equivFin S
  have h : Fast c flag (fun x => decide (∀ i, f x (e.symm i) = v (e.symm i))) :=
    Fast.all (fun i => (ha (v (e.symm i))).comp (hf (e.symm i)))
  apply h.of_eq
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro he
    funext j
    simpa only [Equiv.symm_apply_apply] using he (e j)
  rintro h j
  rw [h]

theorem Tests.table [Finite E] (ha : Tests a) (f : I → S → E)
    (hf : ∀ j, Fast c a (fun x => f x j))
    (g : (S → E) → F) (b : F → Bits) (zero : E) :
    Fast c b (fun x => g (f x)) := by
  let := Fintype.ofFinite E
  let z := g (fun _ => zero)
  have aux (s : Finset (S → E)) :
      Fast c b (fun x => if f x ∈ s then g (f x) else z) := by
    induction s using Finset.induction with
    | empty => simpa using (Fast.const (a := c) (b := b) z)
    | insert v s _ ih =>
      apply ((ha.vector f hf v).cond (Fast.const (g v)) ih).of_eq
      intro x
      by_cases h : f x = v
      · simp [h]
      simp [h]
  simpa using aux univ

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
