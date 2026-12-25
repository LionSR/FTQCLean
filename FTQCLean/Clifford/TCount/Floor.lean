/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.TCount.IsotropyFloor
import FTQCLean.Clifford.TCount.PhasePolynomial

/-!
# The isotropy floor for phase polynomials

A phase function `φ : (D → ZMod 2) → ZMod 8` is *pure-cubic with cubic form `T`* if its
order-one and order-two moments vanish and its order-three moments are `T`
(arXiv:2610.01024v3, Section 2.1). The cubic form is *non-degenerate* if its radical is zero.

`TCount.oddCount_ge_of_pureCubic`: every representation `φ = ∑ⱼ kⱼ [ℓⱼ] + c` of such a phase
function has at least `2 |D| + 1` odd coefficients (arXiv:2610.01024v3, Corollary 16 with
`d = 0`).
-/

namespace TCount

open Finset

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- The cubic form `T` extended by zero to coincident indices. -/
def cubicForm (T : D → D → D → ZMod 2) (a b c : D) : ZMod 2 :=
  if a ≠ b ∧ a ≠ c ∧ b ≠ c then T a b c else 0

/-- A phase function is pure-cubic with cubic form `T`: its order-one and order-two moments
vanish (`4 Δ1 = 0`, `2 Δ2 = 0`), and its order-three moments are `T` (`Δ3 = 4 T`)
(arXiv:2610.01024v3, Definition 4 and Section 2.1). -/
structure IsPureCubic (φ : (D → ZMod 2) → ZMod 8) (T : D → D → D → ZMod 2) : Prop where
  first : ∀ a, 4 * Δ1 φ a = 0
  second : ∀ a b, a ≠ b → 2 * Δ2 φ a b = 0
  third : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → Δ3 φ a b c = four (T a b c)

/-- The cubic form has zero radical (arXiv:2610.01024v3, Definition 4, `d = 0`). -/
def Nondegenerate (T : D → D → D → ZMod 2) : Prop :=
  ∀ w : D → ZMod 2, (∀ b c, ∑ a, w a * cubicForm T a b c = 0) → w = 0

lemma zmod2_mul_self (z : ZMod 2) : z * z = z := by revert z; decide

/-- The odd rows of a phase polynomial for a pure-cubic gate: their columns are
self-orthogonal and their triple products are the cubic form (arXiv:2610.01024v3, Section 2.1
and Fact 9). -/
theorem exists_oddRows_of_pureCubic {L : List (Term D)} {φ : (D → ZMod 2) → ZMod 8}
    {T : D → D → D → ZMod 2} {c : ZMod 8} (hL : ∀ x, evalTerms L x = φ x + c)
    (hφ : IsPureCubic φ T) :
    ∃ Y : Fin (oddCount L) → D → ZMod 2, (∀ a b, ∑ j, Y j a * Y j b = 0) ∧
      ∀ a b c, ∑ j, Y j a * Y j b * Y j c = cubicForm T a b c := by
  have hfun : evalTerms L = fun x => φ x + c := funext hL
  set O := L.filter fun τ => odd8 τ.coeff = 1 with hO
  have hlen : oddCount L = O.length := oddCount_eq_length L
  let Y : Fin O.length → D → ZMod 2 := fun j a => (O[j.val]).form.lin a
  have hsum : ∀ g : Term D → ZMod 2, ∑ j : Fin O.length, g O[j.val] =
      (L.map fun τ => odd8 τ.coeff * g τ).sum := by
    intro g; rw [Fin.sum_univ_fun_getElem, sum_odd8_mul]
  have h1 : ∀ a, ∑ j, Y j a = 0 := by
    intro a
    apply four_injective
    rw [hsum (fun τ => τ.form.lin a), ← four_Δ1_evalTerms, hfun, Δ1_add_const,
      hφ.first, four_zero]
  have hA : ∀ a b, ∑ j, Y j a * Y j b = 0 := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp only [zmod2_mul_self]; exact h1 a
    · apply four_injective
      rw [hsum (fun τ => τ.form.lin a * τ.form.lin b), ← two_Δ2_evalTerms L hab, hfun,
        Δ2_add_const, hφ.second a b hab, four_zero]
  have hT3 : ∀ a b c, ∑ j, Y j a * Y j b * Y j c = cubicForm T a b c := by
    intro a b c
    by_cases hd : a ≠ b ∧ a ≠ c ∧ b ≠ c
    · rw [cubicForm, ite_eq_left hd]
      apply four_injective
      rw [hsum (fun τ => τ.form.lin a * τ.form.lin b * τ.form.lin c),
        ← Δ3_evalTerms L hd.1 hd.2.1 hd.2.2, hfun, Δ3_add_const,
        hφ.third a b c hd.1 hd.2.1 hd.2.2]
    · rw [cubicForm, ite_eq_right hd]
      simp only [not_and_or, not_not] at hd
      rcases hd with h | h | h <;> subst h
      · simp only [zmod2_mul_self]; exact hA _ c
      · have : ∀ j, Y j a * Y j b * Y j a = Y j a * Y j b := by
          intro j; rw [mul_comm, ← mul_assoc, zmod2_mul_self]
        simp only [this]; exact hA a b
      · simp only [mul_assoc, zmod2_mul_self]; exact hA a b
  rw [hlen]
  exact ⟨Y, hA, hT3⟩

/-- **Isotropy floor for phase polynomials** (arXiv:2610.01024v3, Corollary 16 with `d = 0`).
If `∑ⱼ kⱼ [ℓⱼ(x)] = φ x + c` for every `x`, where `φ` is pure-cubic with a non-degenerate
cubic form on a nonempty set of qubits `D`, then at least `2 |D| + 1` of the coefficients
`kⱼ` are odd. -/
theorem oddCount_ge_of_pureCubic {L : List (Term D)} {φ : (D → ZMod 2) → ZMod 8}
    {T : D → D → D → ZMod 2} {c : ZMod 8} (hL : ∀ x, evalTerms L x = φ x + c)
    (hφ : IsPureCubic φ T) (hT : Nondegenerate T) [Nonempty D] :
    2 * Fintype.card D + 1 ≤ oddCount L := by
  obtain ⟨Y, hA, hT3⟩ := exists_oddRows_of_pureCubic hL hφ
  simpa using isotropy_floor Y (cubicForm T) hA hT3 hT inferInstance

end TCount
