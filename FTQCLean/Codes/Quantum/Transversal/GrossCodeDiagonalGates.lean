/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Transversal.DiagonalGatesSchur
import FTQCLean.Stabilizer.GroupAlgebra.BivariateBicycle.Code144

/-!
# The gross code has no transversal non-Clifford diagonal gate

For an abelian two-block code, suppose the product (coordinatewise `AND`) of two `X`-check rows is a
single qubit of the first block, and the product of two other rows a single qubit of the second
block. Translating these products shows that the Schur square of `C_Z^⊥` is everything, so every
transversal gate `⊗_q diag(1, ω^{e_q})` preserving the code has all `e_q` even
(`four_mul_eq_zero_of_unit_products`): it is a product of single-qubit `S`, `Z`, `S†`, hence a
Clifford gate.

For the gross code `[[144, 12, 12]]` (`BB144.css`) the rows `(0,1)`, `(0,2)` meet in one qubit of
the first block and the rows `(0,3)`, `(1,0)` in one qubit of the second block
(`BB144.row_mul_row₁`, `BB144.row_mul_row₂`). Hence `BB144.four_mul_eq_zero`: **every transversal
diagonal gate built from `T`, `T†`, `S`, `S†`, `Z` that preserves the code space of the gross code
uses only even exponents**, so it is a product of single-qubit `S`, `Z`, `S†` gates and hence a
Clifford gate (this last step is the standard fact, not restated here).

Not covered: non-diagonal transversal gates, and gates outside the third level of the Clifford
hierarchy.
-/

open Matrix

namespace TwoBlockDiagonalGates

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [Fintype G] [DecidableEq G] in
theorem trS_mul (t : G) (x y : G ⊕ G → F2) : trS t (x * y) = trS t x * trS t y := rfl

omit [Fintype G] in
theorem trS_single (t : G) (p : G ⊕ G) :
    trS t (Pi.single p 1) = Pi.single (Sum.map (· - t) (· - t) p) 1 := by
  funext r
  simp only [trS, Pi.single_apply]
  congr 1
  apply propext
  rcases p with p | p <;> rcases r with r | r <;> simp [eq_sub_iff_add_eq]

omit [DecidableEq G] in
theorem row_mem_dual (a b : G → F2) (g : G) :
    (circTwoBlockHX a b).row g ∈ (CSSCode.abelianTwoBlock a b).C_Z.dual :=
  (CSSCode.abelianTwoBlock a b).orth (row_mem a b g)

/-- **Two unit products give even exponents.** -/
theorem four_mul_eq_zero_of_unit_products {a b : G → F2} {e : G ⊕ G → ZMod 8}
    (hD : ∀ u ∈ (CSSCode.abelianTwoBlock a b).C_Z.dual,
      diagGate e *ᵥ (CSSCode.abelianTwoBlock a b).cosetState u ∈
        (CSSCode.abelianTwoBlock a b).toStabCode.codeSpace)
    {q₀ q₁ g h g' h' : G}
    (h₁ : (circTwoBlockHX a b).row g * (circTwoBlockHX a b).row h = Pi.single (Sum.inl q₀) 1)
    (h₂ : (circTwoBlockHX a b).row g' * (circTwoBlockHX a b).row h' =
        Pi.single (Sum.inr q₁) 1) (q : G ⊕ G) :
    4 * e q = 0 := by
  set Q := CSSCode.abelianTwoBlock a b
  -- every single qubit is a product of two translated rows
  have hsingle : ∀ p : G ⊕ G, ∃ g₁ h₁ : G,
      (circTwoBlockHX a b).row g₁ * (circTwoBlockHX a b).row h₁ = Pi.single p 1 := by
    rintro (p | p)
    · refine ⟨g - (q₀ - p), h - (q₀ - p), ?_⟩
      rw [← trS_row, ← trS_row, ← trS_mul, h₁, trS_single]
      simp
    · refine ⟨g' - (q₁ - p), h' - (q₁ - p), ?_⟩
      rw [← trS_row, ← trS_row, ← trS_mul, h₂, trS_single]
      simp
  have hfull : ∀ x : G ⊕ G → F2, x ∈ Submodule.span F2 (schurSet Q) := by
    intro x
    rw [pi_eq_sum_univ x]
    refine Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ ?_
    obtain ⟨g₁, h₁', hp⟩ := hsingle p
    refine Submodule.subset_span ⟨_, row_mem_dual a b g₁, _, row_mem_dual a b h₁', ?_⟩
    rw [hp]
    funext r
    simp [Pi.single_apply, eq_comm]
  have hcover : ∀ p, ∃ s ∈ Q.C_X, s p = 1 := by
    intro p
    obtain ⟨g₁, h₁', hp⟩ := hsingle p
    refine ⟨_, row_mem a b g₁, ?_⟩
    have := congrFun hp p
    simp only [Pi.mul_apply, Pi.single_eq_same] at this
    rcases F2.eq_zero_or_eq_one ((circTwoBlockHX a b).row g₁ p) with h0 | h0
    · rw [h0, zero_mul] at this
      exact absurd this zero_ne_one
    · exact h0
  exact TwoBlockDiagonalGates.four_mul_eq_zero hD hfull hcover q

end TwoBlockDiagonalGates

namespace BB144

open TwoBlockDiagonalGates GrossCode

theorem row_mul_row₁ :
    (circTwoBlockHX (bbPoly 12 6 A) (bbPoly 12 6 B)).row (0, 1) *
        (circTwoBlockHX (bbPoly 12 6 A) (bbPoly 12 6 B)).row (0, 2) = Pi.single (Sum.inl (0,
            0)) 1 := by
  decide +kernel

theorem row_mul_row₂ :
    (circTwoBlockHX (bbPoly 12 6 A) (bbPoly 12 6 B)).row (0, 3) *
        (circTwoBlockHX (bbPoly 12 6 A) (bbPoly 12 6 B)).row (1, 0) = Pi.single (Sum.inr (0,
            0)) 1 := by
  decide +kernel

/-- **The gross code has no transversal non-Clifford diagonal gate**: every transversal gate
`⊗_q diag(1, ω^{e_q})` (`T`, `T†`, `S`, `S†`, `Z` or the identity on each qubit) that maps the code
space of `[[144, 12, 12]]` into itself has all exponents `e_q` even, so it is a product of
single-qubit Clifford gates. -/
theorem four_mul_eq_zero {e : (ZMod 12 × ZMod 6) ⊕ (ZMod 12 × ZMod 6) → ZMod 8}
    (hD : ∀ u ∈ css.C_Z.dual, diagGate e *ᵥ css.cosetState u ∈ css.toStabCode.codeSpace)
    (q : (ZMod 12 × ZMod 6) ⊕ (ZMod 12 × ZMod 6)) : 4 * e q = 0 :=
  four_mul_eq_zero_of_unit_products hD row_mul_row₁ row_mul_row₂ q

end BB144
