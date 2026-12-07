/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Quantum.Channel.KrausFamily

/-!
# The no-cloning theorem

No quantum operation sends every pure state `ψ` of a system with at least two basis states to
two copies `ψ ⊗ ψ`. The obstruction is linearity alone, so the theorem is stated first for an
arbitrary linear map on matrices and then specialized to Kraus families.

Source: Gottesman, Section 2.1, Theorem 2.1 (p. 26).

## Main statements

* `no_cloning_linear`: no linear map on matrices sends the projector onto every unit vector
  `ψ` to the projector onto `ψ ⊗ ψ`.
* `no_cloning`: no Kraus family does.
-/

open Matrix

-- SKEL unit=quantum.no_cloning size=M route=pick basis states `a ≠ b`; the unit vectors
--   `u = (3/5) e_a + (4/5) e_b` and `v = (4/5) e_a - (3/5) e_b` satisfy
--   `u u† + v v† = e_a e_a† + e_b e_b†`; apply `Φ` and compare the diagonal entry at `(a, b)`:
--   it is `0` on the right and `2 * (12/25)²` on the left
/-- **No-cloning theorem** (Gottesman, Theorem 2.1, p. 26), in its linear form: for a system
with at least two basis states there is no linear map on matrices that sends the projector
onto each unit vector `ψ` to the projector onto `ψ ⊗ ψ`.

**Book ambiguity:** the theorem is stated in the book for quantum operations, and its proof
is given for linear maps on state vectors. The statement here, for all linear maps on density
matrices, contains both. A system with a single basis state can be cloned, so the system is
assumed to have two distinct basis states. -/
theorem no_cloning_linear {α : Type*} [Fintype α] [Nontrivial α] :
    ¬ ∃ Φ : Matrix α α ℂ →ₗ[ℂ] Matrix (α × α) (α × α) ℂ, ∀ ψ : α → ℂ, star ψ ⬝ᵥ ψ = 1 →
      Φ (vecMulVec ψ (star ψ)) =
        vecMulVec (fun p : α × α ↦ ψ p.1 * ψ p.2) (star fun p : α × α ↦ ψ p.1 * ψ p.2) := by
  sorry

/-- **No-cloning theorem** (Gottesman, Theorem 2.1, p. 26): for a system with at least two
basis states no quantum operation, trace preserving or not, sends every pure state `ψ` to
`ψ ⊗ ψ`. -/
theorem no_cloning {α : Type} [Fintype α] [Nontrivial α] :
    ¬ ∃ K : KrausFamily α (α × α), ∀ ψ : α → ℂ, star ψ ⬝ᵥ ψ = 1 →
      K.map (vecMulVec ψ (star ψ)) =
        vecMulVec (fun p : α × α ↦ ψ p.1 * ψ p.2) (star fun p : α × α ↦ ψ p.1 * ψ p.2) :=
  fun ⟨K, h⟩ ↦ no_cloning_linear ⟨K.map, h⟩
