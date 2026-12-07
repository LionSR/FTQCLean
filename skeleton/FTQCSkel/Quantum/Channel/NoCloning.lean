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

/-- The vector `x e_a + y e_b` with two prescribed coordinates and zero elsewhere. -/
private def twoPoint {α : Type*} [DecidableEq α] (a b : α) (x y : ℂ) : α → ℂ :=
  fun c ↦ if c = a then x else if c = b then y else 0

/-- The vector `x e_a + y e_b`, for real `x, y` with `x² + y² = 1` and `a ≠ b`, is a unit
vector. -/
private theorem twoPoint_norm {α : Type*} [Fintype α] [DecidableEq α] {a b : α} (hab : a ≠ b)
    {x y : ℝ} (h : x * x + y * y = 1) :
    star (twoPoint a b (x : ℂ) (y : ℂ)) ⬝ᵥ twoPoint a b (x : ℂ) (y : ℂ) = 1 := by
  rw [dotProduct, Finset.sum_eq_add a b hab]
  · simp [twoPoint, hab.symm, ← Complex.ofReal_mul, ← Complex.ofReal_add, h]
  · intro c _ hc
    simp [twoPoint, hc.1, hc.2]
  · simp
  · simp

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
  classical
  rintro ⟨Φ, hΦ⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  set w : ℝ → ℝ → α → ℂ := fun x y ↦ twoPoint a b (x : ℂ) (y : ℂ) with hw
  have hrot : vecMulVec (w (3 / 5) (4 / 5)) (star (w (3 / 5) (4 / 5))) +
      vecMulVec (w (4 / 5) (-3 / 5)) (star (w (4 / 5) (-3 / 5))) =
      vecMulVec (w 1 0) (star (w 1 0)) + vecMulVec (w 0 1) (star (w 0 1)) := by
    ext c d
    by_cases hca : c = a <;> by_cases hcb : c = b <;> by_cases hda : d = a <;>
      by_cases hdb : d = b <;> simp [hw, twoPoint, vecMulVec_apply, hca, hcb, hda, hdb,
        hab.symm] <;> norm_num
  have key := congrArg (fun M ↦ M (a, b) (a, b)) (congrArg Φ hrot)
  simp only [map_add] at key
  rw [hΦ _ (twoPoint_norm hab (by norm_num)), hΦ _ (twoPoint_norm hab (by norm_num)),
    hΦ _ (twoPoint_norm hab (by norm_num)), hΦ _ (twoPoint_norm hab (by norm_num))] at key
  simp [twoPoint, vecMulVec_apply, hab.symm] at key
  norm_num at key

/-- **No-cloning theorem** (Gottesman, Theorem 2.1, p. 26): for a system with at least two
basis states no quantum operation, trace preserving or not, sends every pure state `ψ` to
`ψ ⊗ ψ`. -/
theorem no_cloning {α : Type} [Fintype α] [Nontrivial α] :
    ¬ ∃ K : KrausFamily α (α × α), ∀ ψ : α → ℂ, star ψ ⬝ᵥ ψ = 1 →
      K.map (vecMulVec ψ (star ψ)) =
        vecMulVec (fun p : α × α ↦ ψ p.1 * ψ p.2) (star fun p : α × α ↦ ψ p.1 * ψ p.2) :=
  fun ⟨K, h⟩ ↦ no_cloning_linear ⟨K.map, h⟩
