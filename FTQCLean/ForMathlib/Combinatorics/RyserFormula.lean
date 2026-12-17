/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.Powerset

/-!
# Ryser's formula for the permanent

**Theorem** (`RyserFormula.ryser`; Ryser 1963). For an `n × n` matrix `A` over a commutative ring,
`perm A = ∑_{S ⊆ [n]} (-1)^{n - |S|} ∏_j ∑_{i ∈ S} A i j`.

Expanding the product gives `∑_{f : [n] → S} ∏_j A (f j) j`; a map `f` is counted with total sign
`∑_{S ⊇ f([n])} (-1)^{n - |S|} = [f is onto]` (`RyserFormula.sum_sign_superset`), and the onto
maps `[n] → [n]` are the permutations. The formula evaluates the permanent with `O(2^n n²)`
operations instead of `n! n`.

## References

* H. J. Ryser, *Combinatorial Mathematics*, Carus Math. Monographs 14 (1963).
-/

open Finset Equiv

namespace RyserFormula

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- Inclusion–exclusion: the signed count of supersets of `T` detects `T = univ`. -/
theorem sum_sign_superset (T : Finset n) :
    ∑ S : Finset n, (if T ⊆ S then (-1 : R) ^ #Sᶜ else 0) = if T = univ then 1 else 0 := by
  have h1 : ∑ S : Finset n, (if T ⊆ S then (-1 : R) ^ #Sᶜ else 0) =
      ∑ U : Finset n, (if U ⊆ Tᶜ then (-1 : R) ^ #U else 0) := by
    refine Fintype.sum_equiv ⟨compl, compl, compl_compl, compl_compl⟩ _ _ fun S => ?_
    simp only [coe_fn_mk]
    congr 1
    exact propext ⟨fun h => compl_subset_compl.2 h, fun h => compl_subset_compl.1 h⟩
  have h2 := congrArg (Int.cast : ℤ → R) (sum_powerset_neg_one_pow_card (x := Tᶜ))
  push_cast at h2
  rw [h1, ← sum_filter, show univ.filter (· ⊆ Tᶜ) = Tᶜ.powerset by ext; simp, h2]
  simp [compl_eq_empty_iff]

theorem prod_sum_eq (A : Matrix n n R) (S : Finset n) :
    ∏ j, ∑ i ∈ S, A i j = ∑ f : n → n, if ∀ j, f j ∈ S then ∏ j, A (f j) j else 0 := by
  rw [prod_univ_sum, ← sum_filter]
  congr 1
  ext f
  simp [Fintype.mem_piFinset]

/-- **Ryser's formula.** -/
theorem ryser (A : Matrix n n R) :
    A.permanent = ∑ S : Finset n, (-1 : R) ^ #Sᶜ * ∏ j, ∑ i ∈ S, A i j := by
  simp_rw [prod_sum_eq, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  have key : ∀ f : n → n, ∑ S : Finset n,
      (if ∀ j, f j ∈ S then (-1 : R) ^ #Sᶜ * ∏ j, A (f j) j else 0) =
      if Function.Surjective f then ∏ j, A (f j) j else 0 := fun f => by
    have := sum_sign_superset (R := R) (univ.image f)
    simp_rw [← ite_zero_mul, ← sum_mul]
    have himg : ∀ S : Finset n, (univ.image f ⊆ S) ↔ ∀ j, f j ∈ S := fun S => by
      simp [subset_iff]
    simp_rw [himg] at this
    rw [this]
    have : (univ.image f = univ) ↔ Function.Surjective f := by
      rw [← coe_inj, coe_image, coe_univ, Set.image_univ, Set.range_eq_univ]
    by_cases hs : Function.Surjective f
    · simp [this.2 hs, hs]
    · simp [mt this.1 hs, hs]
  simp_rw [key]
  rw [← sum_filter, Matrix.permanent]
  refine sum_bij' (fun σ _ => ⇑σ) (fun f hf => ofBijective f ?_) (fun σ _ => ?_) (fun f _ => ?_)
    (fun σ _ => ?_) (fun f _ => ?_) fun σ _ => rfl
  · have hs : Function.Surjective f := (mem_filter.1 hf).2
    exact ⟨Finite.injective_iff_surjective.2 hs, hs⟩
  · simpa using σ.surjective
  · exact mem_univ _
  · ext; rfl
  · rfl

end RyserFormula
