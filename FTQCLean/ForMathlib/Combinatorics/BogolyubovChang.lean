/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.ChangLemma

/-!
# The Bogolyubov–Chang lemma in `𝔽₂ⁿ`

For nonempty `A ⊆ 𝔽₂ⁿ` of density `α = |A|/2ⁿ`, the sumset `A + A + A + A` (`= 2A - 2A`)
contains a subspace of codimension at most `2 α⁻¹ log(1/α)`, improving the `α⁻²` of the plain
Bogolyubov lemma.

Proof: the subspace is the annihilator of a basis `Λ` of the span of the large spectrum
`{v : |Â(v)| ≥ √α |A|}`. It lies in `4A` because it annihilates the whole spectrum
(`Bogolyubov.mem_of_forall_spec`), and Chang's lemma with `ε = √α` bounds `|Λ| α ≤ 2 log(1/α)`.

## Main result

* `BogolyubovChang.bogolyubov_chang`.
-/

open Finset Real Module
open scoped Pointwise
open Bogolyubov (S annihilator mem_annihilator two_pow_le_card_annihilator mem_of_forall_spec)

namespace BogolyubovChang

variable {n : ℕ}

/-- **Bogolyubov–Chang**: `A + A + A + A` contains a subgroup `V` of codimension `k` with
`k α ≤ 2 log(1/α)`, `α = |A|/2ⁿ`. -/
theorem bogolyubov_chang (A : Finset (Fin n → ZMod 2)) (hA : A.Nonempty) :
    ∃ V : AddSubgroup (Fin n → ZMod 2), (∀ x ∈ V, x ∈ A + A + A + A) ∧
      ∃ k : ℕ, (k : ℝ) * (#A / 2 ^ n) ≤ 2 * Real.log (2 ^ n / #A) ∧
        2 ^ n ≤ 2 ^ k * Nat.card V := by
  classical
  have ha : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  set Spec : Finset (Fin n → ZMod 2) := {v | (#A : ℝ) ^ 3 / 2 ^ n ≤ S A v ^ 2}
  obtain ⟨b, hb, hspan, hind⟩ := exists_linearIndependent (ZMod 2) (Spec : Set (Fin n → ZMod 2))
  have hind' : LinearIndepOn (ZMod 2) id b := hind
  set Λ := b.toFinset
  refine ⟨annihilator Λ, fun x hx => mem_of_forall_spec A hA x fun v hv => ?_, #Λ, ?_,
    two_pow_le_card_annihilator Λ⟩
  · -- `x` annihilates the span of `Λ`, which contains the spectrum
    have hvs : v ∈ Submodule.span (ZMod 2) b := by
      rw [hspan]; exact Submodule.subset_span (by simp [Spec, hv])
    clear hv
    induction hvs using Submodule.span_induction with
    | mem w hw => exact mem_annihilator.mp hx w (Set.mem_toFinset.mpr hw)
    | zero => exact zero_dotProduct x
    | add u w _ _ hu hw => rw [add_dotProduct, hu, hw, add_zero]
    | smul c u _ hu => rw [smul_dotProduct, hu, smul_zero]
  · set ε := Real.sqrt (#A / 2 ^ n)
    have hε2 : ε ^ 2 = #A / 2 ^ n := Real.sq_sqrt (by positivity)
    have hε : 0 < ε := Real.sqrt_pos.mpr (by positivity)
    rw [← hε2]
    refine Chang.chang hA hε ?_ fun v hv => ?_
    · rw [linearIndependent_subtype_iff, Set.coe_toFinset]; exact hind'
    · have hv' := hb (Set.mem_toFinset.mp hv)
      simp only [Spec, coe_filter, Set.mem_ofPred_eq] at hv'
      have hsq : (ε * #A) ^ 2 ≤ |S A v| ^ 2 := by
        rw [sq_abs, mul_pow, hε2]
        have e : (#A : ℝ) / 2 ^ n * #A ^ 2 = #A ^ 3 / 2 ^ n := by ring
        rw [e]; exact hv'.2
      exact (pow_le_pow_iff_left₀ (by positivity) (abs_nonneg _) two_ne_zero).mp hsq

end BogolyubovChang
