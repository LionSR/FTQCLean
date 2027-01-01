/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Environment.BoxCauses
import FTQCLean.FT.LocalDecoder.SweepingMachine.Environment.DeclaredRecursion

/-!
# Declared boxes of the Gaussian field: the means of the weights and the forced locations

This file puts the boxes of `BoxHierarchyNonAdj.lean` and the causes of `BoxCauses.lean` into the
recursion of `DeclaredRecursion.lean` (`docs/research/baths/quantum_dephasing_bath.md`, route B).

* `boxWeight K R θ t c₀ x k b`: the weight of the box `b` of level `k` for the field `x`, with the
  cap `t` and the weight `c₀` of a box of level `0` that is not declared.
* `integral_boxWeight_le`: **the means of the weights decay doubly exponentially**:
  `2 C E w_k(b) ≤ exp(-(A / (2 β^19)) β^(20 k))`, with `C = stepConst t R³ · R⁶`, if `β^20 ≤ 2`,
  `c₀ ≤ exp(-A)` and `4 · 2^308 C ≤ exp(A / 2)`.
* `bad_union_iff_of_causes`: **locations with a cause of a scale of level at most `k` do not change
  the bad boxes of level `k`**: they lie in declared boxes. With `exists_cause_of_abs`, this applies
  to the locations where the field is large.
-/

open Finset MeasureTheory SignedNoise SignedNoise.Declared

namespace LocalDecoder.Sweep.Circuit

open Torus Memory
open Toric.Extraction (Slot)

attribute [local instance] Classical.propDecidable

variable {L T J : ℕ} [NeZero L] (K : ScaleWeights L T J)

namespace ScaleWeights

/-- **The weight of a box for the field `x`**: `fieldWeight` for the boxes of side `R^k`, the
adjacency `boxAdj` and the causes `boxCause`. -/
noncomputable def boxWeight (R θ t c₀ : ℝ) (x : Var L T J → ℝ) (k : ℕ) (b : ℕ × ℕ × ℕ) : ℝ :=
  fieldWeight kidsOf (boxAdj (L := L)) (K.boxCause R θ) t c₀ x k b

/-- The declared boxes for the field `x`. -/
def boxDeclared (R θ t c₀ : ℝ) (x : Var L T J → ℝ) : ℕ → ℕ × ℕ × ℕ → Prop :=
  fieldDeclared kidsOf (boxAdj (L := L)) (K.boxCause R θ) t c₀ x

/-- The constant of the recursion for the boxes: `stepConst t R³ · R⁶`. -/
noncomputable def boxConst (t : ℝ) : ℝ := stepConst t (boxRatio ^ 3) * ((boxRatio ^ 3 : ℕ) : ℝ) ^ 2

theorem boxConst_nonneg (t : ℝ) : 0 ≤ boxConst t :=
  mul_nonneg (zero_le_one.trans (le_max_right _ _)) (by positivity)

/-- **The means of the weights of the boxes decay doubly exponentially.** -/
theorem integral_boxWeight_le {A β R θ t c₀ : ℝ} (hA : 0 ≤ A) (hβ : 1 < β) (hβ20 : β ^ 20 ≤ 2)
    (hθ0 : 0 < θ) (hθβ : β * θ ^ 2 ≤ 1) (hR0 : 0 ≤ R) (hR : 2 * (A + 92 + 42 / (β - 1)) ≤ R ^ 2)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hc₀ : 0 ≤ c₀) (hc₀A : c₀ ≤ Real.exp (-A))
    (hC : 4 * 2 ^ 308 * boxConst t ≤ Real.exp (A / 2)) (k : ℕ) (b : ℕ × ℕ × ℕ) :
    2 * boxConst t * ∫ x, K.boxWeight R θ t c₀ x k b ∂(fieldLaw L T J) ≤
      Real.exp (-(A / (2 * β ^ 19)) * (β ^ 20) ^ k) := by
  have hC0 := boxConst_nonneg t
  have hβ1 : 1 ≤ β := hβ.le
  have hexpA : Real.exp (-A) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hc₀1 : c₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hc₀, hc₀A.trans hexpA⟩
  set c := A / (2 * β ^ 19) with hc
  have hc0 : 0 ≤ c := by positivity
  have hcA : c ≤ A / 2 := by
    rw [hc]
    exact div_le_div_of_nonneg_left hA (by norm_num) (by
      have := one_le_pow₀ (n := 19) hβ1; linarith)
  -- the hypotheses of `integral_fieldWeight_le`
  have h0 : ∀ b, 2 * boxConst t * ((fieldLaw L T J).real (K.boxCause R θ 0 b) + c₀) ≤
      Real.exp (-c) := fun b => by
    have h1 := K.prob_boxCause_zero_le hβ hθ0 hθβ hR0 hR b
    have h2 : 4 * boxConst t ≤ Real.exp (A / 2) := by
      have : (1 : ℝ) ≤ 2 ^ 308 := one_le_pow₀ (by norm_num)
      generalize (2 : ℝ) ^ 308 = M at this hC
      nlinarith
    calc 2 * boxConst t * ((fieldLaw L T J).real (K.boxCause R θ 0 b) + c₀)
        ≤ 2 * boxConst t * (Real.exp (-A) + Real.exp (-A)) := by gcongr
      _ = 4 * boxConst t * Real.exp (-A) := by ring
      _ ≤ Real.exp (A / 2) * Real.exp (-A) := by gcongr
      _ = Real.exp (-(A / 2)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-c) := Real.exp_le_exp.2 (by linarith)
  have hp : ∀ k b, 4 * boxConst t * (fieldLaw L T J).real (K.boxCause R θ (k + 1) b) ≤
      Real.exp (-c * (β ^ 20) ^ (k + 1)) := fun k b => by
    have h1 := K.prob_boxCause_succ_le hA hβ hθ0 hθβ hR0 hR k b
    have hM : (0 : ℝ) ≤ 2 ^ 308 := by positivity
    generalize (2 : ℝ) ^ 308 = M at h1 hC hM
    have hB : 1 ≤ β ^ (20 * k + 1) := one_le_pow₀ hβ1
    have h3 : c * (β ^ 20) ^ (k + 1) = A / 2 * β ^ (20 * k + 1) := by
      rw [hc, ← pow_mul]
      have : β ^ (20 * (k + 1)) = β ^ 19 * β ^ (20 * k + 1) := by
        rw [← pow_add]; ring_nf
      rw [this]
      field_simp
    calc 4 * boxConst t * (fieldLaw L T J).real (K.boxCause R θ (k + 1) b)
        ≤ 4 * boxConst t * (M * Real.exp (-(A * β ^ (20 * k + 1)))) := by gcongr
      _ = 4 * M * boxConst t * Real.exp (-(A * β ^ (20 * k + 1))) := by ring
      _ ≤ Real.exp (A / 2 * β ^ (20 * k + 1)) * Real.exp (-(A * β ^ (20 * k + 1))) := by
          gcongr
          exact hC.trans (Real.exp_le_exp.2 (le_mul_of_one_le_right (by positivity) hB))
      _ = Real.exp (-c * (β ^ 20) ^ (k + 1)) := by
          rw [← Real.exp_add, neg_mul, h3]; ring_nf
  have h := integral_fieldWeight_le (kids := kidsOf) (adj := boxAdj (L := L))
    (HC := K.boxCause R θ) (ν := varLaw) ht0 ht1 hc₀1 (K.measurableSet_boxCause R θ)
    (S := fun k b => boxVars (T := T) (J := J) k b) (K.eventOn_boxCause R θ)
    (fun k b c hc => boxVars_subset hc) (fun k b c _ c' _ _ h => disjoint_boxVars h)
    (Δ := boxRatio ^ 3) (n := boxRatio ^ 3)
    (fun k b c _ => (card_filter_le _ _).trans (card_kidsOf_le b)) card_kidsOf_le hc0
    (by positivity) hβ20 h0 hp k b
  exact h

/-- A cause of a box declares it. -/
theorem boxDeclared_of_mem {R θ t c₀ : ℝ} {x : Var L T J → ℝ} {k : ℕ} {b : ℕ × ℕ × ℕ}
    (h : x ∈ K.boxCause R θ k b) : K.boxDeclared R θ t c₀ x k b := by
  cases k with
  | zero => exact h
  | succ k => exact Or.inl h

/-- **Locations with a cause of a low scale do not change the bad boxes.** If every location of
`G` has a cause of a scale in the band of some level `j ≤ k`, then a box of level `k` is bad with
the faults `Φ ∪ G` if and only if it is bad with `Φ`. -/
theorem bad_union_iff_of_causes {R θ t c₀ : ℝ} {x : Var L T J → ℝ}
    {Φ G : Finset (Fin T × Slot L)} {k : ℕ}
    (hG : ∀ l ∈ G, ∃ j ≤ k, ∃ i ∈ band j, x ∈ K.causes 0 R θ i l) (b : ℕ × ℕ × ℕ) :
    Bad (fun l => boxOf (placeOf l)) kidsOf (boxAdj (L := L)) (K.boxDeclared R θ t c₀ x) k b
        (Φ ∪ G) ↔
      Bad (fun l => boxOf (placeOf l)) kidsOf (boxAdj (L := L)) (K.boxDeclared R θ t c₀ x) k b
        Φ := by
  refine bad_union_iff (box := fun j l => boxUp^[j] (boxOf (placeOf l))) (fun l => rfl)
    (fun j b c l hc hl => ?_) k b fun l hl _ => ?_
  · exact (Function.iterate_succ_apply' boxUp j _).trans
      ((congrArg boxUp hl).trans (mem_kidsOf.1 hc))
  · obtain ⟨j, hj, i, hi, hx⟩ := hG l hl
    exact ⟨j, hj, K.boxDeclared_of_mem (K.mem_boxCause_of_mem_causes hi hx)⟩

end ScaleWeights

end LocalDecoder.Sweep.Circuit
