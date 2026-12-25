/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.LabelledCycleWalks
import FTQCLean.ForMathlib.Probability.UnionBound
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Peierls bound over simple cycles

Suppose every bad fault set `F` admits a simple cycle `C` of labels in `A`, of length at
least `L`, on which `F` is heavy, and that the heaviness of a fixed cycle has weight at most
`u ^ |C|`. If every vertex meets at most `D + 1` labels of `A`, then the cycles of length `ℓ`
number at most `2 |A| D ^ (ℓ - 1)`, and the weight of the bad sets is at most
`2 |A| / D · (D u) ^ L / (1 - D u)`.

This is the counting argument of Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143,
§5.3, with the number of self-avoiding polygons bounded by non-backtracking walks
(degree `D + 1`) instead of by a numerical connective constant.
-/

namespace LabelledCycles

open Finset

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Finite V] [DecidableEq V]

/-- The geometric tail of the per-length polygon count: for `1 ≤ L` and `D u < 1`,
`∑_{ℓ ∈ [L, M)} 2 a D^(ℓ-1) u^ℓ ≤ 2 a / D · (D u)^L / (1 - D u)`. -/
theorem sum_count_tail_le {a D L M : ℕ} (hD : 1 ≤ D) (hL : 1 ≤ L) {u : ℝ} (hu : 0 ≤ u)
    (hr : D * u < 1) :
    ∑ ℓ ∈ Ico L M, (2 * a : ℝ) * D ^ (ℓ - 1) * u ^ ℓ ≤
      2 * a / D * (D * u) ^ L / (1 - D * u) := by
  have hD0 : (D : ℝ) ≠ 0 := by positivity
  have term (ℓ) (hℓ : ℓ ∈ Ico L M) :
      (2 * a : ℝ) * D ^ (ℓ - 1) * u ^ ℓ = 2 * a / D * (D * u) ^ ℓ := by
    obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by have := (mem_Ico.mp hℓ).1; omega⟩
    rw [Nat.add_sub_cancel, mul_pow, pow_succ']
    field_simp
    ring
  calc _ = 2 * a / D * ∑ ℓ ∈ Ico L M, ((D : ℝ) * u) ^ ℓ := by rw [sum_congr rfl term, mul_sum]
    _ ≤ 2 * a / D * ((D * u) ^ L / (1 - D * u)) :=
        mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one (by positivity) hr) (by positivity)
    _ = _ := (mul_div_assoc _ _ _).symm

/-- **Peierls bound over simple cycles.** If each bad fault set contains, among the labels
of `A`, a simple cycle of length at least `L` on which it is heavy, and each fixed cycle is
heavy with weight at most `u ^ |C|`, then the bad sets have weight at most
`2 |A| / D · (D u) ^ L / (1 - D u)`, where `D + 1` bounds the degrees into `A`. -/
theorem sum_le_of_cycle_witness (ends : ι → V × V) (A : Finset ι) {D : ℕ} (hD : 1 ≤ D)
    (deg : ∀ u, degreeIn ends A u ≤ D + 1) (good : ∀ i ∈ A, (ends i).1 ≠ (ends i).2)
    (w : Finset ι → ℝ) (hw : ∀ F, 0 ≤ w F) (bad : Finset ι → Prop) [DecidablePred bad]
    (heavy : Finset ι → Finset ι → Prop) [∀ C, DecidablePred (heavy C)]
    {u : ℝ} (hu : 0 ≤ u) (hr : D * u < 1) {L : ℕ} (hL : 1 ≤ L)
    (witness : ∀ F, bad F → ∃ C ⊆ A, IsSimpleCycle ends C ∧ L ≤ C.card ∧ heavy C F)
    (fixed : ∀ C ⊆ A, ∑ F with heavy C F, w F ≤ u ^ C.card) :
    ∑ F with bad F, w F ≤ 2 * A.card / D * (D * u) ^ L / (1 - D * u) := by
  let := Fintype.ofFinite V
  let X := Ico L (Fintype.card ι + 1) ×ˢ (univ : Finset V)
  let I := X.sigma fun x => (walks ends A x.1 x.2 none).filter List.Nodup
  calc ∑ F with bad F, w F
      ≤ ∑ F ∈ I.biUnion (fun j => univ.filter (heavy j.2.toFinset)), w F := by
        refine sum_le_sum_of_subset_of_nonneg (fun F hF => ?_) fun F _ _ => hw F
        obtain ⟨C, hCA, cyc, long, hv⟩ := witness F (mem_filter.mp hF).2
        obtain ⟨y, l, hl, nd, hlC⟩ := exists_walk_of_isSimpleCycle cyc hCA
        refine mem_biUnion.mpr ⟨⟨(C.card, y), l⟩, mem_sigma.mpr ⟨mem_product.mpr
          ⟨mem_Ico.mpr ⟨long, Nat.lt_succ_of_le (card_le_univ C)⟩, mem_univ _⟩,
          mem_filter.mpr ⟨hl, nd⟩⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
        rw [hlC]
        exact hv
    _ ≤ ∑ j ∈ I, ∑ F with heavy j.2.toFinset F, w F := sum_biUnion_le_sum_of_nonneg _ _ _ hw
    _ ≤ ∑ j ∈ I, u ^ j.1.1 := by
        refine sum_le_sum fun j hj => ?_
        obtain ⟨hw', nd⟩ := mem_filter.mp (mem_sigma.mp hj).2
        have hcard : j.2.toFinset.card = j.1.1 := by
          rw [List.toFinset_card_of_nodup nd, length_of_mem_walks hw']
        rw [← hcard]
        exact fixed _ fun i hi => subset_of_mem_walks hw' i (List.mem_toFinset.mp hi)
    _ = ∑ x ∈ X, (((walks ends A x.1 x.2 none).filter List.Nodup).card : ℝ) * u ^ x.1 := by
        rw [sum_sigma]
        simp only [sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ X, ((degreeIn ends A x.2 : ℝ) * D ^ (x.1 - 1)) * u ^ x.1 := by
        refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_right ?_ (pow_nonneg hu _)
        obtain ⟨k, hk⟩ : ∃ k, x.1 = k + 1 :=
          ⟨x.1 - 1, by have := (mem_Ico.mp (mem_product.mp hx).1).1; omega⟩
        have h1 := card_filter_le (walks ends A x.1 x.2 none) List.Nodup
        have h2 := card_walks_none deg k x.2
        rw [hk] at h1
        rw [hk, Nat.add_sub_cancel]
        exact_mod_cast h1.trans h2
    _ = ∑ ℓ ∈ Ico L (Fintype.card ι + 1), (2 * A.card : ℝ) * D ^ (ℓ - 1) * u ^ ℓ := by
        rw [sum_product]
        refine sum_congr rfl fun ℓ _ => ?_
        simp only
        rw [← sum_mul, ← sum_mul]
        congr 2
        exact_mod_cast sum_degreeIn ends A good
    _ ≤ _ := sum_count_tail_le hD hL hu hr

end LabelledCycles
