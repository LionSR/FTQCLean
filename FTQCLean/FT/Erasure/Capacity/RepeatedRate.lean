/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Capacity.RepeatedPattern
import FTQCLean.FT.Erasure.Capacity.OptimumBlocks

/-!
# The regularized stabilizer rate of a flagged array channel

Packing identical blocks into arbitrary subsequences gives an ordinary
limit without an additivity assumption. A single-use code is included
even when the optimizing subsequences have unbounded lengths.
-/

open Finset Filter DiscreteEntropy
open scoped Topology

namespace PatternLoss

variable {ι κ ν Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν] [Fintype Ω] {X : Ω → Finset ι} {u : Ω → ℝ}

/-- Projection of an i.i.d. pattern vector onto any ordered subset
of its copies. The unrestricted coordinates sum out exactly. -/
theorem iid_restrict (hu : ∑ a, u a = 1) (e : κ ↪ ν) (f : (κ → Ω) → ℝ) :
    ∑ a, DiscreteEntropy.iid (M := ν) u a * f (a ∘ e) = ∑ b,
        DiscreteEntropy.iid (M := κ) u b * f b := by
  classical
  obtain ⟨z⟩ : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hu
  rw [← sum_fiberwise univ (fun a : ν → Ω => a ∘ e) (fun a => DiscreteEntropy.iid (M :=
      ν) u a * f (a ∘ e))]
  refine sum_congr rfl fun b _ => ?_
  have he := sum_iid_mul_ind hu (univ.map e) (Function.extend e b (fun _ => z))
  simp only [prod_map, e.injective.extend_apply, Fintype.prod_boole,
    mul_ite, mul_zero, mul_one, ← funext_iff, ← sum_filter] at he
  have hb : (∑ a with a ∘ e = b, DiscreteEntropy.iid (M := ν) u a) = DiscreteEntropy.iid (M :=
      κ) u b := he
  rw [← hb, sum_mul]
  exact sum_congr rfl fun a ha => by rw [show a ∘ e = b from (mem_filter.mp ha).2]

variable (X) (hp : ∀ a, 0 ≤ u a) (hu : ∑ a, u a = 1)

include hp hu in
theorem repeatedOptimum_pack {m n t : ℕ} (h : m * t ≤ n) :
    t * repeatedOptimum X u m ≤ repeatedOptimum X u n := by
  let v : Fin m × Fin t ↪ Fin n := finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb h)
  let f (k : Fin t) : Fin m ↪ Fin n :=
    ⟨fun j => v (j, k), fun _ _ he => congrArg Prod.fst (v.injective he)⟩
  let e : (ι × Fin m) × Fin t ↪ ι × Fin n :=
    (Equiv.prodAssoc _ _ _).toEmbedding.trans ((Function.Embedding.refl ι).prodMap v)
  let B (k : Fin t) (a : Fin n → Ω) := parallel (Fin m) X (a ∘ f k)
  have hsub (k a i) (hi : e (i, k) ∈ parallel (Fin n) X a) : i ∈ B k a := by
    rw [mem_parallel] at hi
    exact mem_parallel.mpr hi
  have hl := stabilizerOptimum_cover (X := parallel (Fin m) X)
    (u := DiscreteEntropy.iid (M := Fin m) u) e B (DiscreteEntropy.iid_nonneg hp) hsub
    fun k g => iid_restrict hu (f k) (fun a => g (parallel (Fin m) X a))
  rw [Fintype.card_fin] at hl
  exact hl

include hp hu in
theorem stabilizerOptimum_le_repeated (m : ℕ) :
    m * stabilizerOptimum X u ≤ repeatedOptimum X u m := by
  let B (k : Fin m) (a : Fin m → Ω) := X (a k)
  have hsub (k a i) (hi : (i, k) ∈ parallel (Fin m) X a) : i ∈ B k a := mem_parallel.mp hi
  have hl := stabilizerOptimum_cover (X := X) (u := u)
    (Function.Embedding.refl _) B (DiscreteEntropy.iid_nonneg hp) hsub
    fun k g => DiscreteEntropy.sum_iid_mul_one hu k (fun b => g (X b))
  rw [Fintype.card_fin] at hl
  exact hl

/-- Best net logical count per array, allowing all finite tensor powers. -/
noncomputable def repeatedRate (X : Ω → Finset ι) (u : Ω → ℝ) : ℝ :=
  ⨆ m : ℕ, repeatedOptimum X u m / m

include hp in
theorem repeatedOptimum_le (m : ℕ) : repeatedOptimum X u m ≤ Fintype.card ι * (m : ℝ) := by
  simpa only [repeatedOptimum, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using
    stabilizerOptimum_le (parallel (Fin m) X) (DiscreteEntropy.iid_nonneg hp)

include hp in
theorem repeatedRate_lub :
    IsLUB (Set.range (fun m : ℕ => repeatedOptimum X u m / m)) (repeatedRate X u) := by
  refine isLUB_ciSup ⟨(Fintype.card ι : ℝ), ?_⟩
  rintro _ ⟨m, rfl⟩
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  exact (div_le_iff₀ (by positivity)).mpr (repeatedOptimum_le X hp m)

include hp hu in
theorem stabilizerOptimum_le_repeatedRate : stabilizerOptimum X u ≤ repeatedRate X u := by
  have h := (repeatedRate_lub X hp).1 (Set.mem_range_self 1)
  simpa using (div_le_div_of_nonneg_right
    (stabilizerOptimum_le_repeated X hp hu 1) (by positivity)).trans h

include hp hu in
/-- **Regularization.** Every sufficiently long block approaches the
supremum. This needs only the packing inequality. -/
theorem tendsto_repeatedRate :
    Tendsto (fun n : ℕ => repeatedOptimum X u n / n) atTop (𝓝 (repeatedRate X u)) := by
  have hlub := repeatedRate_lub X hp
  apply tendsto_order.mpr
  refine ⟨fun a ha => ?_, fun b hb =>
    Eventually.of_forall fun n => (hlub.1 (Set.mem_range_self n)).trans_lt hb⟩
  by_cases ha₀ : a < 0
  · exact Eventually.of_forall fun n =>
      ha₀.trans_le (div_nonneg (stabilizerOptimum_nonneg _ _) (Nat.cast_nonneg n))
  obtain ⟨_, ⟨m, rfl⟩, hm, _⟩ := hlub.exists_between ha
  have hm₀ : 0 < m := Nat.pos_of_ne_zero fun h => by simp [h, ha₀] at hm
  rw [lt_div_iff₀ (by positivity)] at hm
  let b := repeatedOptimum X u m
  have hb : 0 ≤ b := stabilizerOptimum_nonneg _ _
  have hpos : 0 < b - a * m := sub_pos.mpr hm
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop (b * m / (b - a * m)))] with n hn hn'
  rw [div_lt_iff₀ hpos] at hn'
  have hc : (n : ℝ) < (m : ℝ) * (n / m : ℕ) + m := by
    exact_mod_cast show n < m * (n / m) + m by
      have := Nat.mod_add_div n m
      have := Nat.mod_lt n hm₀
      omega
  rw [lt_div_iff₀ (by positivity)]
  refine lt_of_lt_of_le ?_ (repeatedOptimum_pack X hp hu (Nat.mul_div_le n m))
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℝ) m)
  change (m : ℝ) * (a * n) < ↑m * (↑(n / m) * b)
  linarith only [hn', mul_le_mul_of_nonneg_left hc.le hb]

end PatternLoss
