/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Preparation.CutSyndrome
import QICLean.ManyBody.Entropy.Cut.RegionRank

/-!
# Strong converse for preparation across correctable blocks

Cut ranks multiply at most under disjoint unions. The forced ebits, in contrast,
survive random coarsening up to a loss that depends only on check locality.
The resulting tradeoff is exponential in the number of encoded qubits, even for
approximate preparation and a nonzero allowance of violated checks.
-/

open Finset Matrix ManyBody Pauli
open scoped ComplexOrder

namespace StabCode

variable {ι β κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

/-- Product of the Schmidt ranks over the single blocks. Grouping the blocks
can only decrease this quantity. -/
noncomputable def blockRankProd (f : ι → β) (φ : EuclideanSpace ℂ (ι → F2)) : ℕ :=
  ∏ i, cutRank (X := fun _ => F2) (Fintype.fiber f i) φ

theorem blockRankProd_comp_le (f : ι → β) (φ : EuclideanSpace ℂ (ι → F2))
    {γ : Type*} [Fintype γ] [DecidableEq γ] (c : β → γ) :
    blockRankProd (c ∘ f) φ ≤ blockRankProd f φ := by
  let D (A : Finset ι) := cutRank (X := fun _ => F2) A φ
  have hu (A B : Finset ι) (hd : Disjoint A B) : D (A ∪ B) ≤ D A * D B := by
    simp only [D, ← rank_regionState_eq_cutRank]
    exact rank_regionMatrix_union_le (fun _ => F2) (posSemidef_vecMulVec_self_star _) A B hd
  have hI (I : Finset β) : D (I.biUnion (Fintype.fiber f)) ≤ ∏ i ∈ I, D (Fintype.fiber f i) := by
    induction I using Finset.induction_on with
    | empty =>
      rw [biUnion_empty, prod_empty]
      exact cutRank_empty_le_one _
    | insert i I hi ih =>
      have hd : Disjoint (Fintype.fiber f i) (I.biUnion (Fintype.fiber f)) := by
        refine (disjoint_biUnion_right ..).2 fun j hj => ?_
        exact disjoint_left.2 fun q hqi hqj => hi
          ((Fintype.mem_fiber.1 hqj).symm.trans (Fintype.mem_fiber.1 hqi) ▸ hj)
      rw [biUnion_insert, prod_insert hi]
      exact (hu _ _ hd).trans (Nat.mul_le_mul_left _ ih)
  unfold blockRankProd
  change _ ≤ ∏ i, D (Fintype.fiber f i)
  rw [← Finset.prod_fiberwise univ c (fun i => D (Fintype.fiber f i))]
  refine Finset.prod_le_prod fun a _ => ?_
  have hA : Fintype.fiber (c ∘ f) a = (univ.filter fun i => c i = a).biUnion (Fintype.fiber f) := by
    ext q
    simp [and_comm]
  rw [hA]
  exact hI _

variable {S : StabCode ι} {G : κ → Pauli ι} {w t : ℕ}

/-- There is a union of blocks witnessing the full tradeoff between the
required and available Schmidt ranks. The exponent can use the entire sum
of single-block ebits, which is at least the number of encoded qubits. -/
theorem IsGeneratedBy.exists_block_rank_gap (hG : S.IsGeneratedBy G) (f : ι → β)
    (hc : ∀ i, S.IsCorrectable (Fintype.fiber f i : Set ι))
    (hw : ∀ j, ((G j).support.image f).card ≤ w + 1) (ht : 0 < t)
    (φ : EuclideanSpace ℂ (ι → F2)) {p q : ℝ} (hp : 0 ≤ p) (hq : 1 ≤ q)
    (h : (p ^ t * blockRankProd f φ) ^ t ≤
      q ^ ((t - 2 * w) * ∑ i, S.cutEbits (Fintype.fiber f i))) :
    ∃ U : Finset β, p * cutRank (X := fun _ => F2) (U.biUnion (Fintype.fiber f)) φ ≤
      q ^ S.cutEbits (U.biUnion (Fintype.fiber f)) := by
  obtain ⟨c, hsum⟩ := exists_coarsening_cutEbits hG f hc hw ht
  let A (a : Fin t) := Fintype.fiber (c ∘ f) a
  let R (a : Fin t) := cutRank (X := fun _ => F2) (A a) φ
  have hq' := lt_of_lt_of_le zero_lt_one hq
  have hprod : ∏ a, p * (R a : ℝ) ≤ ∏ a, q ^ S.cutEbits (A a) := by
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← Nat.cast_prod,
      prod_pow_eq_pow_sum]
    have hr : ∏ a, R a ≤ blockRankProd f φ := blockRankProd_comp_le f φ c
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hr) (pow_nonneg hp _)).trans ?_
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) ht.ne').mp
    apply h.trans
    rw [← pow_mul, Nat.mul_comm _ t]
    exact pow_le_pow_right₀ hq hsum
  have : NeZero t := ⟨ht.ne'⟩
  obtain ⟨a, ha⟩ : ∃ a, p * (R a : ℝ) ≤ q ^ S.cutEbits (A a) := by
    by_contra! hgt
    exact (not_lt_of_ge hprod) (prod_lt_prod_of_nonempty₀
      (fun i _ => pow_pos hq' _) (fun i _ => hgt i) univ_nonempty)
  refine ⟨univ.filter fun i => c i = a, ?_⟩
  have he : (univ.filter (fun i => c i = a)).biUnion (Fintype.fiber f) = A a := by
    ext q
    simp [A, and_comm]
  rw [he]
  exact ha

/-- **Strong converse for low-energy preparation.** The budget is the
product of the original cut ranks. The bound holds for every target pattern
and is homogeneous in the input. The generating-function parameter `x`
can be chosen to optimize the allowable radius. -/
theorem IsGeneratedBy.block_syndrome_converse [Fintype κ] [DecidableEq κ]
    (hG : S.IsGeneratedBy G) (f : ι → β)
    (hc : ∀ i, S.IsCorrectable (Fintype.fiber f i : Set ι))
    (hw : ∀ j, ((G j).support.image f).card ≤ w + 1) (ht : 0 < t)
    (φ : EuclideanSpace ℂ (ι → F2)) {p q x : ℝ} (hp : 0 ≤ p) (hq : 1 ≤ q)
    (hx : 0 ≤ x) (hqx : q * (1 + x) ^ 2 ≤ 2)
    (h : (p ^ t * blockRankProd f φ) ^ t ≤
      q ^ ((t - 2 * w) * ∑ i, S.cutEbits (Fintype.fiber f i))) (z : κ → F2) (b : ℕ) :
    p * x ^ b * syndromeBallMass G φ z b ≤ ‖φ‖ ^ 2 := by
  by_cases hφ : φ = 0
  · simp [hφ, syndromeBallMass, syndromeMass]
  obtain ⟨U, hU⟩ := hG.exists_block_rank_gap f hc hw ht φ hp hq h
  let A := U.biUnion (Fintype.fiber f)
  have hpos : (0 : ℝ) < cutRank (X := fun _ => F2) A φ :=
    Nat.cast_pos.2 (cutRank_pos (by exact mt (WithLp.ofLp_eq_zero 2).1 hφ))
  have hm : 0 ≤ syndromeBallMass G φ z b :=
    sum_nonneg fun _ _ => syndromeMass_nonneg _ _ _
  apply (mul_le_mul_iff_right₀ hpos).mp
  rw [← mul_assoc, ← mul_assoc, mul_comm _ p, mul_assoc]
  exact (mul_le_mul_of_nonneg_right hU (mul_nonneg (pow_nonneg hx _) hm)).trans
    (hG.weighted_syndromeBallMass_le A φ z b hx hq hqx)

private theorem power_budget {q : ℝ} {B R r t m a E : ℕ}
    (hq : 1 ≤ q) (hm : 0 < m) (hqa : (2 : ℝ) ^ a ≤ q ^ m)
    (hR : R ≤ 2 ^ B) (h : m * t * (B + t * r) ≤ a * E) :
    ((2 ^ r : ℝ) ^ t * R) ^ t ≤ q ^ E := by
  have hq' : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hR' : (R : ℝ) ≤ 2 ^ B := by exact_mod_cast hR
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hm.ne').mp
  calc
    _ ≤ (((2 ^ r : ℝ) ^ t * 2 ^ B) ^ t) ^ m := by gcongr
    _ = (2 : ℝ) ^ (m * t * (B + t * r)) := by
      rw [← pow_mul (2 : ℝ) r t, ← pow_add, ← pow_mul, ← pow_mul]
      congr 1
      ring
    _ ≤ 2 ^ (a * E) := pow_le_pow_right₀ (by norm_num) h
    _ = ((2 : ℝ) ^ a) ^ E := pow_mul _ _ _
    _ ≤ (q ^ m) ^ E := by gcongr
    _ = _ := by rw [← pow_mul, Nat.mul_comm, pow_mul]

/-- **Exponential bound for the whole code.** If the original single-block
ranks have product at most `2^B`, the probability of passing the code test is
at most `2^(-r)` for every integer satisfying the displayed tradeoff. Taking
`t = 4w` gives the simple sufficient condition `2B + 8wr ≤ k`. -/
theorem IsGeneratedBy.mul_normSq_projector_le_of_blockRankProd
    (hG : S.IsGeneratedBy G) (f : ι → β)
    (hc : ∀ i, S.IsCorrectable (Fintype.fiber f i : Set ι))
    (hw : ∀ j, ((G j).support.image f).card ≤ w + 1) (ht : 0 < t)
    (φ : EuclideanSpace ℂ (ι → F2)) {B r : ℕ} (hR : blockRankProd f φ ≤ 2 ^ B)
    (h : t * (B + t * r) ≤ (t - 2 * w) * S.numLogical) :
    2 ^ r * ‖toEuclideanLin S.projector φ‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
  by_cases hφ : φ = 0
  · simp [hφ]
  have h' := h.trans (Nat.mul_le_mul_left _ (S.numLogical_le_sum_block_cutEbits f hc))
  have hp := power_budget (q := 2) (m := 1) (a := 1) (r := r) (t := t) (by norm_num)
    (by decide) (by norm_num) hR (by simpa using h' :
      1 * t * (B + t * r) ≤ 1 * ((t - 2 * w) * ∑ i, S.cutEbits (Fintype.fiber f i)))
  obtain ⟨U, hU⟩ := hG.exists_block_rank_gap f hc hw ht φ (by positivity) (by norm_num) hp
  let A := U.biUnion (Fintype.fiber f)
  have hpos : (0 : ℝ) < cutRank (X := fun _ => F2) A φ :=
    Nat.cast_pos.2 (cutRank_pos (mt (WithLp.ofLp_eq_zero 2).1 hφ))
  apply (mul_le_mul_iff_right₀ hpos).mp
  rw [← mul_assoc, mul_comm _ (2 ^ r : ℝ)]
  exact (mul_le_mul_of_nonneg_right hU (sq_nonneg _)).trans
    (S.mul_normSq_projector_le_cutRank A φ)

/-- **Robust strong converse with integer parameters.** For `t = 4w`, the
condition simplifies to `5B + 20w(r + 4b) ≤ 2k`. In particular, block-product
states can pass even a test allowing `b` violations with probability at most
`2^(-r)` whenever `10w(r + 4b) ≤ k`. -/
theorem IsGeneratedBy.mul_syndromeBallMass_le_of_blockRankProd [Fintype κ] [DecidableEq κ]
    (hG : S.IsGeneratedBy G) (f : ι → β)
    (hc : ∀ i, S.IsCorrectable (Fintype.fiber f i : Set ι))
    (hw : ∀ j, ((G j).support.image f).card ≤ w + 1) (ht : 0 < t)
    (φ : EuclideanSpace ℂ (ι → F2)) (z : κ → F2) {B r b : ℕ}
    (hR : blockRankProd f φ ≤ 2 ^ B)
    (h : 5 * t * (B + t * (r + 4 * b)) ≤ 4 * ((t - 2 * w) * S.numLogical)) :
    2 ^ r * syndromeBallMass G φ z b ≤ ‖φ‖ ^ 2 := by
  have h' := h.trans (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _
    (S.numLogical_le_sum_block_cutEbits f hc)))
  have hp := power_budget (q := 512 / 289) (a := 4) (m := 5) (by norm_num)
    (by decide) (by norm_num) hR h'
  have hb := hG.block_syndrome_converse f hc hw ht φ (x := 1 / 16)
    (by positivity) (by norm_num) (by norm_num) (by norm_num) hp z b
  rw [pow_add, pow_mul, mul_assoc _ _ ((_ / _ : ℝ) ^ b), ← mul_pow] at hb
  norm_num at hb
  exact hb

end StabCode
