/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators

/-!
# Bloom filters

A Bloom filter stores a set by setting the bits `f i` for all hash evaluations `i : ι` of the
inserted keys (`|ι| = n · k` for `n` keys and `k` hash functions) in an array `β` of `m` bits.
A query for a new key evaluates its own `k` hashes `g : κ → β` and answers "present" iff all of
those bits are set. With fully random hashes `f` and `g` are uniform and independent.

* `BloomFilter.card_avoid`: a fixed bit stays zero for `(m - 1) ^ |ι|` of the `m ^ |ι|`
  hash assignments;
* `BloomFilter.sum_card_range`: the expected number of set bits is `m (1 - (1 - 1/m) ^ |ι|)`;
* `BloomFilter.card_falsePos`: the number of false-positive outcomes is `∑_f |range f| ^ |κ|`;
* `BloomFilter.falsePos_ge`: the false-positive probability is **at least** the textbook value
  `(1 - (1 - 1/m) ^ (n k)) ^ k` (Jensen's inequality; Bose et al. 2008 observed that the textbook
  formula is in fact only a lower bound).
-/

open Finset

namespace BloomFilter

variable {ι κ β : Type*} [Fintype ι] [Fintype κ] [Fintype β] [DecidableEq ι] [DecidableEq κ]
  [DecidableEq β]

/-- The set bits. -/
def bits (f : ι → β) : Finset β := univ.image f

/-- Hash assignments that never hit bit `b`. -/
theorem card_avoid (b : β) :
    (univ.filter fun f : ι → β => b ∉ bits f).card = (Fintype.card β - 1) ^ Fintype.card ι := by
  have : (univ.filter fun f : ι → β => b ∉ bits f) = Fintype.piFinset fun _ => univ.erase b := by
    ext f; simp [bits]
  rw [this, Fintype.card_piFinset, prod_const, card_erase_of_mem (mem_univ b), card_univ,
    card_univ]

/-- Summing the number of set bits over all hash assignments. -/
theorem sum_card_range :
    ∑ f : ι → β, (bits f).card =
      Fintype.card β * (Fintype.card β ^ Fintype.card ι -
        (Fintype.card β - 1) ^ Fintype.card ι) := by
  have : ∀ f : ι → β, (bits f).card = ∑ b, if b ∈ bits f then 1 else 0 := fun f => by
    rw [sum_boole, filter_mem_eq_inter, univ_inter, Nat.cast_id]
  simp only [this]
  rw [sum_comm]
  have h : ∀ b : β, ∑ f : ι → β, (if b ∈ bits f then 1 else 0) =
      Fintype.card β ^ Fintype.card ι - (Fintype.card β - 1) ^ Fintype.card ι := fun b => by
    have h2 := card_filter_add_card_filter_not (s := univ) (fun f : ι → β => b ∈ bits f)
    rw [card_univ, Fintype.card_fun, card_avoid] at h2
    rw [sum_boole, Nat.cast_id]
    omega
  simp only [h, sum_const, card_univ, smul_eq_mul]

/-- A query with hashes `g` is a false positive iff all its bits are set. -/
def FalsePos (f : ι → β) (g : κ → β) : Prop := ∀ j, g j ∈ bits f

instance (f : ι → β) (g : κ → β) : Decidable (FalsePos f g) := by
  unfold FalsePos; infer_instance

/-- Counting false-positive outcomes. -/
theorem card_falsePos :
    (univ.filter fun p : (ι → β) × (κ → β) => FalsePos p.1 p.2).card =
      ∑ f : ι → β, (bits f).card ^ Fintype.card κ := by
  rw [card_eq_sum_ones, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun f _ => ?_
  rw [← sum_filter, ← card_eq_sum_ones]
  have : (univ.filter fun g : κ → β => FalsePos f g) = Fintype.piFinset fun _ => bits f := by
    ext g; rw [mem_filter, Fintype.mem_piFinset]; simp [FalsePos]
  rw [this, Fintype.card_piFinset, prod_const, card_univ]

/-- **False-positive probability is at least `(1 - (1 - 1/m) ^ |ι|) ^ |κ|`.** -/
theorem falsePos_ge (hm : 0 < Fintype.card β) :
    (1 - (1 - 1 / (Fintype.card β : ℝ)) ^ Fintype.card ι) ^ Fintype.card κ ≤
      ((univ.filter fun p : (ι → β) × (κ → β) => FalsePos p.1 p.2).card : ℝ) /
        ((Fintype.card β : ℝ) ^ Fintype.card ι * (Fintype.card β : ℝ) ^ Fintype.card κ) := by
  set m := Fintype.card β
  set n := Fintype.card ι
  set K := Fintype.card κ
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hN : (Fintype.card (ι → β) : ℝ) = (m : ℝ) ^ n := by simp [m, n]
  have hJ := Real.pow_arith_mean_le_arith_mean_pow (univ : Finset (ι → β))
    (fun _ => 1 / (m : ℝ) ^ n) (fun f => ((bits f).card : ℝ) / m)
    (fun _ _ => by positivity) (by rw [sum_const, card_univ, nsmul_eq_mul, hN]; field_simp)
    (fun _ _ => by positivity) K
  have hmean : ∑ f : ι → β, 1 / (m : ℝ) ^ n * (((bits f).card : ℝ) / m) =
      1 - (1 - 1 / (m : ℝ)) ^ n := by
    rw [← mul_sum, ← sum_div]
    have := sum_card_range (ι := ι) (β := β)
    have hle : (m - 1) ^ n ≤ m ^ n := Nat.pow_le_pow_left (Nat.sub_le m 1) n
    have hcast : (∑ f : ι → β, ((bits f).card : ℝ)) = m * ((m : ℝ) ^ n - ((m : ℝ) - 1) ^ n) := by
      rw [← Nat.cast_sum, this]
      change (((m * (m ^ n - (m - 1) ^ n) : ℕ)) : ℝ) = _
      push_cast [Nat.cast_sub hle, Nat.cast_sub hm]
      ring
    rw [hcast, one_sub_div hm0.ne', div_pow]
    field_simp
  rw [hmean] at hJ
  refine hJ.trans (le_of_eq ?_)
  rw [card_falsePos, Nat.cast_sum, sum_div, ← mul_sum]
  simp only [div_pow, Nat.cast_pow]
  rw [← sum_div, ← sum_div]
  field_simp
  rfl

end BloomFilter
