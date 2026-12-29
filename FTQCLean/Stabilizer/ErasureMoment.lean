/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.HashingBound
import FTQCLean.Stabilizer.ErasureRank

/-!
# The erasure moment of a random stabilizer

Fix an arbitrary set E of e sites. Write g for its logical dimension
and s for its stabilizer dimension. A code has exactly 2^s (2^g − 1)
nontrivial logical Pauli representatives supported on E. Counting by
Pauli vectors instead of codes evaluates the mean of this quantity over
all [[n,k]] stabilizer codes by Gottesman's (7.3).

The same averaging argument applies to arbitrary weights on sets. In
particular, the sets need not arise from independent erasures.
-/

open Finset Module

namespace StabCode

variable {ι : Type*} [Fintype ι]

section

variable [DecidableEq ι]

open Classical in
private noncomputable def vectors (V : Submodule F2 (Symp ι F2)) : Finset (Symp ι F2) :=
  univ.filter fun v => v ∈ V

private theorem card_vectors (V : Submodule F2 (Symp ι F2)) :
    (vectors V).card = 2 ^ finrank F2 V := by
  classical
  have h : (vectors V).card = Fintype.card V :=
    (Fintype.card_subtype (fun v => v ∈ V)).symm
  rw [h, Module.card_eq_pow_finrank (K := F2), ZMod.card]

/-- All physical Pauli vectors supported on E, including zero. -/
theorem card_filter_support_subset (E : Finset ι) :
    #(univ.filter fun v : Symp ι F2 => Symp.support v ⊆ E) = 4 ^ #E := by
  have he : (univ.filter fun v : Symp ι F2 => Symp.support v ⊆ E) =
      vectors (Symp.supported (E : Set ι)) := by
    ext v
    simp [vectors, Symp.mem_supported_iff]
  rw [he, card_vectors, Symp.finrank_supported, pow_mul]
  norm_num

private noncomputable def errors (E : Finset ι) : Finset (Symp ι F2) :=
  (univ.filter fun v => Symp.support v ⊆ E).erase 0

private theorem card_errors (E : Finset ι) : (errors E).card = 4 ^ E.card - 1 := by
  classical
  have h : (0 : Symp ι F2) ∈ univ.filter fun v : Symp ι F2 => Symp.support v ⊆ E :=
    mem_filter.2 ⟨mem_univ _, coe_subset.1 (Symp.mem_supported_iff.1 (zero_mem _))⟩
  rw [errors, card_erase_of_mem h, card_filter_support_subset]

open Classical in
private theorem sum_logical_reps (S : StabCode ι) (E : Finset ι) :
    (∑ v ∈ errors E, if v ∈ Symp.dual S.hat ∧ v ∉ S.hat then (1 : ℝ) else 0) =
      2 ^ S.stabilizerCount E * (2 ^ S.logicalCount E - 1) := by
  let N := Symp.dual S.hat ⊓ Symp.supported (E : Set ι)
  let W := S.hat ⊓ Symp.supported (E : Set ι)
  have hw : W ≤ N := S.hat_inf_le_dual_inf E
  have hs : vectors W ⊆ vectors N :=
    fun v hv => mem_filter.2 ⟨mem_univ _, hw (mem_filter.1 hv).2⟩
  have he : (errors E).filter (fun v => v ∈ Symp.dual S.hat ∧ v ∉ S.hat) =
      vectors N \ vectors W := by
    ext v
    simp only [errors, mem_filter, mem_erase, mem_univ, true_and, vectors, mem_sdiff, N, W,
      Submodule.mem_inf, Symp.mem_supported_iff, coe_subset]
    by_cases hv : v = 0
    · simp [hv]
    tauto
  rw [sum_boole, he, card_sdiff_of_subset hs, Nat.cast_sub (card_le_card hs),
    card_vectors, card_vectors]
  have hd : finrank F2 N = S.stabilizerCount E + S.logicalCount E := by
    change _ = finrank F2 W + (finrank F2 N - finrank F2 W)
    exact (Nat.add_sub_of_le (Submodule.finrank_mono hw)).symm
  rw [hd, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  rw [show S.stabilizerCount E = finrank F2 W from rfl]
  ring

end

/-- Mean number of nontrivial logical Pauli representatives on e sites.
The zero-length convention is consistent with the empty support. -/
noncomputable def erasureMoment (n k e : ℕ) : ℝ :=
  ((4 : ℝ) ^ e - 1) * logicalFraction n k

theorem erasureMoment_nonneg (n k e : ℕ) : 0 ≤ erasureMoment n k e :=
  mul_nonneg (sub_nonneg.2 (one_le_pow₀ (by norm_num))) (logicalFraction_nonneg n k)

/-- A convenient exponential upper estimate. -/
theorem erasureMoment_le {n k : ℕ} (hk : k ≤ n) (e : ℕ) :
    erasureMoment n k e ≤ 4 ^ e * 2 ^ k / 2 ^ n := by
  rw [mul_div_assoc]
  exact mul_le_mul (sub_le_self _ zero_le_one) (logicalFraction_le hk)
    (logicalFraction_nonneg n k) (by positivity)

/-- Exact mean number of nontrivial logical Pauli representatives supported on E,
multiplied by the number of codes. Zero-length codes are included. -/
theorem sum_logical_reps_eq [Fintype (StabCode ι)] {k : ℕ} (hk : k ≤ Fintype.card ι)
    (E : Finset ι) :
    ∑ S : StabCode ι with S.numLogical = k,
        (2 : ℝ) ^ S.stabilizerCount E * (2 ^ S.logicalCount E - 1) =
      #{S : StabCode ι | S.numLogical = k} * erasureMoment (Fintype.card ι) k E.card := by
  classical
  simp_rw [← sum_logical_reps]
  rw [sum_comm]
  let C := univ.filter fun S : StabCode ι => S.numLogical = k
  calc
    _ = ∑ _ ∈ errors E, (#C : ℝ) * logicalFraction (Fintype.card ι) k := by
      refine sum_congr rfl fun v hv => ?_
      rw [sum_boole, filter_filter]
      simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, C]
        using card_logical_eq hk (mem_erase.1 hv).1
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_errors, Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num)),
        Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, erasureMoment, mul_left_comm]

/-- One code controls the weighted number of nontrivial logical classes for
any family of erased sets. The weights need not be normalized, and different
outcomes may erase the same set. -/
theorem exists_logical_moment_le {Ω : Type*} [Fintype Ω] {k : ℕ} (hk : k ≤ Fintype.card ι)
    (loss : Ω → Finset ι) {w : Ω → ℝ} (hw : ∀ a, 0 ≤ w a) :
    ∃ S : StabCode ι, S.numLogical = k ∧
      ∑ a, w a * ((2 : ℝ) ^ S.logicalCount (loss a) - 1) ≤
        ∑ a, w a * erasureMoment (Fintype.card ι) k (loss a).card := by
  classical
  let : Fintype (StabCode ι) := Fintype.ofFinite _
  let C := univ.filter fun S : StabCode ι => S.numLogical = k
  have hne : C.Nonempty := by
    unfold C
    rw [← card_pos, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.pos_of_ne_zero (card_numLogical_ne_zero hk)
  obtain ⟨S, hS, hle⟩ := exists_le_of_sum_le hne
    (f := fun S => ∑ a, w a * ((2 : ℝ) ^ S.logicalCount (loss a) - 1))
    (g := fun _ => ∑ a, w a * erasureMoment (Fintype.card ι) k (loss a).card) (by
      rw [sum_comm, sum_comm (s := C)]
      refine sum_le_sum fun a _ => ?_
      rw [← mul_sum, ← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (hw a)
      unfold C
      rw [sum_const, nsmul_eq_mul, ← sum_logical_reps_eq hk]
      exact sum_le_sum fun S _ => le_mul_of_one_le_left
        (sub_nonneg.2 (one_le_pow₀ (by norm_num))) (one_le_pow₀ (by norm_num)))
  exact ⟨S, (mem_filter.1 hS).2, hle⟩

end StabCode
