/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Bounds.HashingBound
import FTQCLean.Stabilizer.ErrorStructure.Erasure.ErasureRank
import FTQCLean.Stabilizer.CheckCost.Redundancy.LogicalRestriction

/-!
# The erasure moment of a random stabilizer

Fix an arbitrary set E of e sites. Write g for its logical dimension
and s for its stabilizer dimension. A code has exactly 2^s (2^g − 1)
nontrivial logical Pauli representatives supported on E. Counting by
Pauli vectors instead of codes evaluates the mean of this quantity over
all [[n,k]] stabilizer codes by Gottesman's (7.3).

The conditional form allows any signed stabilizer as a starting point.
Averaging over outer codes evaluates the corresponding weighted moment
in terms of the original logical dimension on E. Both statements allow
arbitrary weights on erased sets.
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

/-- Expected excess number of logical classes when imposing a random
outer code on the logical register of S, with each class weighted by
the number of newly available stabilizer representatives on E. -/
noncomputable def restrictionMoment (S : StabCode ι) (k : ℕ) (E : Finset ι) : ℝ :=
  ((2 : ℝ) ^ S.logicalCount E - 1) * logicalFraction S.numLogical k

theorem restrictionMoment_nonneg (S : StabCode ι) (k : ℕ) (E : Finset ι) :
    0 ≤ S.restrictionMoment k E :=
  mul_nonneg (sub_nonneg.2 (one_le_pow₀ (by norm_num))) (logicalFraction_nonneg _ _)

section Restriction

variable {lam : Type*} [Fintype lam] [DecidableEq lam] [Fintype (StabCode lam)]
  {S : StabCode ι} (L : S.LogicalFrame lam)

open Classical in
private theorem sum_restriction (v : Symp ι F2) {k : ℕ} (hk : k ≤ Fintype.card lam) :
    (∑ R : StabCode lam with R.numLogical = k,
      if v ∈ Symp.dual (L.restrictLogical R).hat ∧ v ∉ (L.restrictLogical R).hat
        then (1 : ℝ) else 0) =
      #{R : StabCode lam | R.numLogical = k} * logicalFraction (Fintype.card lam) k *
        (if v ∈ Symp.dual S.hat ∧ v ∉ S.hat then 1 else 0) := by
  split_ifs with h
  · rw [mul_one]
    obtain ⟨P, rfl⟩ := GenPauli.toSymp_surjective (φ := F2.toPhase) v
    let N : S.normalizer := ⟨P, mem_normalizer_iff_toSymp.2 h.1⟩
    have hn : (L.logicalHom N).toSymp ≠ 0 := by
      intro hz
      have hv := toSymp_mem_hat (L.toHom_logicalHom_inv_mul_mem N)
      rw [GenPauli.toSymp_mul, GenPauli.toSymp_inv,
        GenPauli.toSymp_eq_zero_iff.1 hz, L.toHom_scalar, GenPauli.toSymp_scalar,
        neg_zero, zero_add] at hv
      exact h.2 hv
    have he (R : StabCode lam) :
        (P.toSymp ∈ Symp.dual (L.restrictLogical R).hat ∧ P.toSymp ∉ (L.restrictLogical R).hat) ↔
        ((L.logicalHom N).toSymp ∈ Symp.dual R.hat ∧ (L.logicalHom N).toSymp ∉ R.hat) := by
      rw [← mem_normalizer_iff_toSymp, ← mem_normalizer_iff_toSymp]
      exact and_congr (L.mem_normalizer_restrictLogical R N)
        (not_congr (L.mem_hat_restrictLogical R N))
    simp_rw [he]
    rw [sum_boole, filter_filter]
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using card_logical_eq hk hn
  · rw [mul_zero]
    refine sum_eq_zero fun R _ => ite_eq_right fun he => h ?_
    have hm := hat_mono (L.le_restrictLogical R)
    exact ⟨Symp.dual_le_dual hm he.1, fun hv => he.2 (hm hv)⟩

/-- **Exact conditional erasure moment.** The sum is over outer codes
on the K logical qubits. Each original
nonzero logical class survives with probability given by Gottesman's
equation (7.3) for [[K,k]] codes. -/
theorem sum_restriction_moment_eq {k : ℕ} (hk : k ≤ Fintype.card lam) (E : Finset ι) :
    ∑ R : StabCode lam with R.numLogical = k,
        (2 : ℝ) ^ (L.restrictLogical R).stabilizerCount E *
          (2 ^ (L.restrictLogical R).logicalCount E - 1) =
      #{R : StabCode lam | R.numLogical = k} *
        (2 ^ S.stabilizerCount E * S.restrictionMoment k E) := by
  classical
  simp_rw [← sum_logical_reps]
  rw [sum_comm]
  simp_rw [sum_restriction L _ hk]
  rw [← mul_sum, sum_logical_reps, restrictionMoment, L.card_eq]
  ring

end Restriction

/-- **One refinement for a whole erasure law.** The chosen code
keeps every original signed check and encodes k logical qubits.
The weights need not be normalized. -/
theorem exists_restriction_moment_le (S : StabCode ι) {Ω : Type*} [Fintype Ω]
    {k : ℕ} (hk : k ≤ S.numLogical) (loss : Ω → Finset ι)
    {w : Ω → ℝ} (hw : ∀ a, 0 ≤ w a) :
    ∃ T : StabCode ι, S ≤ T ∧ T.numLogical = k ∧
      ∑ a, w a * ((2 : ℝ) ^ T.logicalCount (loss a) - 1) ≤
        ∑ a, w a * S.restrictionMoment k (loss a) := by
  classical
  let lam := Fin S.numLogical
  let : Fintype (StabCode lam) := Fintype.ofFinite _
  obtain ⟨L⟩ := S.exists_logicalFrame
  have hk' : k ≤ Fintype.card lam := by simpa [lam] using hk
  let C := univ.filter fun R : StabCode lam => R.numLogical = k
  have hne : C.Nonempty := by
    unfold C
    rw [← card_pos, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.pos_of_ne_zero (card_numLogical_ne_zero hk')
  have hle (E : Finset ι) :
      (∑ R ∈ C, ((2 : ℝ) ^ (L.restrictLogical R).logicalCount E - 1)) ≤
        ∑ _ ∈ C, S.restrictionMoment k E := by
    apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < 2 ^ S.stabilizerCount E)
    rw [sum_const, nsmul_eq_mul, mul_left_comm, mul_sum]
    unfold C
    rw [← sum_restriction_moment_eq L hk']
    refine sum_le_sum fun R _ => mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) ?_) (sub_nonneg.2 (one_le_pow₀ (by norm_num)))
    exact Submodule.finrank_mono (inf_le_inf_right _ (hat_mono (L.le_restrictLogical R)))
  obtain ⟨R, hR, hr⟩ := exists_le_of_sum_le hne
    (f := fun R => ∑ a, w a * ((2 : ℝ) ^ (L.restrictLogical R).logicalCount (loss a) - 1))
    (g := fun _ => ∑ a, w a * S.restrictionMoment k (loss a)) (by
      rw [sum_comm, sum_comm (s := C)]
      refine sum_le_sum fun a _ => ?_
      rw [← mul_sum, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (hle (loss a)) (hw a))
  exact ⟨_, L.le_restrictLogical R,
    (L.numLogical_restrictLogical R).trans (mem_filter.1 hR).2, hr⟩

@[simp] theorem logicalCount_bot (E : Finset ι) :
    (⊥ : StabCode ι).logicalCount E = 2 * E.card := by
  classical
  have h₀ (A : Finset ι) : (⊥ : StabCode ι).stabilizerCount A = 0 := by
    rw [stabilizerCount, hat_bot, bot_inf_eq, finrank_bot]
  simpa only [h₀, rank_bot, add_zero] using
    (⊥ : StabCode ι).logicalCount_add_rank_add_stabilizerCount E

@[simp] theorem restrictionMoment_bot (k : ℕ) (E : Finset ι) :
    (⊥ : StabCode ι).restrictionMoment k E = erasureMoment (Fintype.card ι) k E.card := by
  rw [restrictionMoment, logicalCount_bot, pow_mul, erasureMoment, numLogical, rank_bot,
    Nat.sub_zero]
  norm_num

/-- One code controls the weighted number of nontrivial logical classes for
any family of erased sets. This is the unconditional case of imposing
an outer code on the trivial stabilizer. -/
theorem exists_logical_moment_le {Ω : Type*} [Fintype Ω] {k : ℕ} (hk : k ≤ Fintype.card ι)
    (loss : Ω → Finset ι) {w : Ω → ℝ} (hw : ∀ a, 0 ≤ w a) :
    ∃ S : StabCode ι, S.numLogical = k ∧
      ∑ a, w a * ((2 : ℝ) ^ S.logicalCount (loss a) - 1) ≤
        ∑ a, w a * erasureMoment (Fintype.card ι) k (loss a).card := by
  obtain ⟨T, _, hT, ht⟩ := (⊥ : StabCode ι).exists_restriction_moment_le
    (k := k) (by simpa [numLogical]) loss hw
  exact ⟨T, hT, by simpa only [restrictionMoment_bot] using ht⟩

end StabCode
