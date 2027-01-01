/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.LDPC.BoundedChecks
import FTQCLean.Stabilizer.Concatenation.StabInterleavedConcatenation
import FTQCLean.Circuit.Loss

/-!
# Sparse checks and erasures under interleaved concatenation

One outer qubit per inner block, with an independent copy of the outer
code for each logical qubit of the inner code. The outer code only has
to correct a single set of bad blocks shared by all copies. Neither the
inner code nor the outer code needs to be CSS.
-/

open Finset Pauli Pauli.Interleave

namespace StabCode

variable {ι ν κ : Type} [Fintype ι] [Fintype ν] [Fintype κ] [DecidableEq κ]
  [DecidableEq ι] [DecidableEq ν]
  {S : StabCode ι} {T : StabCode ν} (L : T.LogicalFrame κ)

/-- The good inner blocks give zero rows in the outer logical operator.
Every column therefore fits in the same correctable region. -/
theorem CorrectsErasure.interleave {E : Finset (ι × ν)} {B : Finset ι}
    (hS : S.CorrectsErasure B)
    (hT : ∀ i ∉ B, T.CorrectsErasure (univ.filter fun j => (i, j) ∈ E)) :
    (S.interleave T L).CorrectsErasure E := by
  rw [correctsErasure_iff]
  intro P hP hE
  obtain ⟨hblock, htop⟩ := (mem_normalizer_concatRows_iff (S.copies κ) T L).1 hP
  rw [StabCode.interleave, toSymp_mem_hat_concatRows_iff (S.copies κ) T L hblock,
    toSymp_mem_hat_copies_iff]
  intro k
  refine correctsErasure_iff.mp hS _ ((mem_normalizer_copies_iff S κ).mp htop k) ?_
  intro i hi
  by_contra hn
  have hmem := correctsErasure_iff.mp (hT i hn) _ (hblock i) (fun j hj =>
    mem_filter.mpr ⟨mem_univ j, hE (show (i, j) ∈ P.support by
      simpa only [GenPauli.mem_support, blockSlice_x, blockSlice_z] using hj)⟩)
  have hz := not_not.mp (mt (L.blockSlice_topLogicalRows_ne_zero_iff hblock i).mp
    (not_not.mpr hmem))
  obtain ⟨hx, hz⟩ := Symp.mk_eq_zero.mp hz
  exact (GenPauli.mem_support.mp hi).elim (fun h => h (congrFun hx k)) (fun h => h (congrFun hz k))

omit [DecidableEq ι] [DecidableEq ν] in
/-- The lifted outer generator touches only inner blocks of its original support. -/
private theorem support_lift (k : κ) (P : Pauli ι) :
    (L.encodeRows (embedCol k P)).support ⊆ P.support ×ˢ (univ : Finset ν) := by
  classical
  rintro ⟨i, j⟩ hij
  refine mem_product.mpr ⟨?_, mem_univ _⟩
  by_contra hi
  rw [GenPauli.mem_support] at hi
  push Not at hi
  have h0 : blockSlice (embedCol k P) i = 1 := by
    ext1
    · funext l
      simp [hi.1]
    · funext l
      simp [hi.2]
    · rfl
  have he := L.toSymp_blockSlice_encodeRows (embedCol k P) i
  rw [h0, map_one, GenPauli.toSymp_one] at he
  obtain ⟨hx, hz⟩ := Symp.mk_eq_zero.mp he
  exact (GenPauli.mem_support.mp hij).elim (fun h => h (congrFun hx j)) (fun h => h (congrFun hz j))

variable {α β : Type} {g : α → Pauli ι} {f : β → Pauli ν}

omit [DecidableEq ν] in
/-- Inner checks in every block together with lifted checks in every column. -/
theorem IsGeneratedBy.interleave (hS : S.IsGeneratedBy g) (hT : T.IsGeneratedBy f) :
    (S.interleave T L).IsGeneratedBy
      (Sum.elim (fun p : ι × β => embedBlock p.1 (f p.2))
        (fun p : κ × α => L.encodeRows (embedCol p.1 (g p.2)))) := by
  apply isGeneratedBy_of_normalizer
  · rintro (p | p)
    · exact embedBlock_mem_concatRows _ _ _ p.1 (hT.mem p.2)
    · exact encodeRows_mem_concatRows _ _ _ (embedCol_mem_copies S κ p.1 (hS.mem p.2))
  intro P hP
  have hblock : ∀ i, blockSlice P i ∈ T.normalizer := fun i =>
    hT.normalizer_iff.mpr fun j => (commute_embedBlock_iff i _ P).mp (hP (.inl (i, j)))
  refine (mem_normalizer_concatRows_iff (S.copies κ) T L).mpr ⟨hblock, ?_⟩
  refine (mem_normalizer_copies_iff S κ).mpr fun k => hS.normalizer_iff.mpr fun j => ?_
  rw [← commute_embedCol_iff k, Pauli.commute_iff,
    ← L.form_encodeRows_eq_form_topLogicalRows hblock]
  exact Pauli.commute_iff.mp (hP (.inr (k, j)))

/-- Interleaving an arbitrary inner code of length m and rank s into an
outer code with checks of weight w and degree l costs at most mw in
weight (for positive w) and s plus l per inner logical qubit in degree. -/
theorem HasBoundedChecks.interleave {w l : ℕ} (hS : S.HasBoundedChecks w l)
    (hw : 1 ≤ w) :
    (S.interleave T L).HasBoundedChecks (w * Fintype.card ν)
      (T.rank + T.numLogical * l) := by
  obtain ⟨α, _, g, hg, hr, hc⟩ := hS
  obtain ⟨β, _, f, hf, hr', hc'⟩ := T.boundedChecks_of_rank
  refine ⟨_, inferInstance, _, IsGeneratedBy.interleave L hg hf, ?_, ?_⟩
  · rintro (⟨i, j⟩ | ⟨k, j⟩)
    · rw [Sum.elim_inl, weight_embedBlock]
      exact (hr' j).trans (Nat.le_mul_of_pos_left _ hw)
    · rw [Sum.elim_inr, GenPauli.weight_eq_card_support]
      refine (card_le_card (support_lift L k (g j))).trans ?_
      rw [card_product, card_univ, ← GenPauli.weight_eq_card_support]
      exact Nat.mul_le_mul_right _ (hr j)
  rintro ⟨i, u⟩
  rw [checkDegree_sum]
  refine Nat.add_le_add ?_ ?_
  · refine le_trans ?_ (hc' u)
    unfold checkDegree
    rw [← one_mul (#{j | u ∈ (f j).support}),
      ← card_singleton i, ← card_product]
    refine card_le_card ?_
    rintro ⟨a, b⟩ h
    have hm := (mem_filter.mp h).2
    by_cases ha : a = i
    · subst a
      simpa [GenPauli.mem_support] using hm
    · simp [GenPauli.mem_support, Ne.symm ha] at hm
  · rw [← L.card_eq]
    refine le_trans ?_ (Nat.mul_le_mul_left (Fintype.card κ) (hc i))
    unfold checkDegree
    rw [← card_univ, ← card_product]
    refine card_le_card ?_
    rintro ⟨k, a⟩ h
    exact mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _,
      (mem_product.mp (support_lift L k (g a) (mem_filter.mp h).2)).1⟩⟩

end StabCode
