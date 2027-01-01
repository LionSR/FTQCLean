/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Pattern.Rank

/-!
# Single-site rank gains in a paired erasure law

A site i outside a loss A is protected if every compatible second
loss also misses it, and a stabilizer meets i with all its other sites
in A or an exceptional set B. Each protected site contributes at least one extra stabilizer
dimension on the survivors of the second loss, relative to A, up to a total cost
of two bits per exceptional site.

This is useful even when there is no strictly positive uniform
conditional survival bound. Sites on which the stabilizer never acts
instead give two logical bits whenever lost.
-/

open Finset StabCode

/-- Enlarging the region can add at most two independent checks
per extra site. -/
theorem StabCode.stabilizerCount_union_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : StabCode ι) (A B : Finset ι) :
    S.stabilizerCount (A ∪ B) ≤ S.stabilizerCount A + 2 * B.card := by
  have h := S.logicalCount_add_rank_add_stabilizerCount A
  have h' := S.logicalCount_add_rank_add_stabilizerCount (A ∪ B)
  have hm := S.logicalCount_mono (subset_union_left (s₁ := A) (s₂ := B))
  have hn := S.stabilizerCount_mono (compl_le_compl (subset_union_left (s₁ := A) (s₂ := B)))
  have hc := card_union_le A B
  omega

namespace PatternLoss

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
  (loss : Ω → Finset ι) (S : StabCode ι) (B : Finset ι)

open Classical in
/-- Sites where a check is exposed on a single site outside B and this
site cannot be erased by any compatible second loss. -/
noncomputable def protectedSites (a : Ω) : Finset ι :=
  univ.filter fun i => i ∉ loss a ∪ B ∧
    (∀ b, Disjoint (loss a) (loss b) → i ∉ loss b) ∧
    ∃ v ∈ S.hat, i ∈ Symp.support v ∧ Symp.support v ⊆ insert i (loss a ∪ B)

theorem mem_protectedSites {a : Ω} {i : ι} :
    i ∈ protectedSites loss S B a ↔ i ∉ loss a ∪ B ∧
      (∀ b, Disjoint (loss a) (loss b) → i ∉ loss b) ∧
      ∃ v ∈ S.hat, i ∈ Symp.support v ∧ Symp.support v ⊆ insert i (loss a ∪ B) := by
  classical
  exact ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨mem_univ _, h⟩⟩

private theorem gain {a : Ω} {T : Finset ι} (hT : T ⊆ protectedSites loss S B a) :
    S.stabilizerCount (loss a ∪ B) + T.card ≤ S.stabilizerCount (T ∪ (loss a ∪ B)) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    have h₀ := ih ((subset_insert i T).trans hT)
    obtain ⟨him, _, v, hv, hvi, hs⟩ := (mem_protectedSites _ _ _).1
      (hT (mem_insert_self i T))
    rw [card_insert_of_notMem hi, ← add_assoc, insert_union]
    refine Nat.succ_le_of_lt (h₀.trans_lt (Submodule.finrank_lt_finrank_of_lt ?_))
    refine lt_of_le_not_ge (inf_le_inf_left _ (Symp.supported_mono (subset_insert _ _))) ?_
    intro h
    have hv' : v ∈ Symp.supported (↑(insert i (T ∪ (loss a ∪ B))) : Set ι) := by
      exact Symp.mem_supported_iff.2 (hs.trans (insert_subset_insert i subset_union_right))
    have h' := Symp.mem_supported_iff.1 (h (show v ∈ S.hat ⊓
      Symp.supported (↑(insert i (T ∪ (loss a ∪ B))) : Set ι) from ⟨hv, hv'⟩)).2 hvi
    exact (mem_union.1 h').elim hi him

/-- All the single-site witnesses give simultaneous rank gains. -/
theorem protectedSites_le {a b : Ω} (hd : Disjoint (loss a) (loss b)) :
    S.stabilizerCount (loss a) + (protectedSites loss S B a).card ≤
      S.stabilizerCount (loss b)ᶜ + 2 * B.card := by
  refine (Nat.add_le_add_right (S.stabilizerCount_mono (subset_union_left (s₂ := B))) _).trans ?_
  refine (gain loss S B (a := a) Subset.rfl).trans
    ((S.stabilizerCount_mono ?_).trans (S.stabilizerCount_union_le (loss b)ᶜ B))
  refine union_subset (fun i hi => mem_union_left _ (mem_compl.2 ?_))
    (union_subset_union ?_ Subset.rfl)
  · exact ((mem_protectedSites _ _ _).1 hi).2.1 b hd
  · exact fun i hi => mem_compl.2 (disjoint_left.1 hd hi)

omit [DecidableEq ι] in
/-- A region missed by every stabilizer contains two logical bits per site. -/
theorem logicalCount_of_untouched {T : Finset ι}
    (hT : ∀ i ∈ T, ∀ v ∈ S.hat, i ∉ Symp.support v) :
    S.logicalCount T = 2 * T.card := by
  classical
  have h : S.hat ≤ Symp.supported (↑Tᶜ : Set ι) := by
    exact fun v hv => Symp.mem_supported_iff.2 fun i hi =>
      mem_compl.2 fun h => hT i h v hv hi
  have he : S.hat ⊓ Symp.supported (T : Set ι) = ⊥ := by
    refine eq_bot_iff.2 fun v hv => (Submodule.mem_bot F2).2 (Symp.support_eq_empty.1 ?_)
    refine eq_empty_iff_forall_notMem.2 fun i hi => ?_
    exact hT i (Symp.mem_supported_iff.1 hv.2 hi) v hv.1 hi
  have h₀ := S.logicalCount_add_rank_add_stabilizerCount T
  have hz : S.stabilizerCount T = 0 := by simp [stabilizerCount, he]
  rw [hz, stabilizerCount, inf_eq_left.2 h, ← StabCode.rank] at h₀
  omega

variable [Fintype Ω] {w : Ω → ℝ}

private theorem protected_le (Q : ErasurePairing loss w) (hw : ∑ a, w a = 1) :
    (∑ a, w a * (S.stabilizerCount (loss a) : ℝ)) +
      (∑ i, siteRate (protectedSites loss S B) w i) ≤ meanSurviving loss S w + 2 * B.card := by
  rw [← sum_siteRate, ← sum_add_distrib]
  calc
    _ ≤ ∑ a, ∑ b, Q.mass a b * ((S.stabilizerCount (loss b)ᶜ : ℝ) + 2 * B.card) := by
      refine sum_le_sum fun a _ => ?_
      rw [← mul_add, ← Q.left, sum_mul]
      refine sum_le_sum fun b _ => ?_
      by_cases he : Q.mass a b = 0
      · simp [he]
      refine mul_le_mul_of_nonneg_left ?_ (Q.nonneg a b)
      exact_mod_cast protectedSites_le loss S B (Q.disjoint a b he)
    _ = _ := by
      rw [sum_comm]
      simp only [← sum_mul, Q.right, meanSurviving, mul_add, sum_add_distrib, hw, one_mul]

/-- Sites in W with a check witness give a direct penalty. A site
without any stabilizer action gives the alternative penalty 2γ times
its loss probability, using the logical leakage itself. -/
theorem meanLogical_ge_protected (Q : ErasurePairing loss w) (hw : ∑ a, w a = 1)
    {γ : ℝ} (hγ : 0 ≤ γ) (W : Finset ι) (δ : ι → ℝ)
    (h : ∀ i ∈ W, δ i ≤ siteRate (protectedSites loss S B) w i ∨
      (∀ v ∈ S.hat, i ∉ Symp.support v) ∧ δ i ≤ 2 * γ * siteRate loss w i) :
    S.numLogical - (Fintype.card ι : ℝ) + 2 * (∑ a, w a * (loss a).card) +
      (∑ i ∈ W, δ i) - 2 * B.card ≤ (1 + γ) * meanLogical loss S w := by
  classical
  let T (a : Ω) := (loss a).filter fun i => ∀ v ∈ S.hat, i ∉ Symp.support v
  have hw₀ (a) : 0 ≤ w a :=
    (Q.left a) ▸ (sum_nonneg fun b _ => Q.nonneg a b)
  have hu (f : Ω → Finset ι) (i : ι) : 0 ≤ siteRate f w i :=
    sum_nonneg fun a _ => hw₀ a
  have ht : 2 * (∑ i, siteRate T w i) ≤ meanLogical loss S w := by
    rw [← sum_siteRate, mul_sum]
    refine sum_le_sum fun a _ => ?_
    have he := logicalCount_of_untouched S (T := T a)
      (fun i hi => (mem_filter.1 hi).2)
    rw [mul_left_comm, ← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul, ← he]
    exact mul_le_mul_of_nonneg_left
      (Nat.cast_le.2 (S.logicalCount_mono (filter_subset _ _))) (hw₀ a)
  have hs : (∑ i ∈ W, δ i) ≤
      (∑ i, siteRate (protectedSites loss S B) w i) + 2 * γ * (∑ i, siteRate T w i) := by
    rw [mul_sum, ← sum_add_distrib]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ W)
      (fun i _ _ => add_nonneg (hu _ i) (mul_nonneg (by positivity) (hu _ i))))
    refine sum_le_sum fun i hi => ?_
    rcases h i hi with he | ⟨ht, he⟩
    · exact le_add_of_le_of_nonneg he (mul_nonneg (by positivity) (hu _ _))
    have heq : siteRate T w i = siteRate loss w i := by
      have he' (a) : i ∈ T a ↔ i ∈ loss a :=
        ⟨fun hu => (mem_filter.1 hu).1, fun hu => mem_filter.2 ⟨hu, ht⟩⟩
      simp only [siteRate, he']
    rw [heq]
    exact le_add_of_nonneg_of_le (hu _ _) he
  linarith only [hs, mul_le_mul_of_nonneg_left ht hγ, protected_le loss S B Q hw,
    meanLogical_eq loss S hw]

end PatternLoss
