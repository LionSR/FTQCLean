/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Pattern.Rank
import Mathlib.Data.Fintype.BigOperators

/-!
# Support probabilities and moments of the stabilizer group size

A comparison between complete loss and complete survival on every
nonempty support transfers to every positive integer moment of the
number of supported nonidentity stabilizers. Only the first moment of
the *dimension* enters the net logical rate. These tests coincide for
a single check, but can disagree for two checks.
-/

open Finset Module

namespace PatternLoss

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
  {X : Ω → Finset ι} {u : Ω → ℝ} {q : ℝ}

/-- Upper odds (1−q)/q of complete loss versus complete survival,
expressed without division. -/
def SupportOdds (X : Ω → Finset ι) (u : Ω → ℝ) (q : ℝ) : Prop :=
  ∀ T : Finset ι, T.Nonempty →
    q * (∑ a with T ⊆ X a, u a) ≤ (1 - q) * ∑ a with T ⊆ (X a)ᶜ, u a

/-- Decreasing the loss law in stochastic order preserves the comparison. -/
theorem SupportOdds.of_order {Ξ : Type*} [Fintype Ξ] {Y : Ξ → Finset ι} {v : Ξ → ℝ}
    (h : SupportOdds Y v q) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (ho : ∀ f : Finset ι → ℝ, Monotone f →
      ∑ a, u a * f (X a) ≤ ∑ b, v b * f (Y b)) : SupportOdds X u q := by
  intro T ht
  have hl := ho (fun E => if T ⊆ E then 1 else 0) (by
    intro A B hab
    dsimp only
    split_ifs with h₁ h₂ <;> first | exact le_rfl | exact zero_le_one |
      exact (h₂ (h₁.trans hab)).elim)
  have hr := ho (fun E => -(if T ⊆ Eᶜ then 1 else 0)) (by
    intro A B hab
    apply neg_le_neg
    split_ifs with h₁ h₂ <;> first | exact le_rfl | exact zero_le_one |
      exact (h₂ (h₁.trans (compl_le_compl hab))).elim)
  simp only [mul_neg, mul_ite, mul_one, mul_zero, ← sum_filter, sum_neg_distrib,
    neg_le_neg_iff] at hl hr
  exact (mul_le_mul_of_nonneg_left hl hq).trans ((h T ht).trans
    (mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hq')))

/-- The odds comparison applies to any nonnegative linear combination
of indicators of support containment. -/
theorem SupportOdds.sum {κ : Type*} [Fintype κ] (h : SupportOdds X u q)
    {B : κ → Finset ι} (hb : ∀ i, (B i).Nonempty)
    {w : κ → ℝ} (hw : ∀ i, 0 ≤ w i)
    {f : Finset ι → ℝ} (hf : ∀ E, f E = ∑ i, if B i ⊆ E then w i else 0) :
    q * (∑ a, u a * f (X a)) ≤ (1 - q) * ∑ a, u a * f (X a)ᶜ := by
  simp_rw [hf, mul_sum, mul_ite, mul_zero]
  rw [sum_comm, sum_comm (s := (univ : Finset Ω)) (t := (univ : Finset κ))]
  refine sum_le_sum fun i _ => ?_
  simpa only [sum_filter, mul_sum, sum_mul, mul_ite, ite_mul, zero_mul, mul_zero, mul_assoc]
    using mul_le_mul_of_nonneg_right (h (B i) (hb i)) (hw i)

private theorem count_group (S : StabCode ι) (E : Finset ι)
    [Fintype {v : Symp ι F2 // v ∈ S.hat ∧ v ≠ 0}] :
    (2 : ℝ) ^ S.stabilizerCount E - 1 =
      ∑ v : {v : Symp ι F2 // v ∈ S.hat ∧ v ≠ 0}, if Symp.support v.val ⊆ E then 1 else 0 := by
  classical
  let V := S.hat ⊓ Symp.supported (E : Set ι)
  let T := univ.filter fun v : Symp ι F2 => v ∈ V
  have he : 0 ∈ T := mem_filter.mpr ⟨mem_univ _, zero_mem V⟩
  have hc : T.card = 2 ^ S.stabilizerCount E := by
    have ht : T.card = Fintype.card V := (Fintype.card_subtype (fun v => v ∈ V)).symm
    rw [ht, Module.card_eq_pow_finrank (K := F2), ZMod.card]
    rfl
  rw [← sum_subtype (univ.filter fun v : Symp ι F2 => v ∈ S.hat ∧ v ≠ 0) (by simp)
    (fun v => if Symp.support v ⊆ E then (1 : ℝ) else 0), sum_boole]
  have hT : ((univ.filter fun v : Symp ι F2 => v ∈ S.hat ∧ v ≠ 0).filter
      fun v => Symp.support v ⊆ E) = T.erase 0 := by
    ext
    simp only [mem_filter, mem_univ, true_and, T, mem_erase, V, Submodule.mem_inf,
      Symp.mem_supported_iff, coe_subset]
    tauto
  rw [hT, card_erase_of_mem he, Nat.cast_sub (card_pos.mpr ⟨_, he⟩), hc]
  norm_cast

/-- All positive integer moments are controlled, even though the mean
supported stabilizer dimension need not obey the same inequality. -/
theorem SupportOdds.moment (h : SupportOdds X u q) (S : StabCode ι) {k : ℕ} (hk : 0 < k) :
    q * (∑ a, u a * (2 ^ S.stabilizerCount (X a) - 1) ^ k) ≤
      (1 - q) * ∑ a, u a * (2 ^ S.stabilizerCount (X a)ᶜ - 1) ^ k := by
  classical
  let V := {v : Symp ι F2 // v ∈ S.hat ∧ v ≠ 0}
  let B (f : Fin k → V) := univ.biUnion fun i => Symp.support (f i).val
  refine h.sum (B := B) (f := fun E => (2 ^ S.stabilizerCount E - 1) ^ k) ?_
    (fun _ => zero_le_one) ?_
  · intro f
    let i : Fin k := ⟨0, hk⟩
    have hn : (Symp.support (f i).val).Nonempty :=
      ne_empty_iff_nonempty.mp (mt Symp.support_eq_empty.mp (f i).property.2)
    exact hn.mono (subset_biUnion_of_mem _ (mem_univ i))
  intro E
  have he := Fintype.prod_sum (fun (_ : Fin k) (v : V) =>
    if Symp.support v.val ⊆ E then (1 : ℝ) else 0)
  simp only [prod_const, card_univ, Fintype.card_fin, Fintype.prod_boole] at he
  rw [count_group, he]
  refine sum_congr rfl fun f _ => ?_
  simp only [B, biUnion_subset, mem_univ, forall_true_left]
  congr!

/-- A one-check stabilizer obeys the odds comparison on its actual
dimension. No sparseness assumption on that check is needed. -/
theorem SupportOdds.single (h : SupportOdds X u q) {S : StabCode ι} (hr : S.rank ≤ 1) :
    q * (∑ a, u a * S.stabilizerCount (X a)) ≤ (1 - q) * meanSurviving X S u := by
  have he (E : Finset ι) : (2 : ℝ) ^ S.stabilizerCount E - 1 = S.stabilizerCount E := by
    have hl : S.stabilizerCount E ≤ S.rank := Submodule.finrank_mono inf_le_left
    have h₁ := hl.trans hr
    interval_cases S.stabilizerCount E <;> norm_num
  simpa only [he, pow_one, meanSurviving] using h.moment S (by decide : 0 < 1)

/-- A strict rank gain under odds at most one requires at least two
independent checks. -/
theorem SupportOdds.rank_of_gain (h : SupportOdds X u q) (hq : 1 / 2 ≤ q)
    (hu : ∀ a, 0 ≤ u a) {S : StabCode ι}
    (hg : meanSurviving X S u < ∑ a, u a * S.stabilizerCount (X a)) : 2 ≤ S.rank := by
  by_contra! hn
  have hs := h.single (S := S) (by omega)
  have h₀ : 0 ≤ meanSurviving X S u :=
    sum_nonneg fun a _ => mul_nonneg (hu a) (Nat.cast_nonneg _)
  exact (mul_lt_mul_of_pos_left hg (show 0 < q by linarith only [hq])).not_ge
    (hs.trans (mul_le_mul_of_nonneg_right (by linarith only [hq]) h₀))

end PatternLoss
