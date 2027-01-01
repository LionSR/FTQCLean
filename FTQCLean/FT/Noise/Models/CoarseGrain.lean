/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Models.Amplitude

/-!
# Grouping locations into blocks keeps the weights locally bounded

Let the locations of a circuit be grouped into disjoint blocks, for instance a gate together with
the leakage-reduction units on its inputs (Aliferis and Terhal, quant-ph/0511065, Definition 1).
A block is faulty when some of its locations is. If the weights of fault paths are locally
bounded with rates `p`, so are the weights of the block fault paths, with the rate
`∏ l ∈ B, (1 + p l) - 1` for the block `B`: at most `(1 + ε) ^ α - 1` for a block of `α` locations
of rate `ε`. This is the step "the basic error amplitude `ε` gets modified to `α ε`" of Aliferis
and Terhal (Section 3, before Theorem 1), with the exact rate.

## Main statements

* `IsLocallyBounded.norm_sum_meets_le`: the sum over the fault paths that contain `Υ₀` and meet
  each of the disjoint blocks `B b`, `b ∈ T`, has norm at most
  `∏ l ∈ Υ₀, p l * ∏ b ∈ T, (∏ l ∈ B b, (1 + p l) - 1)`.
* `IsLocallyBounded.coarse`: for a map `κ` from locations to blocks, the block weights
  `S ↦ ∑ Φ with Φ.image κ = S, W Φ` are locally bounded with the rates
  `b ↦ ∏ l with κ l = b, (1 + p l) - 1`.

Sources: P. Aliferis and B. M. Terhal, quant-ph/0511065, Section 3; D. Gottesman, *Surviving as a
Quantum Computer in a Classical World* (2026 draft), eqs. (15.41)-(15.42).
-/

open Finset

variable {Loc : Type*} [Fintype Loc] [DecidableEq Loc] {E : Type*} [SeminormedAddCommGroup E]

/-- Inclusion-exclusion for the fault paths avoiding a set `B`. -/
theorem sum_filter_disjoint_eq (g : Finset Loc → E) (P : Finset Loc → Prop) [DecidablePred P]
    (B : Finset Loc) :
    ∑ Φ with P Φ ∧ Disjoint Φ B, g Φ =
      ∑ Υ ∈ B.powerset, (-1 : ℤ) ^ #Υ • ∑ Φ with P Φ ∧ Υ ⊆ Φ, g Φ := by
  simp_rw [smul_sum]
  rw [sum_comm' (t' := univ.filter P) (s' := fun Φ => (Φ ∩ B).powerset)
    (fun Υ Φ => by simp only [mem_powerset, mem_filter, mem_univ, true_and, subset_inter_iff]
                   tauto)]
  simp_rw [← sum_smul, sum_powerset_neg_one_pow_card, ← disjoint_iff_inter_eq_empty]
  rw [sum_filter, sum_filter]
  refine sum_congr rfl fun Φ _ => ?_
  by_cases hP : P Φ <;> by_cases hD : Disjoint Φ B <;> simp [hP, hD]

/-- **Fault paths meeting disjoint blocks.** -/
theorem IsLocallyBounded.norm_sum_meets_le {W : Finset Loc → E} {p : Loc → ℝ}
    (hW : IsLocallyBounded W p) {ι : Type*}
    (B : ι → Finset Loc) (T : Finset ι) (hdisj : (T : Set ι).PairwiseDisjoint B)
    (Υ₀ : Finset Loc) (hΥ₀ : ∀ b ∈ T, Disjoint Υ₀ (B b)) :
    ‖∑ Φ with Υ₀ ⊆ Φ ∧ ∀ b ∈ T, (Φ ∩ B b).Nonempty, W Φ‖ ≤
      (∏ l ∈ Υ₀, p l) * ∏ b ∈ T, (∏ l ∈ B b, (1 + p l) - 1) := by
  classical
  induction T using Finset.induction_on generalizing Υ₀ with
  | empty => simpa using hW Υ₀
  | insert a T ha ih =>
    have hdT : (T : Set ι).PairwiseDisjoint B :=
      hdisj.subset (by simp [Set.subset_insert])
    set Q : Finset Loc → Prop := fun Φ => Υ₀ ⊆ Φ ∧ ∀ b ∈ T, (Φ ∩ B b).Nonempty with hQ
    set Tm : Finset Loc → E := fun Υ => ∑ Φ with Q Φ ∧ Υ ⊆ Φ, W Φ with hTm
    -- the target is the part of `∑_Q` meeting `B a`
    have htarget : ∑ Φ with Υ₀ ⊆ Φ ∧ ∀ b ∈ insert a T, (Φ ∩ B b).Nonempty, W Φ =
        -∑ Υ ∈ (B a).powerset.erase ∅, (-1 : ℤ) ^ #Υ • Tm Υ := by
      have h1 := sum_filter_add_sum_filter_not (univ.filter Q) (fun Φ => Disjoint Φ (B a)) W
      rw [filter_filter, filter_filter] at h1
      have h2 := sum_filter_disjoint_eq W Q (B a)
      rw [← add_sum_erase _ _ (empty_mem_powerset _), card_empty, pow_zero, one_smul] at h2
      simp only [empty_subset, and_true] at h2
      have h4 : ∑ Φ with Υ₀ ⊆ Φ ∧ ∀ b ∈ insert a T, (Φ ∩ B b).Nonempty, W Φ =
          ∑ Φ with Q Φ ∧ ¬ Disjoint Φ (B a), W Φ := by
        refine sum_congr (filter_congr fun Φ _ => ?_) fun _ _ => rfl
        simp only [hQ, forall_mem_insert, not_disjoint_iff_nonempty_inter]
        tauto
      rw [h4, eq_sub_of_add_eq' h1, h2]
      abel
    rw [htarget, norm_neg]
    have hbound : ∀ Υ ∈ (B a).powerset.erase ∅,
        ‖(-1 : ℤ) ^ #Υ • Tm Υ‖ ≤ (∏ l ∈ Υ₀, p l) * (∏ b ∈ T, (∏ l ∈ B b, (1 + p l) - 1)) *
          ∏ l ∈ Υ, p l := by
      intro Υ hΥ
      have hΥa : Υ ⊆ B a := mem_powerset.1 (mem_of_mem_erase hΥ)
      have hdis : ∀ b ∈ T, Disjoint (Υ₀ ∪ Υ) (B b) := fun b hb =>
        disjoint_union_left.2 ⟨hΥ₀ b (mem_insert_of_mem hb),
          (hdisj (mem_insert_self a T) (mem_insert_of_mem hb)
            (fun h => ha (h ▸ hb))).mono_left hΥa⟩
      have hih := ih hdT (Υ₀ ∪ Υ) hdis
      have heq : Tm Υ = ∑ Φ with Υ₀ ∪ Υ ⊆ Φ ∧ ∀ b ∈ T, (Φ ∩ B b).Nonempty, W Φ := by
        refine sum_congr (filter_congr fun Φ _ => ?_) fun _ _ => rfl
        simp only [hQ, union_subset_iff]
        tauto
      rcases neg_one_pow_eq_or ℤ #Υ with h | h <;> rw [h] <;>
        simp only [one_smul, neg_smul, norm_neg] <;> rw [heq] <;>
        refine hih.trans (le_of_eq ?_) <;>
        rw [prod_union ((hΥ₀ a (mem_insert_self a T)).mono_right hΥa)] <;> ring
    refine (norm_sum_le _ _).trans ((sum_le_sum hbound).trans (le_of_eq ?_))
    rw [← mul_sum, prod_insert ha]
    have hsum : ∑ Υ ∈ (B a).powerset.erase ∅, ∏ l ∈ Υ, p l = ∏ l ∈ B a, (1 + p l) - 1 := by
      rw [prod_one_add, ← add_sum_erase _ _ (empty_mem_powerset _), prod_empty]
      ring
    rw [hsum]
    ring

/-- **Block weights are locally bounded.** Group the locations by `κ` into blocks. The weight of
a set `S` of faulty blocks, the sum of the weights of the fault paths meeting exactly the blocks of
`S`, is locally bounded with the rate `∏ l with κ l = b, (1 + p l) - 1` for the block `b`. -/
theorem IsLocallyBounded.coarse {W : Finset Loc → E} {p : Loc → ℝ} (hW : IsLocallyBounded W p)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (κ : Loc → ι) :
    IsLocallyBounded (fun S : Finset ι => ∑ Φ with Φ.image κ = S, W Φ)
      fun b => ∏ l with κ l = b, (1 + p l) - 1 := by
  intro S
  have hfib : ∑ S' with S ⊆ S', ∑ Φ with Φ.image κ = S', W Φ =
      ∑ Φ with S ⊆ Φ.image κ, W Φ := by
    rw [← sum_fiberwise_of_maps_to (s := univ.filter fun Φ : Finset Loc => S ⊆ Φ.image κ)
      (t := univ.filter fun S' : Finset ι => S ⊆ S') (g := fun Φ => Φ.image κ)
      (fun Φ hΦ => by simpa using hΦ)]
    refine sum_congr rfl fun S' hS' => sum_congr ?_ fun _ _ => rfl
    ext Φ
    simp only [mem_filter, mem_univ, true_and] at hS' ⊢
    constructor
    · intro h
      exact ⟨h ▸ hS', h⟩
    · exact fun h => h.2
  rw [hfib]
  have h := hW.norm_sum_meets_le (fun b => univ.filter fun l => κ l = b) S
    (fun b _ b' _ hbb' => by
      simp only [Function.onFun]
      rw [disjoint_filter]
      intro l _ h1 h2
      exact hbb' (h1 ▸ h2)) ∅ (fun _ _ => disjoint_empty_left _)
  simp only [prod_empty, one_mul, empty_subset, true_and] at h
  refine le_of_eq_of_le (congrArg norm (sum_congr (filter_congr fun Φ _ => ?_)
    fun _ _ => rfl)) h
  constructor
  · intro hS b hb
    obtain ⟨l, hl, rfl⟩ := mem_image.1 (hS hb)
    exact ⟨l, mem_inter.2 ⟨hl, by simp⟩⟩
  · intro h b hb
    obtain ⟨l, hl⟩ := h b hb
    rw [mem_inter, mem_filter] at hl
    exact mem_image.2 ⟨l, hl.1, hl.2.2⟩
