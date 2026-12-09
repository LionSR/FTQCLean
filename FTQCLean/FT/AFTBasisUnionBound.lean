/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AFTCircuit

/-!
# Union bound on logical errors in a transformed basis

Cain et al., arXiv:2505.13587v2, Appendix *Proof details*, Lemma *Union bound on logical errors
in transformed basis* (`lemma:union`): let `x` be a random vector of `m` bits with any
distribution `Q`, let `V` be a full-rank `m × m` matrix over `F₂`, and let an error `e`, possibly
correlated, flip each coordinate of `y = V x` with probability at most `p`. The vector
`x' = V⁻¹ (V x + e)` then has a distribution `Q'` with `‖Q − Q'‖_TV ≤ m p`.

The random variables live on a finite sample space `Ω` with nonnegative weights `w`; the error
may depend on `x` in any way, as in the source ("possibly correlated").

## Main results

* `AFT.lawOf`: the distribution of a random variable `f : Ω → α`.
* `AFT.tvDist_lawOf_le`: **coupling bound**, two random variables on the same sample space have
  distributions within the probability that they differ.
* `AFT.tvDist_basisNoise_le`: **Lemma *union*** of arXiv:2505.13587v2.
-/

open Finset Matrix

namespace AFT

variable {Ω α : Type*} [Fintype Ω]

/-- The distribution of a random variable `f` on a finite sample space with weights `w`:
`a ↦ ∑_{f ω = a} w ω`. -/
noncomputable def lawOf [DecidableEq α] (w : Ω → ℝ) (f : Ω → α) (a : α) : ℝ :=
  ∑ ω with f ω = a, w ω

/-- **Coupling bound.** Two random variables `f`, `g` on the same sample space with nonnegative
weights have distributions whose total-variation distance is at most the weight of the event
`f ≠ g`. -/
theorem tvDist_lawOf_le [Fintype α] [DecidableEq α] (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω)
    (f g : Ω → α) : tvDist (lawOf w f) (lawOf w g) ≤ ∑ ω with f ω ≠ g ω, w ω := by
  have hdiff : ∀ a, lawOf w f a - lawOf w g a =
      ∑ ω with f ω ≠ g ω, ((if f ω = a then w ω else 0) - if g ω = a then w ω else 0) := by
    intro a
    unfold lawOf
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine (Finset.sum_filter_of_ne fun ω _ hne => ?_).symm
    intro hfg
    rw [hfg] at hne
    exact hne (sub_self _)
  have habs : ∀ a, |lawOf w f a - lawOf w g a| ≤
      ∑ ω with f ω ≠ g ω, ((if f ω = a then w ω else 0) + if g ω = a then w ω else 0) := by
    intro a
    rw [hdiff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ω _ => ?_)
    have h1 : 0 ≤ (if f ω = a then w ω else 0) := by split_ifs <;> simp [hw0 ω]
    have h2 : 0 ≤ (if g ω = a then w ω else 0) := by split_ifs <;> simp [hw0 ω]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg h1, abs_of_nonneg h2]
  unfold tvDist
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  calc ∑ a, |lawOf w f a - lawOf w g a|
      ≤ ∑ a, ∑ ω with f ω ≠ g ω,
          ((if f ω = a then w ω else 0) + if g ω = a then w ω else 0) :=
        Finset.sum_le_sum fun a _ => habs a
    _ = ∑ ω with f ω ≠ g ω, (w ω + w ω) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.sum_add_distrib]
        simp
    _ = (∑ ω with f ω ≠ g ω, w ω) * 2 := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun ω _ => by ring

/-- **Union bound on logical errors in a transformed basis** (Cain et al., arXiv:2505.13587v2,
Lemma *union*). Let `x` be a random vector of bits indexed by `κ` (`m = |κ|`), `V` an invertible
matrix over `F₂`, and `e` an error, possibly correlated with `x`, whose every coordinate is
nonzero with probability at most `p`. Then `x' = V⁻¹ (V x + e)` has a distribution within `m p`
of that of `x` in total variation. -/
theorem tvDist_basisNoise_le {κ : Type*} [Fintype κ] [DecidableEq κ] (w : Ω → ℝ)
    (hw0 : ∀ ω, 0 ≤ w ω) (x e : Ω → κ → F2) (V : Matrix κ κ F2) (hV : IsUnit V.det) {p : ℝ}
    (hp : ∀ k, ∑ ω with e ω k ≠ 0, w ω ≤ p) :
    tvDist (lawOf w x) (lawOf w fun ω => V⁻¹ *ᵥ (V *ᵥ x ω + e ω)) ≤ Fintype.card κ * p := by
  classical
  refine (tvDist_lawOf_le w hw0 _ _).trans ?_
  have hsub : (univ.filter fun ω => x ω ≠ V⁻¹ *ᵥ (V *ᵥ x ω + e ω)) ⊆
      univ.filter fun ω => e ω ≠ 0 := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    intro he
    apply hω
    rw [he, add_zero, mulVec_mulVec, nonsing_inv_mul V hV, one_mulVec]
  have hunion : ∑ ω with e ω ≠ 0, w ω ≤ ∑ k, ∑ ω with e ω k ≠ 0, w ω := by
    calc ∑ ω with e ω ≠ 0, w ω
        ≤ ∑ ω with e ω ≠ 0, ∑ k, if e ω k ≠ 0 then w ω else 0 := by
          refine Finset.sum_le_sum fun ω hω => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
          obtain ⟨k, hk⟩ : ∃ k, e ω k ≠ 0 := by
            by_contra h
            exact hω (funext fun k => by_contra fun hk => h ⟨k, hk⟩)
          calc w ω = if e ω k ≠ 0 then w ω else 0 := by simp [hk]
            _ ≤ ∑ k, if e ω k ≠ 0 then w ω else 0 :=
              Finset.single_le_sum (f := fun k => if e ω k ≠ 0 then w ω else 0)
                (fun k _ => by split_ifs <;> simp [hw0 ω]) (Finset.mem_univ k)
      _ ≤ ∑ ω, ∑ k, if e ω k ≠ 0 then w ω else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun ω _ _ => Finset.sum_nonneg fun k _ => by split_ifs <;> simp [hw0 ω]
      _ = ∑ k, ∑ ω with e ω k ≠ 0, w ω := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => (Finset.sum_filter _ _).symm
  calc ∑ ω with x ω ≠ V⁻¹ *ᵥ (V *ᵥ x ω + e ω), w ω
      ≤ ∑ ω with e ω ≠ 0, w ω :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ => hw0 ω
    _ ≤ ∑ k, ∑ ω with e ω k ≠ 0, w ω := hunion
    _ ≤ ∑ _k : κ, p := Finset.sum_le_sum fun k _ => hp k
    _ = Fintype.card κ * p := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end AFT
