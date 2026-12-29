/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.DephasingStorageUniform

/-!
# Two contributions to the cost of a noisy block

For any concave test, reveal fair shifts. A block of rank `r` modulo
the already uniform subspace contributes `2pr` expected dimensions,
and the full enlarged subspace is available with probability at least
`(2p)^r`. Use induction to avoid choosing a basis or listing masks.
-/

open Finset Module Real

namespace DephasingStorageClifford

variable {V : Type*} [AddCommGroup V] [Fintype V] [Module F2 V]
  {P : V → ℝ} {p q : ℝ} {W : Submodule F2 V}

local notation "Space" => Submodule F2 V

omit [Fintype V] [Module F2 V] in
theorem listNoise_column (p q : ℝ) (cs : List V) (c : V) (P : V → ℝ) :
    listNoise p cs (colNoise q c P) = colNoise q c (listNoise p cs P) := by
  induction cs generalizing P with
  | nil => rfl
  | cons v cs ih =>
    have he : colNoise p v (colNoise q c P) = colNoise q c (colNoise p v P) := by
      funext x
      unfold colNoise
      rw [add_right_comm x v c]
      ring
    rw [listNoise, he, ih, listNoise]

omit [Fintype V] in
/-- The subspace after adding every column. -/
def extendBlock (W : Space) (cs : List V) : Space :=
  W ⊔ Submodule.span F2 {c | c ∈ cs}

omit [Fintype V] in
private theorem extend_cons (W : Space) (c : V) (cs : List V) :
    extendBlock W (c :: cs) = extendBlock (W ⊔ Submodule.span F2 {c}) cs := by
  rw [extendBlock, extendBlock,
    show {x | x ∈ c :: cs} = insert c {x | x ∈ cs} by ext; simp, Submodule.span_insert,
    sup_assoc]

omit [Fintype V] in
private theorem extend_rank [Finite V] (W : Space) (c : V) (hc : c ∉ W) (cs : List V) :
    let W' := W ⊔ Submodule.span F2 {c}
    finrank F2 (extendBlock W' cs) - finrank F2 W' ≤
      finrank F2 (extendBlock W cs) - finrank F2 W := by
  dsimp only
  rw [Submodule.finrank_sup_span_singleton hc, extendBlock, sup_right_comm]
  change finrank F2 (extendBlock W cs ⊔ Submodule.span F2 {c} : Space) - _ ≤ _
  by_cases he : c ∈ extendBlock W cs
  · rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr he)]
    omega
  rw [Submodule.finrank_sup_span_singleton he]
  omega

/-- Price uniformity by any nonnegative function `B` of a subspace.
For example, pay a fixed bonus if one specified logical shift is
hidden. Only concavity at a Bernoulli split is needed. -/
theorem block_gain (hp : 0 ≤ p) (hp' : 2 * p ≤ 1)
    (F : (V → ℝ) → ℝ) (B : Space → ℝ) (hB : ∀ U, 0 ≤ B U)
    (hs : ∀ Q, FrameLaw Q → ∀ c,
      (1 - 2 * p) * F Q + 2 * p * F (colNoise (1 / 2) c Q) ≤ F (colNoise p c Q))
    (hf : ∀ U Q, FrameLaw Q → UniformAlong Q U →
      finrank F2 U * log 2 + B U ≤ F Q)
    (hP : FrameLaw P) (hu : UniformAlong P W) (cs : List V) :
    let U := extendBlock W cs
    let r := finrank F2 U - finrank F2 W
    finrank F2 W * log 2 + 2 * p * r * log 2 + (2 * p) ^ r * B U ≤
      F (listNoise p cs P) := by
  induction cs generalizing P W with
  | nil =>
    have he : extendBlock W [] = W := by simp [extendBlock]
    rw [he]
    simpa only [listNoise, Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, add_zero,
      pow_zero, one_mul] using hf W P hP hu
  | cons c cs ih =>
    rw [extend_cons, listNoise]
    by_cases hc : c ∈ W
    · have he : colNoise p c P = P := by
        funext x
        rw [colNoise, hu _ _ hc]
        ring
      rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hc), he]
      exact ih hP hu
    let W' := W ⊔ Submodule.span F2 {c}
    let r := finrank F2 (extendBlock W' cs) - finrank F2 W'
    have hw : finrank F2 W' = finrank F2 W + 1 :=
      Submodule.finrank_sup_span_singleton hc
    have hr : finrank F2 (extendBlock W' cs) - finrank F2 W = r + 1 := by
      have h := Submodule.finrank_mono (show W' ≤ extendBlock W' cs from le_sup_left)
      unfold r
      omega
    have hq : 0 ≤ 2 * p := by positivity
    have hl : 0 ≤ log 2 := log_nonneg (by norm_num)
    have h₀ : finrank F2 W * log 2 + 2 * p * r * log 2 ≤ F (listNoise p cs P) := by
      refine le_trans ?_ (ih hP hu)
      refine le_add_of_le_of_nonneg (add_le_add le_rfl ?_) (mul_nonneg (by positivity) (hB _))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (extend_rank W c hc cs)) hq) hl
    have h₁ := ih (hP.column (by norm_num) (by norm_num) c) (hu.reveal c)
    have ht : FrameLaw (listNoise p cs P) :=
      ⟨listNoise_nonneg hp (by linarith) cs hP.nonneg, (sum_listNoise _ _ _).trans hP.total⟩
    have hs' := hs _ ht c
    rw [← listNoise_column, ← listNoise_column] at hs'
    refine le_trans ?_ ((add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hp'))
      (mul_le_mul_of_nonneg_left h₁ hq)).trans hs')
    change _ + 2 * p * ((finrank F2 (extendBlock W' cs) - finrank F2 W : ℕ) : ℝ) * _ +
      (2 * p) ^ (finrank F2 (extendBlock W' cs) - finrank F2 W) * _ ≤ _
    rw [hr, pow_succ, Nat.cast_add, Nat.cast_one]
    unfold r W' at *
    rw [Submodule.finrank_sup_span_singleton hc, Nat.cast_add, Nat.cast_one]
    exact le_of_eq (by ring)

end DephasingStorageClifford
