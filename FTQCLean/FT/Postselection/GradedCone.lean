/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# The graded cone of postselected detection rounds

`docs/research/postselection/memoryless_postselection.md` proves multiplicative control of the
accepted error for postselected detection rounds under coherent noise without a bath. Between rounds
the state is graded by the *junk weight* `w` of its syndrome: `x = (x_w)_w`, with `x_{w₀}` the
component with no syndrome (`wt w₀ = 0`). This file proves Lemma 1 of that note: **the graded cone**

`‖x_w‖ ≤ (8 η) ^ (wt w) ‖x_{w₀}‖` for every `w`

**is invariant under every round**, and one round changes the norm of the no-syndrome component
by a factor in `[15/16, 17/16]`.

## The model (`GradedCone.act`)

* Sectors are indexed by a finite type `ι` with an injective weight `wt : ι → ℕ`, `wt w₀ = 0`.
  A round is a block operator `A w' w : E w → E w'`, acting by `(A x)_{w'} = ∑_w A w' w (x_w)`.
* Hypotheses, with `0 ≤ η ≤ 1/32`: `A w₀ w₀` is an isometry up to `ε₀ ≤ 1/32`; off-diagonal
  blocks have norm at most `2 η ^ |wt w − wt w'|` (good plus bad part, `ν ≤ 1`); diagonal junk
  blocks have norm at most `9/32` (`ρ + ν η`, `ρ ≤ 1/4`: junk survives only through a fault).

## What is not here

The projective contraction (Lemma 2), the leakage bound (Lemma 3) and the theorem of the note are
not formalized.
-/

open Finset

namespace GradedCone

/-! ### Two geometric sums over weights -/

section Sums

variable {ι : Type*} [Fintype ι] {wt : ι → ℕ}

/-- The sectors below `m` contribute at most `r / (1 - r)`. -/
theorem sum_lt_pow_le (hwt : Function.Injective wt) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (m : ℕ) : ∑ w ∈ univ.filter (fun w => wt w < m), r ^ (m - wt w) ≤ r / (1 - r) := by
  have himg : ∑ w ∈ univ.filter (fun w => wt w < m), r ^ (m - wt w) =
      ∑ k ∈ (univ.filter (fun w => wt w < m)).image (fun w => m - wt w - 1), r * r ^ k := by
    rw [sum_image]
    · refine sum_congr rfl fun w hw => ?_
      have := (mem_filter.1 hw).2
      rw [← pow_succ']
      congr 1
      omega
    · intro a ha b hb hab
      have := (mem_filter.1 ha).2
      have := (mem_filter.1 hb).2
      exact hwt (by simp only at hab; omega)
  rw [himg, ← mul_sum]
  have hsub : (univ.filter (fun w => wt w < m)).image (fun w => m - wt w - 1) ⊆ range m := by
    intro k hk
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hk
    have := (mem_filter.1 hw).2
    exact mem_range.2 (by omega)
  have hgeom := geom_sum_Ico_le_of_lt_one (m := 0) (n := m) hr0 hr1
  rw [← range_eq_Ico, pow_zero] at hgeom
  calc r * ∑ k ∈ _, r ^ k ≤ r * ∑ k ∈ range m, r ^ k :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hr0 _) hr0
    _ ≤ r * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hgeom hr0
    _ = r / (1 - r) := by ring

/-- The sectors above `m` contribute at most `s / (1 - s)`. -/
theorem sum_gt_pow_le (hwt : Function.Injective wt) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (m : ℕ) : ∑ w ∈ univ.filter (fun w => m < wt w), s ^ (wt w - m) ≤ s / (1 - s) := by
  have himg : ∑ w ∈ univ.filter (fun w => m < wt w), s ^ (wt w - m) =
      ∑ k ∈ (univ.filter (fun w => m < wt w)).image (fun w => wt w - m - 1), s * s ^ k := by
    rw [sum_image]
    · refine sum_congr rfl fun w hw => ?_
      have := (mem_filter.1 hw).2
      rw [← pow_succ']
      congr 1
      omega
    · intro a ha b hb hab
      have := (mem_filter.1 ha).2
      have := (mem_filter.1 hb).2
      exact hwt (by simp only at hab; omega)
  rw [himg, ← mul_sum]
  set T := (univ.filter (fun w => m < wt w)).image (fun w => wt w - m - 1)
  have hgeom := geom_sum_Ico_le_of_lt_one (m := 0) (n := T.sup id + 1) hs0 hs1
  rw [← range_eq_Ico, pow_zero] at hgeom
  have hsub : T ⊆ range (T.sup id + 1) := fun k hk =>
    mem_range.2 (Nat.lt_succ_of_le (le_sup (f := id) hk))
  calc s * ∑ k ∈ T, s ^ k ≤ s * ∑ k ∈ range (T.sup id + 1), s ^ k :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hs0 _) hs0
    _ ≤ s * (1 / (1 - s)) := mul_le_mul_of_nonneg_left hgeom hs0
    _ = s / (1 - s) := by ring

end Sums

/-- **One off-diagonal term of the cone.** For `0 ≤ η ≤ 1/32`, the bound `η ^ |w - w'|` on a
block times the cone bound `(8 η) ^ w` on its input is at most `(8 η) ^ w'` times `(1/8) ^ (w' - w)`
below the diagonal and `(1/128) ^ (w - w')` above it. -/
theorem term_le {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 32) (w w' : ℕ) :
    η ^ Nat.dist w w' * (8 * η) ^ w ≤
      (8 * η) ^ w' * (if w < w' then (1 / 8 : ℝ) ^ (w' - w) else (1 / 128 : ℝ) ^ (w - w')) := by
  split_ifs with h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [Nat.dist_eq_sub_of_le h.le, show w + k + 1 - w = k + 1 by omega]
    refine le_of_eq ?_
    have h8 : (8 * η) ^ (k + 1) * (1 / 8 : ℝ) ^ (k + 1) = η ^ (k + 1) := by
      rw [← mul_pow]; ring_nf
    rw [show w + k + 1 = w + (k + 1) by ring, pow_add (8 * η) w, mul_assoc, h8, mul_comm]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
    rw [Nat.dist_eq_sub_of_le_right (by omega), show w' + k - w' = k by omega, pow_add]
    have h8 : 8 * η * η ≤ 1 / 128 := by nlinarith
    have hk : (8 * η) ^ k * η ^ k ≤ (1 / 128 : ℝ) ^ k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) k
    have h0 : 0 ≤ (8 * η) ^ w' := by positivity
    calc η ^ k * ((8 * η) ^ w' * (8 * η) ^ k) = (8 * η) ^ w' * ((8 * η) ^ k * η ^ k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hk h0

/-! ### The cone and one round -/

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ w, NormedAddCommGroup (E w)] [∀ w, NormedSpace ℂ (E w)]

/-- A round acting on a graded vector by its blocks. -/
def act (A : ∀ w' w : ι, E w →L[ℂ] E w') (x : ∀ w, E w) : ∀ w', E w' :=
  fun w' => ∑ w, A w' w (x w)

/-- **The graded cone**: the component of weight `wt w` is at most `(8 η) ^ wt w` times the
no-syndrome component. -/
def InCone (wt : ι → ℕ) (w₀ : ι) (η : ℝ) (x : ∀ w, E w) : Prop :=
  ∀ w, ‖x w‖ ≤ (8 * η) ^ wt w * ‖x w₀‖

/-- The off-diagonal terms of a row of a round, on a vector with graded bounds
`‖x w‖ ≤ (8 η) ^ wt w X`, for blocks of norm at most `κ η ^ |wt w - wt w'|`. -/
theorem sum_offdiag_le' [DecidableEq ι] {wt : ι → ℕ} (hwt : Function.Injective wt) {η κ X : ℝ}
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 32) (hκ : 0 ≤ κ) (hX : 0 ≤ X) {A : ∀ w' w : ι, E w →L[ℂ] E w'}
    (hoff : ∀ w' w, w' ≠ w → ‖A w' w‖ ≤ κ * η ^ Nat.dist (wt w) (wt w')) {x : ∀ w, E w}
    (hx : ∀ w, ‖x w‖ ≤ (8 * η) ^ wt w * X) (w' : ι) :
    ∑ w ∈ univ.erase w', ‖A w' w (x w)‖ ≤
      κ * (8 * η) ^ wt w' * X *
        (∑ w ∈ univ.filter (fun w => wt w < wt w'), (1 / 8 : ℝ) ^ (wt w' - wt w) +
          ∑ w ∈ univ.filter (fun w => wt w' < wt w), (1 / 128 : ℝ) ^ (wt w - wt w')) := by
  have hterm : ∀ w ∈ univ.erase w', ‖A w' w (x w)‖ ≤ κ * (8 * η) ^ wt w' * X *
      ((if wt w < wt w' then (1 / 8 : ℝ) ^ (wt w' - wt w) else 0) +
        (if wt w' < wt w then (1 / 128 : ℝ) ^ (wt w - wt w') else 0)) := by
    intro w hw
    have hne : w' ≠ w := fun h => (mem_erase.1 hw).1 (h ▸ rfl)
    have hwne : wt w ≠ wt w' := fun h => hne (hwt h).symm
    have ht := term_le hη0 hη (wt w) (wt w')
    calc ‖A w' w (x w)‖ ≤ ‖A w' w‖ * ‖x w‖ := (A w' w).le_opNorm _
      _ ≤ κ * η ^ Nat.dist (wt w) (wt w') * ((8 * η) ^ wt w * X) :=
          mul_le_mul (hoff w' w hne) (hx w) (norm_nonneg _) (by positivity)
      _ = κ * X * (η ^ Nat.dist (wt w) (wt w') * (8 * η) ^ wt w) := by ring
      _ ≤ κ * X * ((8 * η) ^ wt w' *
            (if wt w < wt w' then (1 / 8 : ℝ) ^ (wt w' - wt w)
              else (1 / 128 : ℝ) ^ (wt w - wt w'))) :=
          mul_le_mul_of_nonneg_left ht (by positivity)
      _ = _ := by
          rcases lt_or_gt_of_ne hwne with h | h
          · simp [h, not_lt.2 h.le]; ring
          · simp [h, not_lt.2 h.le]; ring
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum, sum_add_distrib, ← sum_filter, ← sum_filter]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (erase_subset _ _))
      fun _ _ _ => by positivity
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (erase_subset _ _))
      fun _ _ _ => by positivity

/-- The off-diagonal row sum, with the geometric sums evaluated: at most
`κ (8 η) ^ wt w' X (1/7 + 1/127)`. -/
theorem norm_offdiag_le [DecidableEq ι] {wt : ι → ℕ} (hwt : Function.Injective wt) {η κ X : ℝ}
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 32) (hκ : 0 ≤ κ) (hX : 0 ≤ X) {A : ∀ w' w : ι, E w →L[ℂ] E w'}
    (hoff : ∀ w' w, w' ≠ w → ‖A w' w‖ ≤ κ * η ^ Nat.dist (wt w) (wt w')) {x : ∀ w, E w}
    (hx : ∀ w, ‖x w‖ ≤ (8 * η) ^ wt w * X) (w' : ι) :
    ‖∑ w ∈ univ.erase w', A w' w (x w)‖ ≤ κ * (8 * η) ^ wt w' * X * (1 / 7 + 1 / 127) := by
  refine (norm_sum_le _ _).trans ((sum_offdiag_le' hwt hη0 hη hκ hX hoff hx w').trans ?_)
  have hlo := sum_lt_pow_le hwt (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num) (wt w')
  have hhi := sum_gt_pow_le hwt (by norm_num : (0 : ℝ) ≤ 1 / 128) (by norm_num) (wt w')
  have e1 : (1 / 8 : ℝ) / (1 - 1 / 8) = 1 / 7 := by norm_num
  have e2 : (1 / 128 : ℝ) / (1 - 1 / 128) = 1 / 127 := by norm_num
  rw [e1] at hlo; rw [e2] at hhi
  exact mul_le_mul_of_nonneg_left (add_le_add hlo hhi) (by positivity)

/-- The off-diagonal row sum of the weight-`0` row: at most `κ X / 127`. -/
theorem norm_offdiag_zero_le [DecidableEq ι] {wt : ι → ℕ} (hwt : Function.Injective wt)
    {w₀ : ι} (hw₀ : wt w₀ = 0) {η κ X : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 32) (hκ : 0 ≤ κ)
    (hX : 0 ≤ X) {A : ∀ w' w : ι, E w →L[ℂ] E w'}
    (hoff : ∀ w' w, w' ≠ w → ‖A w' w‖ ≤ κ * η ^ Nat.dist (wt w) (wt w')) {x : ∀ w, E w}
    (hx : ∀ w, ‖x w‖ ≤ (8 * η) ^ wt w * X) :
    ‖∑ w ∈ univ.erase w₀, A w₀ w (x w)‖ ≤ κ * X / 127 := by
  refine (norm_sum_le _ _).trans ((sum_offdiag_le' hwt hη0 hη hκ hX hoff hx w₀).trans ?_)
  have hempty : univ.filter (fun w => wt w < wt w₀) = ∅ := by ext w; simp [hw₀]
  have hhi := sum_gt_pow_le hwt (by norm_num : (0 : ℝ) ≤ 1 / 128) (by norm_num) 0
  rw [hempty, sum_empty, zero_add, hw₀, pow_zero]
  simp only [Nat.sub_zero] at hhi ⊢
  calc κ * 1 * X * ∑ w ∈ univ.filter (fun w => 0 < wt w), (1 / 128 : ℝ) ^ wt w
      ≤ κ * 1 * X * ((1 / 128 : ℝ) / (1 - 1 / 128)) :=
        mul_le_mul_of_nonneg_left hhi (by positivity)
    _ = κ * X / 127 := by ring

/-- The off-diagonal terms of a row of a round, on a cone vector. -/
theorem sum_offdiag_le [DecidableEq ι] {wt : ι → ℕ} (hwt : Function.Injective wt) {w₀ : ι} {η : ℝ}
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 32) {A : ∀ w' w : ι, E w →L[ℂ] E w'}
    (hoff : ∀ w' w, w' ≠ w → ‖A w' w‖ ≤ 2 * η ^ Nat.dist (wt w) (wt w')) {x : ∀ w, E w}
    (hx : InCone wt w₀ η x) (w' : ι) :
    ∑ w ∈ univ.erase w', ‖A w' w (x w)‖ ≤
      2 * (8 * η) ^ wt w' * ‖x w₀‖ *
        (∑ w ∈ univ.filter (fun w => wt w < wt w'), (1 / 8 : ℝ) ^ (wt w' - wt w) +
          ∑ w ∈ univ.filter (fun w => wt w' < wt w), (1 / 128 : ℝ) ^ (wt w - wt w')) :=
  sum_offdiag_le' hwt hη0 hη (by norm_num) (norm_nonneg _) hoff hx w'

/-- **Lemma 1 of `memoryless_postselection.md`: the graded cone is invariant under a round.**
Let `0 ≤ η ≤ 1/32`. Suppose the no-syndrome block is an isometry up to `ε₀ ≤ 1/32`, every
off-diagonal block has norm at most `2 η ^ |wt w - wt w'|`, and every diagonal junk block has norm
at most `9/32`. Then a round maps the cone into itself, and multiplies the norm of the
no-syndrome component by a factor in `[15/16, 17/16]`. -/
theorem act_inCone {wt : ι → ℕ} (hwt : Function.Injective wt) {w₀ : ι} (hw₀ : wt w₀ = 0)
    {η ε₀ : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 32) (hε₀ : ε₀ ≤ 1 / 32)
    {A : ∀ w' w : ι, E w →L[ℂ] E w'}
    (h00 : ∀ z, |‖A w₀ w₀ z‖ - ‖z‖| ≤ ε₀ * ‖z‖)
    (hoff : ∀ w' w, w' ≠ w → ‖A w' w‖ ≤ 2 * η ^ Nat.dist (wt w) (wt w'))
    (hdiag : ∀ w, w ≠ w₀ → ‖A w w‖ ≤ 9 / 32) {x : ∀ w, E w} (hx : InCone wt w₀ η x) :
    InCone wt w₀ η (act A x) ∧ 15 / 16 * ‖x w₀‖ ≤ ‖act A x w₀‖ ∧
      ‖act A x w₀‖ ≤ 17 / 16 * ‖x w₀‖ := by
  classical
  have hX := norm_nonneg (x w₀)
  have hlo := sum_lt_pow_le hwt (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num)
  have hhi := sum_gt_pow_le hwt (by norm_num : (0 : ℝ) ≤ 1 / 128) (by norm_num)
  have hsplit : ∀ w', act A x w' = A w' w' (x w') + ∑ w ∈ univ.erase w', A w' w (x w) :=
    fun w' => (add_sum_erase _ _ (mem_univ w')).symm
  have hoffn : ∀ w', ‖∑ w ∈ univ.erase w', A w' w (x w)‖ ≤
      2 * (8 * η) ^ wt w' * ‖x w₀‖ *
        (∑ w ∈ univ.filter (fun w => wt w < wt w'), (1 / 8 : ℝ) ^ (wt w' - wt w) +
          ∑ w ∈ univ.filter (fun w => wt w' < wt w), (1 / 128 : ℝ) ^ (wt w - wt w')) :=
    fun w' => (norm_sum_le _ _).trans (sum_offdiag_le hwt hη0 hη hoff hx w')
  -- the no-syndrome row: nothing lies below weight `0`
  have hrow0 : ‖∑ w ∈ univ.erase w₀, A w₀ w (x w)‖ ≤ 2 / 127 * ‖x w₀‖ := by
    have hempty : univ.filter (fun w => wt w < wt w₀) = ∅ := by
      ext w; simp [hw₀]
    have := hoffn w₀
    rw [hempty, sum_empty, zero_add, hw₀, pow_zero] at this
    have h127 := hhi 0
    simp only [Nat.sub_zero] at this h127
    calc _ ≤ _ := this
      _ ≤ 2 * 1 * ‖x w₀‖ * ((1 / 128 : ℝ) / (1 - 1 / 128)) :=
          mul_le_mul_of_nonneg_left h127 (by positivity)
      _ = 2 / 127 * ‖x w₀‖ := by ring
  have h00x := h00 (x w₀)
  rw [abs_le] at h00x
  have hlow : 15 / 16 * ‖x w₀‖ ≤ ‖act A x w₀‖ := by
    rw [hsplit]
    have := norm_sub_norm_le (A w₀ w₀ (x w₀)) (-∑ w ∈ univ.erase w₀, A w₀ w (x w))
    rw [sub_neg_eq_add, norm_neg] at this
    nlinarith
  have hup : ‖act A x w₀‖ ≤ 17 / 16 * ‖x w₀‖ := by
    rw [hsplit]
    have := norm_add_le (A w₀ w₀ (x w₀)) (∑ w ∈ univ.erase w₀, A w₀ w (x w))
    nlinarith
  refine ⟨fun w' => ?_, hlow, hup⟩
  by_cases hw' : w' = w₀
  · subst hw'; rw [hw₀, pow_zero, one_mul]
  -- a junk row
  have hdx : ‖A w' w' (x w')‖ ≤ 9 / 32 * ((8 * η) ^ wt w' * ‖x w₀‖) :=
    ((A w' w').le_opNorm _).trans
      (mul_le_mul (hdiag w' hw') (hx w') (norm_nonneg _) (by norm_num))
  have hlo' := hlo (wt w')
  have hhi' := hhi (wt w')
  have hP : 0 ≤ (8 * η) ^ wt w' * ‖x w₀‖ := by positivity
  have hoff' := hoffn w'
  have hsum : (∑ w ∈ univ.filter (fun w => wt w < wt w'), (1 / 8 : ℝ) ^ (wt w' - wt w) +
      ∑ w ∈ univ.filter (fun w => wt w' < wt w), (1 / 128 : ℝ) ^ (wt w - wt w')) ≤
      1 / 7 + 1 / 127 := by
    have e1 : (1 / 8 : ℝ) / (1 - 1 / 8) = 1 / 7 := by norm_num
    have e2 : (1 / 128 : ℝ) / (1 - 1 / 128) = 1 / 127 := by norm_num
    rw [e1] at hlo'; rw [e2] at hhi'
    exact add_le_add hlo' hhi'
  have hoff'' : ‖∑ w ∈ univ.erase w', A w' w (x w)‖ ≤
      2 * ((8 * η) ^ wt w' * ‖x w₀‖) * (1 / 7 + 1 / 127) := by
    refine hoff'.trans ?_
    rw [show 2 * (8 * η) ^ wt w' * ‖x w₀‖ = 2 * ((8 * η) ^ wt w' * ‖x w₀‖) by ring]
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  rw [hsplit]
  calc ‖A w' w' (x w') + ∑ w ∈ univ.erase w', A w' w (x w)‖
      ≤ ‖A w' w' (x w')‖ + ‖∑ w ∈ univ.erase w', A w' w (x w)‖ := norm_add_le _ _
    _ ≤ (8 * η) ^ wt w' * (15 / 16 * ‖x w₀‖) := by nlinarith
    _ ≤ (8 * η) ^ wt w' * ‖act A x w₀‖ := mul_le_mul_of_nonneg_left hlow (by positivity)

end GradedCone
