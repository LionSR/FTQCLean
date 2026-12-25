/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Postselection.GradedContraction
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Complex.Exponential

/-!
# Leakage of junk through good rounds, with a logical factor

Lemma 3 of `docs/research/memoryless_postselection.md`. The full state space is
`𝒱 ⊗ L` with `L = ℓ²(κ)`, written sector by sector as `PiLp 2 (κ → V w)`. A good round acts
as `S ⊗ 1` (`GradedLeakage.liftR`); a logical unitary is removed by passing to the
interaction picture.

* `GradedLeakage.norm_run_single`: a vector `e₀ ⊗ v` grows exactly like `e₀`.
* `GradedLeakage.l1_run_junk_le` (**Lemma 3, the junk part**): for junk `z`,
  `Σ_w ‖(S ⊗ 1)^n z‖_w ≤ h · (N(z) + 3⁻ⁿ Σ_w ‖z_w‖)`, where `h` is the growth of `e₀` over the
  same rounds and `N(z) = Σ_w (4η)^{wt w} ‖z_w‖`.

The note's constant `θ₂ ≤ 0.318` becomes `1/3`, and its leak constant `0.846` becomes `1`.
-/

open Finset GradedCone GradedContraction

namespace GradedLeakage

variable {ι : Type*} [Fintype ι] {V : ι → Type*}
  [∀ w, NormedAddCommGroup (V w)] [∀ w, NormedSpace ℂ (V w)] {κ : Type*} [Fintype κ]

/-! ### The logical factor -/

/-- `T ⊗ 1` on `A ⊗ ℓ²(κ)`. -/
noncomputable def liftT {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] (T : A →L[ℂ] B) :
    PiLp 2 (fun _ : κ => A) →L[ℂ] PiLp 2 (fun _ : κ => B) :=
  LinearMap.mkContinuous
    { toFun := fun X => WithLp.toLp 2 fun i => T (X i)
      map_add' := fun X Y => by ext i; simp
      map_smul' := fun c X => by ext i; simp }
    ‖T‖ fun X => by
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
      rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2

theorem liftT_apply {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] (T : A →L[ℂ] B) (X : PiLp 2 fun _ : κ => A)
    (i : κ) : liftT T X i = T (X i) := rfl

theorem norm_liftT_le {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] (T : A →L[ℂ] B) :
    ‖liftT (κ := κ) T‖ ≤ ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

/-- A good round on the full space: `S ⊗ 1`, block by block. -/
noncomputable def liftR (S : ∀ w' w : ι, V w →L[ℂ] V w') :
    ∀ w' w : ι, PiLp 2 (fun _ : κ => V w) →L[ℂ] PiLp 2 (fun _ : κ => V w') :=
  fun w' w => liftT (S w' w)

/-- The `i`-th logical component of a full vector. -/
def slice (X : ∀ w, PiLp 2 (fun _ : κ => V w)) (i : κ) : ∀ w, V w := fun w => X w i

theorem slice_act (S : ∀ w' w : ι, V w →L[ℂ] V w') (X : ∀ w, PiLp 2 (fun _ : κ => V w))
    (i : κ) : slice (act (liftR S) X) i = act S (slice X i) := by
  funext w'
  simp only [slice, act]
  rw [← PiLp.proj_apply (𝕜 := ℂ), map_sum]
  rfl

theorem slice_run (S : ℕ → ∀ w' w : ι, V w →L[ℂ] V w') (j : κ) :
    ∀ n i (X : ∀ w, PiLp 2 (fun _ : κ => V w)),
      slice (run (fun r => liftR (S r)) i n X) j = run S i n (slice X j)
  | 0, _, _ => rfl
  | n + 1, i, X => by rw [run, run, slice_run S j n, slice_act]

variable [DecidableEq ι] {wt : ι → ℕ} {w₀ : ι} {η ρ : ℝ} {e₀ : V w₀} {coord : V w₀ →L[ℂ] ℂ}

/-- The vector `e₀ ⊗ v`. -/
def single (v : PiLp 2 (fun _ : κ => V w₀)) : ∀ w, PiLp 2 (fun _ : κ => V w) := Pi.single w₀ v

omit [Fintype ι] [Fintype κ] in
theorem slice_single (hs : Setting wt w₀ η ρ e₀ coord) (v : PiLp 2 (fun _ : κ => V w₀))
    (j : κ) : slice (single v) j = coord (v j) • e0v e₀ := by
  funext w
  by_cases hw : w = w₀
  · subst hw; simp [slice, single, e0v, hs.coord_smul]
  · simp [slice, single, e0v, Pi.single_eq_of_ne hw]

/-- **`e₀ ⊗ v` grows exactly like `e₀`.** -/
theorem norm_run_single (hs : Setting wt w₀ η ρ e₀ coord) (S : ℕ → ∀ w' w : ι, V w →L[ℂ] V w')
    (v : PiLp 2 (fun _ : κ => V w₀)) (i n : ℕ) (w : ι) :
    ‖run (fun r => liftR (S r)) i n (single v) w‖ = ‖v‖ * ‖run S i n (e0v e₀) w‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  have h := congrFun (slice_run S j n i (single v)) w
  simp only [slice] at h
  rw [h, slice_single hs, run_smul, Pi.smul_apply, norm_smul, hs.norm_eq (v j), mul_pow]

/-! ### Lemma 3 -/

/-- The `ℓ¹` sum of the sector norms. -/
noncomputable def l1 (X : ∀ w, PiLp 2 (fun _ : κ => V w)) : ℝ := ∑ w, ‖X w‖

/-- The leakage norm `N(z) = Σ_w (4η)^{wt w} ‖z_w‖`. -/
noncomputable def leakN (wt : ι → ℕ) (η : ℝ) (X : ∀ w, PiLp 2 (fun _ : κ => V w)) : ℝ :=
  ∑ w, (4 * η) ^ wt w * ‖X w‖

omit [Fintype ι] in
/-- A column term of the leakage norm. -/
theorem col_term_le {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 32) (w w' : ℕ) :
    (4 * η) ^ w' * η ^ Nat.dist w w' ≤
      (4 * η) ^ w * (if w' < w then (1 / 4 : ℝ) ^ (w - w') else (1 / 256 : ℝ) ^ (w' - w)) := by
  split_ifs with h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [Nat.dist_eq_sub_of_le_right (by omega), show w' + k + 1 - w' = k + 1 by omega,
      show w' + k + 1 = w' + (k + 1) by ring, pow_add (4 * η) w']
    refine le_of_eq ?_
    rw [mul_assoc, ← mul_pow]; ring_nf
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
    rw [Nat.dist_eq_sub_of_le (by omega), show w + k - w = k by omega, pow_add, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) k

omit [Fintype ι] [DecidableEq ι] [∀ w, NormedSpace ℂ (V w)] in
/-- A sum over `w' ≠ w` of terms bounded by `r ^ (wt w - wt w')` below and `s ^ (wt w' - wt w)`
above. -/
theorem sum_two_sided [Fintype ι] [DecidableEq ι] {wt : ι → ℕ} (hwt : Function.Injective wt)
    {r s : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hs0 : 0 ≤ s) (hs1 : s < 1) (w : ι) (f : ι → ℝ)
    (hf : ∀ w', w' ≠ w → f w' ≤ (if wt w' < wt w then r ^ (wt w - wt w') else 0) +
      (if wt w < wt w' then s ^ (wt w' - wt w) else 0)) :
    ∑ w' ∈ univ.erase w, f w' ≤ r / (1 - r) + s / (1 - s) := by
  refine (sum_le_sum fun w' hw' => hf w' (mem_erase.1 hw').1).trans ?_
  rw [sum_add_distrib, ← sum_filter, ← sum_filter]
  exact add_le_add ((sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (erase_subset _ _))
      fun _ _ _ => by positivity).trans (sum_lt_pow_le hwt hr0 hr1 (wt w)))
    ((sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (erase_subset _ _))
      fun _ _ _ => by positivity).trans (sum_gt_pow_le hwt hs0 hs1 (wt w)))

/-- The column sums of a good round on a junk column: in the leakage norm at most
`(4η)^{wt w} (ρ + 1/3 + 1/255)`, in the `ℓ¹` norm at most `ρ + 2/31`. -/
theorem col_sums (hs : Setting wt w₀ η ρ e₀ coord) {S : ∀ w' w : ι, V w →L[ℂ] V w'}
    (hS : IsGood wt w₀ η ρ S) {w : ι} (hw : w ≠ w₀) :
    ∑ w' ∈ univ.erase w₀, (4 * η) ^ wt w' * ‖S w' w‖ ≤ (4 * η) ^ wt w * (ρ + 1 / 3 + 1 / 255) ∧
      ∑ w' ∈ univ.erase w₀, ‖S w' w‖ ≤ ρ + 2 / 31 := by
  have hη0 := hs.η0
  have hsplit : ∀ f : ι → ℝ, (∀ w', 0 ≤ f w') →
      ∑ w' ∈ univ.erase w₀, f w' ≤ f w + ∑ w' ∈ univ.erase w, f w' := fun f hf => by
    rw [add_sum_erase _ _ (mem_univ w)]
    exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => hf _
  have hdiag := hS.diag w hw
  have hP : 0 ≤ (4 * η) ^ wt w := by positivity
  constructor
  · refine (hsplit _ fun _ => by positivity).trans ?_
    have hoff : ∑ w' ∈ univ.erase w, (4 * η) ^ wt w' * ‖S w' w‖ ≤
        (4 * η) ^ wt w * ((1 / 4 : ℝ) / (1 - 1 / 4) + (1 / 256 : ℝ) / (1 - 1 / 256)) := by
      calc ∑ w' ∈ univ.erase w, (4 * η) ^ wt w' * ‖S w' w‖
          ≤ ∑ w' ∈ univ.erase w, (4 * η) ^ wt w *
              ((if wt w' < wt w then (1 / 4 : ℝ) ^ (wt w - wt w') else 0) +
                (if wt w < wt w' then (1 / 256 : ℝ) ^ (wt w' - wt w) else 0)) := by
            refine sum_le_sum fun w' hw' => ?_
            have hne : w' ≠ w := (mem_erase.1 hw').1
            have hwne : wt w' ≠ wt w := fun h => hne (hs.inj h)
            refine (mul_le_mul_of_nonneg_left (hS.off w' w hne) (by positivity)).trans ?_
            refine (col_term_le hη0 hs.η1 (wt w) (wt w')).trans_eq ?_
            rcases lt_or_gt_of_ne hwne with h | h
            · simp [h, not_lt.2 h.le]
            · simp [h, not_lt.2 h.le]
        _ = (4 * η) ^ wt w * ∑ w' ∈ univ.erase w,
              ((if wt w' < wt w then (1 / 4 : ℝ) ^ (wt w - wt w') else 0) +
                (if wt w < wt w' then (1 / 256 : ℝ) ^ (wt w' - wt w) else 0)) := by
            rw [mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left (sum_two_sided hs.inj (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) w _ fun _ _ => le_rfl) hP
    have e : (1 / 4 : ℝ) / (1 - 1 / 4) + (1 / 256 : ℝ) / (1 - 1 / 256) = 1 / 3 + 1 / 255 := by
      norm_num
    rw [e] at hoff
    nlinarith [mul_le_mul_of_nonneg_left hdiag hP]
  · refine (hsplit _ fun _ => norm_nonneg _).trans ?_
    have hoff : ∑ w' ∈ univ.erase w, ‖S w' w‖ ≤ η / (1 - η) + η / (1 - η) := by
      refine sum_two_sided hs.inj hη0 (by linarith [hs.η1]) hη0 (by linarith [hs.η1]) w _
        fun w' hne => ?_
      have hwne : wt w' ≠ wt w := fun h => hne (hs.inj h)
      refine (hS.off w' w hne).trans_eq ?_
      rcases lt_or_gt_of_ne hwne with h | h
      · simp [h, not_lt.2 h.le, Nat.dist_eq_sub_of_le_right h.le]
      · simp [h, not_lt.2 h.le, Nat.dist_eq_sub_of_le h.le]
    have : η / (1 - η) ≤ 1 / 31 := by
      rw [div_le_iff₀ (by linarith [hs.η1])]; linarith [hs.η1]
    linarith

/-- The junk part of a full vector: its no-syndrome sector set to `0`. -/
def junk (X : ∀ w, PiLp 2 (fun _ : κ => V w)) : ∀ w, PiLp 2 (fun _ : κ => V w) :=
  Function.update X w₀ 0

omit [Fintype ι] [Fintype κ] [∀ w, NormedSpace ℂ (V w)] in
theorem eq_single_add_junk (X : ∀ w, PiLp 2 (fun _ : κ => V w)) :
    X = single (X w₀) + junk (w₀ := w₀) X := by
  funext w
  by_cases hw : w = w₀
  · subst hw; simp [single, junk]
  · simp [single, junk, Pi.single_eq_of_ne hw, Function.update_of_ne hw]

omit [∀ w, NormedSpace ℂ (V w)] [DecidableEq ι] in
theorem l1_add (X Y : ∀ w, PiLp 2 (fun _ : κ => V w)) : l1 (X + Y) ≤ l1 X + l1 Y := by
  rw [l1, l1, l1, ← sum_add_distrib]; exact sum_le_sum fun w _ => norm_add_le _ _

omit [DecidableEq ι] in
theorem norm_act_le (S : ∀ w' w : ι, V w →L[ℂ] V w') (z : ∀ w, PiLp 2 (fun _ : κ => V w))
    (w' : ι) : ‖act (liftR S) z w'‖ ≤ ∑ w, ‖S w' w‖ * ‖z w‖ := by
  unfold act
  refine (norm_sum_le _ _).trans (sum_le_sum fun w _ => ?_)
  change ‖liftT (κ := κ) (S w' w) (z w)‖ ≤ _
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_liftT_le _) (norm_nonneg _))

/-- **One good round on junk**: the leak into the no-syndrome sector is at most `N(z)/4`, and the
junk left has leakage norm at most `(ρ + 1/3 + 1/255) N(z)` and `ℓ¹` norm at most
`(ρ + 2/31)` times that of `z`. -/
theorem junk_step (hs : Setting wt w₀ η ρ e₀ coord) {S : ∀ w' w : ι, V w →L[ℂ] V w'}
    (hS : IsGood wt w₀ η ρ S) {z : ∀ w, PiLp 2 (fun _ : κ => V w)} (hz : z w₀ = 0) :
    ‖act (liftR S) z w₀‖ ≤ leakN wt η z / 4 ∧
      leakN wt η (junk (w₀ := w₀) (act (liftR S) z)) ≤ (ρ + 1 / 3 + 1 / 255) * leakN wt η z ∧
      l1 (junk (w₀ := w₀) (act (liftR S) z)) ≤ (ρ + 2 / 31) * l1 z := by
  have hη0 := hs.η0
  have hjunk : ∀ (f : ι → ℝ), ∑ w', f w' * ‖junk (w₀ := w₀) (act (liftR S) z) w'‖ =
      ∑ w' ∈ univ.erase w₀, f w' * ‖act (liftR S) z w'‖ := fun f => by
    rw [← add_sum_erase _ _ (mem_univ w₀)]
    simp only [junk, Function.update_self, norm_zero, mul_zero, zero_add]
    exact sum_congr rfl fun w' hw' => by rw [Function.update_of_ne (mem_erase.1 hw').1]
  -- swapping the double sum, over junk columns only
  have hswap : ∀ (f : ι → ℝ), (∀ w', 0 ≤ f w') →
      ∑ w' ∈ univ.erase w₀, f w' * ‖act (liftR S) z w'‖ ≤
        ∑ w ∈ univ.erase w₀, ‖z w‖ * ∑ w' ∈ univ.erase w₀, f w' * ‖S w' w‖ := fun f hf => by
    calc _ ≤ ∑ w' ∈ univ.erase w₀, f w' * ∑ w, ‖S w' w‖ * ‖z w‖ :=
          sum_le_sum fun w' _ => mul_le_mul_of_nonneg_left (norm_act_le S z w') (hf w')
      _ = ∑ w' ∈ univ.erase w₀, f w' * ∑ w ∈ univ.erase w₀, ‖S w' w‖ * ‖z w‖ := by
          refine sum_congr rfl fun w' _ => ?_
          rw [← add_sum_erase _ _ (mem_univ w₀), hz, norm_zero, mul_zero, zero_add]
      _ = _ := by
          simp_rw [mul_sum]; rw [sum_comm]
          exact sum_congr rfl fun w _ => sum_congr rfl fun w' _ => by ring
  refine ⟨?_, ?_, ?_⟩
  · refine (norm_act_le S z w₀).trans ?_
    rw [leakN, ← add_sum_erase _ _ (mem_univ w₀), ← add_sum_erase _ _ (mem_univ w₀), hz,
      norm_zero, mul_zero, mul_zero, zero_add, zero_add, sum_div]
    refine sum_le_sum fun w hw => ?_
    have hne := (mem_erase.1 hw).1
    have hpos : 1 ≤ wt w := Nat.one_le_iff_ne_zero.2 fun h => hne (hs.inj (h.trans hs.wt₀.symm))
    have hoff := hS.off w₀ w (Ne.symm hne)
    rw [hs.wt₀, Nat.dist_zero_right] at hoff
    have : η ^ wt w ≤ (4 * η) ^ wt w / 4 := by
      rw [mul_pow, le_div_iff₀ (by norm_num)]
      have h4 : (4 : ℝ) ^ 1 ≤ 4 ^ wt w := pow_le_pow_right₀ (by norm_num) hpos
      nlinarith [pow_nonneg hη0 (wt w)]
    calc ‖S w₀ w‖ * ‖z w‖ ≤ (4 * η) ^ wt w / 4 * ‖z w‖ :=
          mul_le_mul_of_nonneg_right (hoff.trans this) (norm_nonneg _)
      _ = _ := by ring
  · rw [leakN, hjunk]
    refine (hswap _ fun _ => by positivity).trans ?_
    rw [leakN, ← add_sum_erase _ _ (mem_univ w₀), hz, norm_zero, mul_zero, zero_add, mul_sum]
    refine sum_le_sum fun w hw => ?_
    have := (col_sums hs hS (mem_erase.1 hw).1).1
    calc ‖z w‖ * ∑ w' ∈ univ.erase w₀, (4 * η) ^ wt w' * ‖S w' w‖
        ≤ ‖z w‖ * ((4 * η) ^ wt w * (ρ + 1 / 3 + 1 / 255)) :=
          mul_le_mul_of_nonneg_left this (norm_nonneg _)
      _ = _ := by ring
  · have h1 := hjunk (fun _ => 1)
    have h2 := hswap (fun _ => 1) fun _ => zero_le_one
    simp only [one_mul] at h1 h2
    rw [l1, h1]
    refine h2.trans ?_
    rw [l1, ← add_sum_erase _ _ (mem_univ w₀), hz, norm_zero, zero_add, mul_sum]
    refine sum_le_sum fun w hw => ?_
    have := (col_sums hs hS (mem_erase.1 hw).1).2
    nlinarith [norm_nonneg (z w)]

omit [Fintype κ] in
/-- A good-round run of `e₀` has `ℓ¹` norm at most `4/3` of its no-syndrome component. -/
theorem l1_e0_le (hs : Setting wt w₀ η ρ e₀ coord) {S : ℕ → ∀ w' w : ι, V w →L[ℂ] V w'}
    (hS : ∀ i, IsGood wt w₀ η ρ (S i)) (i n : ℕ) :
    ∑ w, ‖run S i n (e0v e₀) w‖ ≤ 4 / 3 * ‖run S i n (e0v e₀) w₀‖ := by
  obtain ⟨hc, -, -⟩ := run_inCone hs hS n i _ (e0v_inCone hs)
  set g := run S i n (e0v e₀)
  have hg := norm_nonneg (g w₀)
  have hfil : univ.erase w₀ = univ.filter (fun w => 0 < wt w) := by
    ext w
    simp only [mem_erase, mem_univ, and_true, mem_filter, true_and, Nat.pos_iff_ne_zero]
    exact ⟨fun h h0 => h (hs.inj (h0.trans hs.wt₀.symm)), fun h hw => h (hw ▸ hs.wt₀)⟩
  have hgeo := sum_gt_pow_le hs.inj (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) 0
  simp only [Nat.sub_zero] at hgeo
  have hsum : ∑ w ∈ univ.erase w₀, ‖g w‖ ≤ (1 / 3) * ‖g w₀‖ := by
    calc ∑ w ∈ univ.erase w₀, ‖g w‖ ≤ ∑ w ∈ univ.erase w₀, (1 / 4 : ℝ) ^ wt w * ‖g w₀‖ :=
          sum_le_sum fun w _ => (hc w).trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by linarith [hs.η0]) (by linarith [hs.η1]) _) hg)
      _ = (∑ w ∈ univ.filter (fun w => 0 < wt w), (1 / 4 : ℝ) ^ wt w) * ‖g w₀‖ := by
          rw [hfil, sum_mul]
      _ ≤ (1 / 4 / (1 - 1 / 4)) * ‖g w₀‖ := mul_le_mul_of_nonneg_right hgeo hg
      _ = (1 / 3) * ‖g w₀‖ := by norm_num
  rw [← add_sum_erase _ _ (mem_univ w₀)]
  linarith

end GradedLeakage
