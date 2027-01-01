/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Coherent

/-!
# The law of the records, one block of measurements at a time

Gottesman, Section 15.8.3, Theorem 15.5. The outcomes of the measurements of a circuit are written
into noiseless cells (Definition 15.2), and the later steps do not change them. The law of the
records of the first locations is therefore fixed at a cut, where the decoded state is, for every
record, the ideal state times a state of the junk and the bath. The junk may depend on the record,
so the law of the records is compared with the ideal one a block of measurements at a time: the
records of a block follow, given the records before it, the ideal conditional law, up to the bad
fault paths. This file holds the estimates on vectors used at each block.

## Main statements

* `CausalLaw.sum_norm_sq_sgn`: the parallelogram identity for signed sums.
* `CausalLaw.sum_abs_sub_le_of_insert`: the law of the records of a block against the weights of
  the states with a projection inserted before the block.
* `CausalLaw.sum_abs_sub_le_of_kernel`: the distance of the laws after a block.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2, Theorem 15.5.
-/

open Finset CoherentTower

namespace CausalLaw

theorem sgn_mul_self (b : Bool) : F2.boolSpin ℂ b * F2.boolSpin ℂ b = 1 := by
  cases b <;> simp [F2.boolSpin]

theorem conj_sgn (b : Bool) : starRingEnd ℂ (F2.boolSpin ℂ b) = F2.boolSpin ℂ b := by
  cases b <;> simp [F2.boolSpin]

/-- The signs of two different coordinates are uncorrelated. -/
theorem sum_sgn_mul_sgn {W : Type*} [Fintype W] [DecidableEq W] (w w' : W) :
    ∑ ε : W → Bool, F2.boolSpin ℂ (ε w) * F2.boolSpin ℂ (ε w') =
      if w = w' then (2 : ℂ) ^ Fintype.card W else 0 := by
  split_ifs with h
  · subst h
    simp [sgn_mul_self, Fintype.card_bool]
  · refine sum_involution (fun ε _ => Function.update ε w (!ε w)) (fun ε _ => ?_)
      (fun ε _ _ e => ?_) (fun _ _ => mem_univ _) (fun ε _ => ?_)
    · rw [Function.update_self, Function.update_of_ne (Ne.symm h)]
      cases ε w <;> cases ε w' <;> norm_num [F2.boolSpin]
    · have := congrFun e w
      rw [Function.update_self] at this
      cases hw : ε w <;> simp [hw] at this
    · simp [Function.update_idem]

variable {E : Type*} [NormedAddCommGroup E]

/-- **Cauchy–Schwarz for the norms of the components.** -/
theorem sum_norm_mul_norm_le {Y : Type*} [Fintype Y] (x z : StateSp Y E) :
    ∑ y, ‖x y‖ * ‖z y‖ ≤ ‖x‖ * ‖z‖ := by
  rw [PiLp.norm_eq_of_L2 x, PiLp.norm_eq_of_L2 z]
  exact Real.sum_mul_le_sqrt_mul_sqrt univ _ _

theorem abs_norm_sq_sub_norm_sq_le (a b : E) :
    |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ ‖a - b‖ * (‖a‖ + ‖b‖) := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b)), mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le a b)
    (add_nonneg (norm_nonneg a) (norm_nonneg b))

/-- **The squared norms of the components of two states differ by little in total.** -/
theorem sum_abs_norm_sq_sub_le {Y : Type*} [Fintype Y] (x z : StateSp Y E) :
    ∑ y, |‖x y‖ ^ 2 - ‖z y‖ ^ 2| ≤ ‖x - z‖ * (‖x‖ + ‖z‖) := by
  calc ∑ y, |‖x y‖ ^ 2 - ‖z y‖ ^ 2| ≤ ∑ y, (‖(x - z) y‖ * ‖x y‖ + ‖(x - z) y‖ * ‖z y‖) :=
        sum_le_sum fun y _ => by
          rw [← mul_add, PiLp.sub_apply]
          exact abs_norm_sq_sub_norm_sq_le _ _
    _ ≤ ‖x - z‖ * ‖x‖ + ‖x - z‖ * ‖z‖ := by
      rw [sum_add_distrib]
      exact add_le_add (sum_norm_mul_norm_le _ _) (sum_norm_mul_norm_le _ _)
    _ = _ := by ring

theorem norm_sq_eq_sum {Y : Type*} [Fintype Y] (x : StateSp Y E) :
    ‖x‖ ^ 2 = ∑ y, ‖x y‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 _ x

/-- **The law of the records of a block against the weights of the states with a projection
inserted before the block.** Let `d = ∑ w, (G w + B w)` be a state, with `G w` supported on the
records `y` of block outcome `ω y = w` and the `B w` small in the mean square and in sum. The law of
the pairs of a record class `ρ y` and a block outcome is close to the weights of the classes in the
states `G w + B w`. -/
theorem sum_abs_sub_le_of_insert {Y W R : Type*} [Fintype Y] [Fintype W] [DecidableEq W]
    [Fintype R] [DecidableEq R] (ρ : Y → R) (ω : Y → W) (d : StateSp Y E)
    (G B : W → StateSp Y E) (hG : ∀ w y, ω y ≠ w → G w y = 0) (hd : d = ∑ w, (G w + B w))
    (hd1 : ‖d‖ ≤ 1) (hn : ∑ w, ‖G w + B w‖ ^ 2 ≤ 1) {β : ℝ} (hβ : 0 ≤ β)
    (hB : ‖∑ w, B w‖ ≤ β) (hB2 : ∑ w, ‖B w‖ ^ 2 ≤ β ^ 2) :
    ∑ r, ∑ w, |∑ y with ρ y = r ∧ ω y = w, ‖d y‖ ^ 2 -
      ∑ y with ρ y = r, ‖(G w + B w) y‖ ^ 2| ≤ 4 * β + β ^ 2 := by
  classical
  -- the diagonal state and its bad part
  let Yd : StateSp Y E := WithLp.toLp 2 fun y => (G (ω y) + B (ω y)) y
  let Bd : StateSp Y E := WithLp.toLp 2 fun y => B (ω y) y
  have hYd : ∀ y, Yd y = (G (ω y) + B (ω y)) y := fun _ => rfl
  have hBd : ∀ y, Bd y = B (ω y) y := fun _ => rfl
  have hdy : ∀ y, d y = G (ω y) y + (∑ w, B w) y := fun y => by
    rw [hd]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.add_apply, sum_add_distrib]
    rw [sum_eq_single (f := fun w => G w y) (ω y) (fun w _ hw => hG w y (Ne.symm hw))
      (fun h => absurd (mem_univ _) h)]
  have hdiff : d - Yd = (∑ w, B w) - Bd := by
    ext y
    rw [PiLp.sub_apply, PiLp.sub_apply, hdy, hYd, hBd, PiLp.add_apply]
    abel
  have hBd2 : ‖Bd‖ ^ 2 ≤ ∑ w, ‖B w‖ ^ 2 := by
    rw [norm_sq_eq_sum]
    calc ∑ y, ‖Bd y‖ ^ 2 ≤ ∑ y, ∑ w, ‖B w y‖ ^ 2 := sum_le_sum fun y _ => by
          rw [hBd]
          exact single_le_sum (f := fun w => ‖B w y‖ ^ 2) (fun _ _ => by positivity) (mem_univ _)
      _ = ∑ w, ‖B w‖ ^ 2 := by
          rw [sum_comm]
          exact sum_congr rfl fun w _ => (norm_sq_eq_sum _).symm
  have hYd2 : ‖Yd‖ ^ 2 ≤ 1 := by
    rw [norm_sq_eq_sum]
    calc ∑ y, ‖Yd y‖ ^ 2 ≤ ∑ y, ∑ w, ‖(G w + B w) y‖ ^ 2 := sum_le_sum fun y _ => by
          rw [hYd]
          exact single_le_sum (f := fun w => ‖(G w + B w) y‖ ^ 2) (fun _ _ => by positivity)
            (mem_univ _)
      _ = ∑ w, ‖G w + B w‖ ^ 2 := by
          rw [sum_comm]
          exact sum_congr rfl fun w _ => (norm_sq_eq_sum _).symm
      _ ≤ 1 := hn
  have hBd1 : ‖Bd‖ ≤ β := by
    have := hBd2.trans hB2
    nlinarith [norm_nonneg Bd]
  have hYd1 : ‖Yd‖ ≤ 1 := by nlinarith [norm_nonneg Yd]
  -- one pair
  have hpair : ∀ r w, |∑ y with ρ y = r ∧ ω y = w, ‖d y‖ ^ 2 -
      ∑ y with ρ y = r, ‖(G w + B w) y‖ ^ 2| ≤
        ∑ y with ρ y = r ∧ ω y = w, |‖d y‖ ^ 2 - ‖Yd y‖ ^ 2| +
          ∑ y with ρ y = r ∧ ω y ≠ w, ‖B w y‖ ^ 2 := by
    intro r w
    have hsplit : ∑ y with ρ y = r, ‖(G w + B w) y‖ ^ 2 =
        ∑ y with ρ y = r ∧ ω y = w, ‖Yd y‖ ^ 2 + ∑ y with ρ y = r ∧ ω y ≠ w, ‖B w y‖ ^ 2 := by
      rw [← sum_filter_add_sum_filter_not (univ.filter fun y => ρ y = r) (fun y => ω y = w),
        filter_filter, filter_filter]
      congr 1
      · exact sum_congr rfl fun y hy => by
          rw [hYd, (mem_filter.1 hy).2.2]
      · exact sum_congr rfl fun y hy => by
          rw [PiLp.add_apply, hG w y (mem_filter.1 hy).2.2, zero_add]
    rw [hsplit, ← sub_sub, ← sum_sub_distrib]
    refine (abs_sub _ _).trans (add_le_add (abs_sum_le_sum_abs _ _) ?_)
    rw [abs_of_nonneg (sum_nonneg fun _ _ => by positivity)]
  -- the sums over the pairs
  have hfib : ∀ f : Y → ℝ, ∑ r, ∑ w, ∑ y with ρ y = r ∧ ω y = w, f y = ∑ y, f y := fun f => by
    rw [← sum_fiberwise univ ρ f]
    refine sum_congr rfl fun r _ => ?_
    rw [← sum_fiberwise (univ.filter fun y => ρ y = r) ω f]
    exact sum_congr rfl fun w _ => by rw [filter_filter]
  have hrest : ∑ r, ∑ w, ∑ y with ρ y = r ∧ ω y ≠ w, ‖B w y‖ ^ 2 ≤ ∑ w, ‖B w‖ ^ 2 := by
    rw [sum_comm]
    refine sum_le_sum fun w _ => ?_
    rw [norm_sq_eq_sum]
    calc ∑ r, ∑ y with ρ y = r ∧ ω y ≠ w, ‖B w y‖ ^ 2 =
          ∑ y with ω y ≠ w, ‖B w y‖ ^ 2 := by
          rw [← sum_fiberwise (univ.filter fun y => ω y ≠ w) ρ]
          exact sum_congr rfl fun r _ => by
            rw [filter_filter]
            exact sum_congr (by ext y; simp [and_comm]) fun _ _ => rfl
      _ ≤ ∑ y, ‖B w y‖ ^ 2 := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun _ _ _ => by positivity
  calc _ ≤ ∑ r, ∑ w, (∑ y with ρ y = r ∧ ω y = w, |‖d y‖ ^ 2 - ‖Yd y‖ ^ 2| +
        ∑ y with ρ y = r ∧ ω y ≠ w, ‖B w y‖ ^ 2) :=
        sum_le_sum fun r _ => sum_le_sum fun w _ => hpair r w
    _ = ∑ y, |‖d y‖ ^ 2 - ‖Yd y‖ ^ 2| +
        ∑ r, ∑ w, ∑ y with ρ y = r ∧ ω y ≠ w, ‖B w y‖ ^ 2 := by
        simp only [sum_add_distrib]
        rw [hfib]
    _ ≤ ‖d - Yd‖ * (‖d‖ + ‖Yd‖) + ∑ w, ‖B w‖ ^ 2 :=
        add_le_add (sum_abs_norm_sq_sub_le d Yd) hrest
    _ ≤ (β + β) * (1 + 1) + β ^ 2 := by
        refine add_le_add (mul_le_mul ?_ (add_le_add hd1 hYd1) (by positivity) (by positivity))
          hB2
        rw [hdiff]
        exact (norm_sub_le _ _).trans (add_le_add hB hBd1)
    _ = 4 * β + β ^ 2 := by ring

/-- **The distance of the laws after a block**: the law of the records up to the end of a block,
against the ideal one, which is the ideal law up to its beginning times the ideal conditional law
`κ` of the block. -/
theorem sum_abs_sub_le_of_kernel {R R' : Type*} [Fintype R] [DecidableEq R] [Fintype R']
    (f : R' → R) (μ' π' κ : R' → ℝ) (μ π : R → ℝ) (hκ0 : ∀ r', 0 ≤ κ r')
    (hκ1 : ∀ r, ∑ r' with f r' = r, κ r' ≤ 1) (hπ' : ∀ r', π' r' = κ r' * π (f r')) :
    ∑ r', |μ' r' - π' r'| ≤ ∑ r', |μ' r' - κ r' * μ (f r')| + ∑ r, |μ r - π r| := by
  have h1 : ∑ r', κ r' * |μ (f r') - π (f r')| ≤ ∑ r, |μ r - π r| := by
    rw [← sum_fiberwise univ f]
    refine sum_le_sum fun r _ => ?_
    calc ∑ r' with f r' = r, κ r' * |μ (f r') - π (f r')| =
          (∑ r' with f r' = r, κ r') * |μ r - π r| := by
          rw [sum_mul]
          exact sum_congr rfl fun r' hr' => by rw [(mem_filter.1 hr').2]
      _ ≤ 1 * |μ r - π r| := mul_le_mul_of_nonneg_right (hκ1 r) (abs_nonneg _)
      _ = _ := one_mul _
  calc ∑ r', |μ' r' - π' r'| ≤ ∑ r', (|μ' r' - κ r' * μ (f r')| + κ r' * |μ (f r') - π (f r')|) :=
        sum_le_sum fun r' _ => by
          rw [hπ', ← abs_of_nonneg (hκ0 r'), ← abs_mul, abs_of_nonneg (hκ0 r')]
          calc |μ' r' - κ r' * π (f r')| =
                |(μ' r' - κ r' * μ (f r')) + κ r' * (μ (f r') - π (f r'))| := by ring_nf
            _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact add_le_add le_rfl h1

/-- **The parallelogram identity for signed sums**: the mean of the squared norms of the signed
sums is the sum of the squared norms. -/
theorem sum_norm_sq_sgn [InnerProductSpace ℂ E] {W : Type*} [Fintype W] [DecidableEq W]
    (y : W → E) :
    ∑ ε : W → Bool, ‖∑ w, F2.boolSpin ℂ (ε w) • y w‖ ^ 2 = 2 ^ Fintype.card W * ∑ w, ‖y w‖ ^ 2 := by
  have hn : ∀ x : E, ((‖x‖ ^ 2 : ℝ) : ℂ) = inner ℂ x x := fun x => by
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have h1 : ∀ ε : W → Bool, ((‖∑ w, F2.boolSpin ℂ (ε w) • y w‖ ^ 2 : ℝ) : ℂ) =
      ∑ w, ∑ w', F2.boolSpin ℂ (ε w) * F2.boolSpin ℂ (ε w') * inner ℂ (y w) (y w') := fun ε => by
    rw [hn, sum_inner]
    refine sum_congr rfl fun w _ => ?_
    rw [inner_sum]
    refine sum_congr rfl fun w' _ => ?_
    rw [inner_smul_left, inner_smul_right, conj_sgn]
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [h1]
  calc ∑ ε : W → Bool, ∑ w, ∑ w', F2.boolSpin ℂ (ε w) * F2.boolSpin ℂ (ε w') * inner ℂ (y w) (y w')
      = ∑ w, ∑ w', ∑ ε : W → Bool, F2.boolSpin ℂ (ε w) * F2.boolSpin ℂ (ε w') * inner ℂ (y w) (y w')
        := by
        rw [sum_comm]
        exact sum_congr rfl fun w _ => sum_comm
    _ = ∑ w, ∑ w', (if w = w' then (2 : ℂ) ^ Fintype.card W else 0) * inner ℂ (y w) (y w') := by
        simp only [← sum_mul, sum_sgn_mul_sgn]
    _ = ((2 ^ Fintype.card W * ∑ w, ‖y w‖ ^ 2 : ℝ) : ℂ) := by
        simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, ← hn]
        push_cast
        rw [mul_sum]

end CausalLaw
