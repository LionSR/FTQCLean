/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Logic.Function.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Maximum Nash welfare allocations are envy-free up to one good

Indivisible goods `G` are allocated to agents `N` (`a : G → N`), agent `i` valuing good `g` at
`v i g > 0` additively: `val a i j = ∑_{a g = j} v i g` is `i`'s value for `j`'s bundle and
`util a i = val a i i`. An allocation is **EF1** (envy-free up to one good) if whenever `i`
envies `j`, removing some single good from `j`'s bundle eliminates the envy. The **Nash welfare**
is `∏ᵢ util a i`.

* `NashWelfare.ef1_of_max` (Caragiannis–Kurokawa–Moulin–Procaccia–Shah–Wang): **an allocation
  maximising the Nash welfare, with positive welfare, is EF1.** If `i` envies `j` even after
  removing any good, move from `j` to `i` the good `g` minimising `v j g / v i g`; the Nash
  welfare strictly increases.
* `NashWelfare.pareto_of_max`: it is Pareto optimal.
* `NashWelfare.exists_ef1_pareto`: with at least as many goods as agents, an allocation that is
  simultaneously EF1 and Pareto optimal exists.

## References

* I. Caragiannis, D. Kurokawa, H. Moulin, A. D. Procaccia, N. Shah and J. Wang, *The
  unreasonable fairness of maximum Nash welfare*, ACM Trans. Econ. Comput. 7 (2019).
-/

open Finset Function

namespace NashWelfare

variable {N G : Type*} [Fintype N] [DecidableEq N] [Fintype G] [DecidableEq G]
  (v : N → G → ℝ)

/-- Agent `i`'s value for agent `j`'s bundle. -/
def val (a : G → N) (i j : N) : ℝ := ∑ g, if a g = j then v i g else 0

/-- Agent `i`'s utility. -/
def util (a : G → N) (i : N) : ℝ := val v a i i

/-- The Nash welfare. -/
def nw (a : G → N) : ℝ := ∏ i, util v a i

/-- Envy-freeness up to one good. -/
def EF1 (a : G → N) : Prop :=
  ∀ i j, val v a i j ≤ util v a i ∨ ∃ g, a g = j ∧ val v a i j - v i g ≤ util v a i

omit [Fintype N] [DecidableEq G] in
lemma val_nonneg (hv : ∀ i g, 0 < v i g) (a : G → N) (i j : N) : 0 ≤ val v a i j :=
  sum_nonneg fun g _ => by split_ifs <;> simp [(hv i g).le]

omit [Fintype N] in
/-- Moving good `g` to agent `i`. -/
lemma val_update (a : G → N) (g : G) (i k j : N) :
    val v (update a g i) k j =
      val v a k j - (if a g = j then v k g else 0) + (if i = j then v k g else 0) := by
  unfold val
  rw [← add_sum_erase _ _ (mem_univ g), ← add_sum_erase _ _ (mem_univ g), update_self]
  have : ∑ h ∈ univ.erase g, (if update a g i h = j then v k h else 0) =
      ∑ h ∈ univ.erase g, (if a h = j then v k h else 0) :=
    sum_congr rfl fun h hh => by rw [update_of_ne (ne_of_mem_erase hh)]
  rw [this]
  ring

omit [DecidableEq G] in
lemma util_pos_of_nw_pos (hv : ∀ i g, 0 < v i g) {a : G → N} (h : 0 < nw v a) (i : N) :
    0 < util v a i := by
  rcases (val_nonneg v hv a i i).eq_or_lt with h0 | h0
  · exact absurd h (by
      rw [nw, prod_eq_zero (mem_univ i) (show util v a i = 0 from h0.symm)]
      exact lt_irrefl 0)
  · exact h0

omit [DecidableEq G] in
/-- **Maximum Nash welfare implies EF1.** -/
theorem ef1_of_max (hv : ∀ i g, 0 < v i g) {a : G → N} (hmax : ∀ b, nw v b ≤ nw v a)
    (hpos : 0 < nw v a) : EF1 v a := by
  classical
  intro i j
  by_contra hcon
  simp only [not_or, not_exists, not_and, not_le] at hcon
  obtain ⟨henvy, hall⟩ := hcon
  have hij : i ≠ j := fun e => by subst e; exact lt_irrefl _ henvy
  set B := univ.filter fun g => a g = j
  have hB : B.Nonempty := by
    by_contra hB
    rw [not_nonempty_iff_eq_empty] at hB
    have : val v a i j = 0 := by
      rw [val, ← sum_filter]
      change ∑ g ∈ B, v i g = 0
      rw [hB, sum_empty]
    linarith [val_nonneg v hv a i i, show util v a i = val v a i i from rfl]
  -- the good minimising `v j g / v i g` in `j`'s bundle
  obtain ⟨g, hgB, hgmin⟩ := exists_min_image B (fun g => v j g / v i g) hB
  have hag : a g = j := (mem_filter.1 hgB).2
  set p := v i g
  set q := v j g
  set r := q / p
  have hp : 0 < p := hv i g
  have hq : 0 < q := hv j g
  have hr : 0 < r := div_pos hq hp
  set ui := util v a i
  set uj := util v a j
  set Vi := val v a i j
  have hVi : Vi = ∑ h ∈ B, v i h := by simp only [Vi, val, ← sum_filter]; rfl
  have huj : uj = ∑ h ∈ B, v j h := by simp only [uj, util, val, ← sum_filter]; rfl
  -- the minimal ratio is at most the ratio of the sums
  have hratio : r * Vi ≤ uj := by
    rw [hVi, huj, mul_sum]
    refine sum_le_sum fun h hh => ?_
    have := hgmin h hh
    rw [div_le_div_iff₀ hp (hv i h)] at this
    rw [div_mul_eq_mul_div, div_le_iff₀ hp]
    linarith
  have hviol : ui + p < Vi := by have := hall g hag; linarith
  -- moving `g` from `j` to `i` increases the Nash welfare
  set b := update a g i
  have hbi : util v b i = ui + p := by
    rw [show util v b i = val v b i i from rfl, val_update]
    simp only [hag, hij.symm, ite_false, ite_true, ui, util, p]; ring
  have hbj : util v b j = uj - q := by
    rw [show util v b j = val v b j j from rfl, val_update]
    simp only [hag, ite_true, hij, ite_false, uj, util, q]; ring
  have hbk : ∀ k, k ≠ i → k ≠ j → util v b k = util v a k := by
    intro k hki hkj
    rw [show util v b k = val v b k k from rfl, val_update]
    simp only [hag, Ne.symm hkj, Ne.symm hki, ite_false, util]; ring
  have hgain : ui * uj < (ui + p) * (uj - q) := by
    have h1 : (ui + p) * (uj - q) - ui * uj = p * (uj - r * (ui + p)) := by
      simp only [r]; field_simp; ring
    have h2 : 0 < uj - r * (ui + p) := by nlinarith
    nlinarith
  set P := ∏ k ∈ (univ.erase i).erase j, util v a k
  have hP : 0 < P := prod_pos fun k _ => util_pos_of_nw_pos v hv hpos k
  have hj : j ∈ univ.erase i := mem_erase.2 ⟨Ne.symm hij, mem_univ j⟩
  have ha : nw v a = ui * (uj * P) := by
    rw [nw, ← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ hj]
  have hb : nw v b = (ui + p) * ((uj - q) * P) := by
    rw [nw, ← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ hj, hbi, hbj]
    congr 2
    exact prod_congr rfl fun k hk => hbk k (ne_of_mem_erase (mem_of_mem_erase hk))
      (ne_of_mem_erase hk)
  have := hmax b
  rw [ha, hb] at this
  nlinarith

/-- A Pareto improvement over `a`. -/
def ParetoDominates (b a : G → N) : Prop :=
  (∀ i, util v a i ≤ util v b i) ∧ ∃ i, util v a i < util v b i

omit [DecidableEq G] in
/-- **Maximum Nash welfare implies Pareto optimality.** -/
theorem pareto_of_max (hv : ∀ i g, 0 < v i g) {a : G → N} (hmax : ∀ b, nw v b ≤ nw v a)
    (hpos : 0 < nw v a) (b : G → N) : ¬ ParetoDominates v b a := by
  rintro ⟨hle, i, hlt⟩
  have := hmax b
  have hlt' : nw v a < nw v b :=
    prod_lt_prod₀ (fun k _ => util_pos_of_nw_pos v hv hpos k)
      (fun k _ => hle k) ⟨i, mem_univ i, hlt⟩
  linarith

omit [DecidableEq G] in
/-- **Existence.** With at least as many goods as agents (and positive values), some allocation
is both EF1 and Pareto optimal. -/
theorem exists_ef1_pareto [Nonempty N] (hv : ∀ i g, 0 < v i g)
    (hcard : Fintype.card N ≤ Fintype.card G) :
    ∃ a : G → N, EF1 v a ∧ ∀ b, ¬ ParetoDominates v b a := by
  classical
  -- an allocation giving every agent some good has positive welfare
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  set a₀ : G → N := invFun f
  have ha₀ : 0 < nw v a₀ := by
    refine prod_pos fun i _ => ?_
    have hfi : a₀ (f i) = i := leftInverse_invFun f.injective i
    calc 0 < v i (f i) := hv i (f i)
      _ ≤ util v a₀ i := by
          rw [util, val, ← sum_filter]
          exact single_le_sum (fun h _ => (hv i h).le) (mem_filter.2 ⟨mem_univ _, hfi⟩)
  obtain ⟨a, -, hmax⟩ := exists_max_image (univ : Finset (G → N)) (nw v) ⟨a₀, mem_univ _⟩
  have hpos : 0 < nw v a := ha₀.trans_le (hmax a₀ (mem_univ _))
  exact ⟨a, ef1_of_max v hv (fun b => hmax b (mem_univ b)) hpos,
    pareto_of_max v hv (fun b => hmax b (mem_univ b)) hpos⟩

end NashWelfare
