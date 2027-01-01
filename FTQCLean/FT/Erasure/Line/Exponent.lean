/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Line.Layers
import FTQCLean.FT.Erasure.Hazard.Packing
import FTQCLean.FT.Erasure.Hazard.Product

/-!
# Exponential strong converse on a line of overlapping loss windows

We give two finite bounds. Disjoint site blocks give a freely
tunable estimate. Grouping the trigger starts retains all the losses,
including those crossing a boundary, and yields a quadratic exponent
uniformly in the window width.
-/

open Finset Real PatternLoss

namespace HazardLoss.Line

variable {n m w B d : ℕ} {p : ℝ}

private def blockMap (h : ∀ i : Fin m, ∀ j : Fin d, i.val * B + j.val < n)
    (i : Fin m) : Fin d ↪ Fin n where
  toFun j := ⟨i.val * B + j.val, h i j⟩
  inj' _ _ he := Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))

private theorem disjoint_maps (h : ∀ i : Fin m, ∀ j : Fin d, i.val * B + j.val < n)
    (hd : d ≤ B) :
    Pairwise fun i j => Disjoint (univ.map (blockMap h i)) (univ.map (blockMap h j)) := by
  intro i j hij
  refine disjoint_left.2 ?_
  intro x hx hy
  obtain ⟨a, _, rfl⟩ := mem_map.1 hx
  obtain ⟨b, _, he⟩ := mem_map.1 hy
  have hv : j.val * B + b.val = i.val * B + a.val := congrArg Fin.val he
  rcases lt_or_gt_of_ne (mt Fin.ext hij) with h | h
  · have hb := Nat.mul_le_mul_right B (show i.val + 1 ≤ j.val from h)
    rw [Nat.succ_mul] at hb
    omega
  have hb := Nat.mul_le_mul_right B (show j.val + 1 ≤ i.val from h)
  rw [Nat.succ_mul] at hb
  omega

variable {α k : Type} [Fintype α] [DecidableEq α] [Fintype k] [DecidableEq k] [Nonempty k]
    {U : KrausFamily k (Fin n → α)} {D : KrausFamily (Fin n → Option α) k}

/-- Finite block estimate for arbitrary quantum codes. A choice of
m blocks of B sites costs the remainder plus the local survivor budgets
and at most two boundary strips per block. -/
theorem fidelity_le_blocks {C : ℝ} (hw : 0 < w) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hb : CommonBound (lost (window B w)) (faultWeight (fun _ => p))
      (2 * ((w - 1 : ℕ) : ℝ) + C * B))
    (hB : 0 < B) (hm : m * B ≤ n)
    (hU : U.IsTP) (hD : D.IsTP) (hd : 2 ≤ Fintype.card α)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hK : ((n : ℝ) - m * (B : ℝ) + m * (2 * ((w - 1 : ℕ) : ℝ) + C * B) +
      θ * (B + 2 : ℝ) * m) * log (Fintype.card α) ≤ log (Fintype.card k)) :
    fidelity (lost (window n w)) (faultWeight (fun _ => p)) U D ≤
      2 * exp (-θ ^ 2 * m / 9) := by
  have hl (i : Fin m) : i.val * B + B ≤ n := by
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right B i.isLt).trans hm
  have hv (i : Fin m) (j : Fin B) : i.val * B + j.val < n := by have := hl i; omega
  have he (i : Fin m) (j : Fin (B + 1 - w)) : i.val * B + j.val < n + 1 - w := by
    have := hl i
    omega
  have : NeZero B := ⟨hB.ne'⟩
  refine fidelity_le_packing (fun _ => hp) (fun _ => hp') (blockMap hv) (blockMap he)
    (disjoint_maps hv le_rfl) (disjoint_maps he (by omega)) (fun _ => window B w) ?_
    (b := fun _ => 2 * ((w - 1 : ℕ) : ℝ) + C * B)
    (fun _ => hb) hU hD hd hθ hθ' ?_
  · intro i j x hx
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hx
    rw [mem_window] at ha ⊢
    change i.val * B + j.val ≤ i.val * B + a.val ∧
      i.val * B + a.val < i.val * B + j.val + w
    omega
  simpa only [Fintype.card_fin, sum_const, card_univ, nsmul_eq_mul] using hK

private theorem group_starts (n w : ℕ) :
    ∃ (m : ℕ) (g : Fin (n + 1 - w) → Fin m),
      (∀ i, (#(lost (window n w) (univ.filter fun j => g j = i)) : ℝ) ≤ 2 * w + 4) ∧
      (n : ℝ) ≤ m * (w + 5 : ℝ) ∧ m * (w + 5 : ℝ) ≤ n + (w + 5 : ℝ) := by
  let L := w + 5
  let m := n / L + 1
  let g (j : Fin (n + 1 - w)) : Fin m :=
    ⟨j.val / L, Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : j.val ≤ n))⟩
  have hL : 0 < L := by unfold L; omega
  have hm : n ≤ m * L := by rw [Nat.mul_comm]; exact (Nat.lt_mul_div_succ n hL).le
  have hm' : m * L ≤ n + L := by
    rw [show m = n / L + 1 from rfl, Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  refine ⟨m, g, ?_, by exact_mod_cast hm, by exact_mod_cast hm'⟩
  intro i
  have hh : #(lost (window n w) (univ.filter fun j => g j = i)) ≤
      #(Ico (i.val * L) (i.val * L + (2 * w + 4))) := by
    refine card_le_card_of_injOn Fin.val (fun a ha => ?_) Fin.val_injective.injOn
    obtain ⟨j, hj, ha⟩ := (mem_lost (window n w)).1 ha
    have he : j.val / L = i.val := congrArg Fin.val (mem_filter.1 hj).2
    have hl := Nat.div_mul_le_self j.val L
    rw [he] at hl
    have hu := Nat.lt_mul_div_succ j.val hL
    rw [he, Nat.mul_comm, Nat.succ_mul] at hu
    rw [mem_window] at ha
    rw [mem_coe, mem_Ico]
    omega
  rw [Nat.card_Ico, Nat.add_sub_cancel_left] at hh
  exact_mod_cast hh

private theorem scale {m w n δ C : ℝ} (hw : 2 ≤ w) (hn : 0 ≤ n) (hm : 0 ≤ m)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (h : 240 * w ≤ δ ^ 2 * n)
    (hu : m * (w + 5) ≤ n + (w + 5)) :
    m * (2 * w + 4) ^ 2 ≤ (3 * δ * n / 20) ^ 2 ∧
      2 * (w - 1) + C * n + 3 * δ * n / 20 + 2 * (5 * δ / 24) * (2 * w + 4 + 6) * m ≤
        (C + δ) * n := by
  have h₀ : 240 * w ≤ δ * n :=
    h.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hδ, hδ']) hn)
  constructor
  · have hc : (2 * w + 4) ^ 2 ≤ 5 * w * (w + 5) := by nlinarith only [hw, sq_nonneg w]
    have hl : m * (w + 5) ≤ 27 / 25 * n := by nlinarith only [hu, h₀, hδ', hn, hw]
    linarith only [mul_le_mul_of_nonneg_left hc hm,
      mul_le_mul_of_nonneg_left hl (show 0 ≤ w by linarith), mul_le_mul_of_nonneg_right h hn]
  linarith only [h₀, hw, mul_le_mul_of_nonneg_left hu hδ,
    mul_le_mul_of_nonneg_right hδ' (show 0 ≤ w + 5 by linarith)]

private theorem exponent {m w n δ : ℝ} (hw : 2 ≤ w) (hm : 0 ≤ m)
    (h : 240 * w ≤ δ ^ 2 * n) (hl : n ≤ m * (w + 5)) :
    9 / 2 * exp (-(5 * δ / 24) ^ 2 * m / 2) ≤ 2 * exp (-δ ^ 2 * n / (360 * w)) := by
  let x := δ ^ 2 * n / (360 * w)
  have hw' : 0 < w := by linarith
  have hx : 2 / 3 ≤ x := (le_div_iff₀ (by positivity)).2 (by linarith only [h])
  have he : 125 / 56 * x ≤ (5 * δ / 24) ^ 2 * m / 2 := by
    have hl' : n ≤ 7 / 2 * m * w := by nlinarith only [hw, hm, hl]
    unfold x
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hl' (sq_nonneg δ)]
  have ha : log (9 / 2) ≤ 2 * log 2 + 1 / 8 := by
    rw [show (9 / 2 : ℝ) = 2 * 2 * (9 / 8) by norm_num, log_mul (by norm_num) (by norm_num),
      log_mul (by norm_num) (by norm_num)]
    linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 8)]
  rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by norm_num)
    (by positivity), log_mul (by norm_num) (by positivity), log_exp, log_exp]
  simp only [neg_mul, neg_div]
  unfold x at he hx
  linarith only [he, hx, ha, log_two_lt_d9]

/-- **Quadratic strong converse for overlapping loss windows.**
Uniform in array length, window width, trigger probability and
local dimension. All trigger locations are grouped by start point.
A group of w+5 starts can affect at most 2w+4 sites. -/
theorem fidelity_le_excess_of_common {C : ℝ} (hw : 0 < w) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hb : ∀ N, CommonBound (lost (window N w)) (faultWeight (fun _ => p))
      (2 * ((w - 1 : ℕ) : ℝ) + C * N))
    (hU : U.IsTP) (hD : D.IsTP) (hd : 2 ≤ Fintype.card α)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hK : (C + δ) * n * log (Fintype.card α) ≤ log (Fintype.card k)) :
    fidelity (lost (window n w)) (faultWeight (fun _ => p)) U D ≤
      2 * exp (-δ ^ 2 * n / (360 * w)) := by
  rcases le_total (δ ^ 2 * n) (240 * (w : ℝ)) with h | h
  · refine (PatternLoss.fidelity_le_one _ (faultWeight_nonneg (fun _ => hp) (fun _ => hp'))
      (sum_faultWeight _) hU hD).trans ?_
    have he : -(2 / 3 : ℝ) ≤ -δ ^ 2 * n / (360 * w) :=
      (le_div_iff₀ (by positivity)).2 (by linarith only [h])
    rw [← log_le_log_iff (by norm_num) (by positivity), log_one, log_mul (by norm_num)
      (by positivity), log_exp]
    linarith only [he, log_two_gt_d9]
  by_cases hw₁ : w = 1
  · subst w
    refine (fidelity_le_blocks (m := n) (B := 1) hw hp hp' (hb 1) (by norm_num) (by simp)
      hU hD hd (show 0 ≤ δ / 3 by positivity) (by linarith) ?_).trans ?_
    · norm_num
      linarith only [hK]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by
      norm_num
      linarith only [mul_nonneg (sq_nonneg δ) (Nat.cast_nonneg (α := ℝ) n)])) (by norm_num)
  have hw₂ : 2 ≤ (w : ℝ) := by exact_mod_cast (show 2 ≤ w by omega)
  obtain ⟨m, g, hc, hl, hu⟩ := group_starts n w
  obtain ⟨hv, hcost⟩ := scale (C := C) hw₂ (Nat.cast_nonneg n) (Nat.cast_nonneg m)
    hδ hδ' h hu
  refine (HazardLoss.fidelity_le_groups (fun _ => hp) (fun _ => hp') (hb n)
    g (by positivity) hc (by positivity) hv hU hD hd (show 0 ≤ 5 * δ / 24 by positivity)
    (by linarith) ?_).trans (exponent hw₂ (Nat.cast_nonneg m) h hl)
  rw [Nat.cast_sub hw, Nat.cast_one]
  exact (mul_le_mul_of_nonneg_right hcost (log_nonneg
    (by exact_mod_cast (show 1 ≤ Fintype.card α by omega)))).trans hK

/-- The strongest of the established line ceilings can be used
at every length, including in the intermediate regime. -/
theorem fidelity_le_excess (hw : 0 < w) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hU : U.IsTP) (hD : D.IsTP) (hd : 2 ≤ Fintype.card α)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hK : (ceiling w p + δ) * n * log (Fintype.card α) ≤ log (Fintype.card k)) :
    fidelity (lost (window n w)) (faultWeight (fun _ => p)) U D ≤
      2 * exp (-δ ^ 2 * n / (360 * w)) :=
  fidelity_le_excess_of_common hw hp hp' (ceiling_spec hw hp hp').2 hU hD hd hδ hδ' hK

end HazardLoss.Line
