/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.LineLayers
import FTQCLean.FT.Erasure.HazardPacking

/-!
# Exponential strong converse on a line of overlapping loss windows

Partition the array into disjoint blocks. Only triggers contained in
a block are needed for the upper bound. The actual channel includes
all triggers, including those crossing a boundary. Both the block
size and the window width may vary with the array length.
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
theorem fidelity_le_blocks (hw : 0 < w) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hB : 0 < B) (hm : m * B ≤ n)
    (hU : U.IsTP) (hD : D.IsTP) (hd : 2 ≤ Fintype.card α)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hK : ((n : ℝ) - m * (B : ℝ) + m * (2 * ((w - 1 : ℕ) : ℝ) + ceiling w p * B) +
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
    (b := fun _ => 2 * ((w - 1 : ℕ) : ℝ) + ceiling w p * B)
    (fun _ => (ceiling_spec hw hp hp').2 B) hU hD hd hθ hθ' ?_
  · intro i j x hx
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hx
    rw [mem_window] at ha ⊢
    change i.val * B + j.val ≤ i.val * B + a.val ∧
      i.val * B + a.val < i.val * B + j.val + w
    omega
  simpa only [Fintype.card_fin, sum_const, card_univ, nsmul_eq_mul] using hK

private theorem choose_blocks {δ : ℝ} (hw : 0 < w) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (h : 5 * (w : ℝ) ≤ δ * n) {C : ℝ} (hC : 0 ≤ C) :
    ∃ m B : ℕ, 0 < B ∧ m * B ≤ n ∧ δ * n ≤ 10 * w * (m : ℝ) ∧
      (n : ℝ) - m * (B : ℝ) + m * (2 * ((w - 1 : ℕ) : ℝ) + C * B) +
        δ / 2 * (B + 2 : ℝ) * m ≤ (C + δ) * n := by
  let m := ⌊δ * n / (5 * w)⌋₊
  let B := n / m
  have hm : 0 < m := Nat.floor_pos.2 ((le_div_iff₀ (by positivity)).2 (by simpa using h))
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hw' : 1 ≤ (w : ℝ) := by exact_mod_cast hw
  have hB : m * B ≤ n := Nat.mul_div_le _ _
  have hℓ : (m : ℝ) * (5 * w) ≤ δ * n :=
    (le_div_iff₀ (by positivity)).1 <| Nat.floor_le (by positivity)
  have hu : δ * n < (m + 1 : ℝ) * (5 * w) :=
    (div_lt_iff₀ (by positivity)).1 (Nat.lt_floor_add_one _)
  have hr : (n : ℝ) < m * (B + (1 : ℝ)) := by
    unfold B
    exact_mod_cast Nat.lt_mul_div_succ n hm
  have ha : 5 * w ≤ δ * (B + 1 : ℝ) := by
    apply le_of_mul_le_mul_left _ (show 0 < (m : ℝ) by positivity)
    linarith only [hℓ, mul_le_mul_of_nonneg_left hr.le hδ]
  have ht : 4 * (w : ℝ) ≤ δ * B := by linarith
  refine ⟨m, B, ?_, hB, ?_, ?_⟩
  · exact Nat.pos_of_ne_zero fun he => by rw [he, Nat.cast_zero, mul_zero] at ht; linarith
  · linarith only [hu, mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg (α := ℝ) w)]
  have hb : 1 + 2 * ((w - 1 : ℕ) : ℝ) + δ / 2 * (B + 2 : ℝ) ≤ δ * B := by
    rw [Nat.cast_sub hw, Nat.cast_one]
    linarith
  have he : (m : ℝ) * B ≤ n := by exact_mod_cast hB
  linarith only [hr, mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_left he (add_nonneg hC hδ)]

/-- **Strong converse for overlapping loss windows.** Uniform in
the length n, width w, trigger probability p and local dimension.
Any excess δ above the line ceiling forces exponential decay on the
scale n/w, including at both threshold probabilities. -/
theorem fidelity_le_excess (hw : 0 < w) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hU : U.IsTP) (hD : D.IsTP) (hd : 2 ≤ Fintype.card α)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hK : (ceiling w p + δ) * n * log (Fintype.card α) ≤ log (Fintype.card k)) :
    fidelity (lost (window n w)) (faultWeight (fun _ => p)) U D ≤
      2 * exp (-δ ^ 3 * n / (360 * w)) := by
  rcases le_total (5 * (w : ℝ)) (δ * n) with h | h
  · obtain ⟨m, B, hB, hm, he, hg⟩ := choose_blocks hw hδ hδ' h (ceiling_spec hw hp hp').1
    have hl : 0 ≤ log (Fintype.card α) :=
      log_nonneg (by exact_mod_cast (show 1 ≤ Fintype.card α by omega))
    refine (fidelity_le_blocks hw hp hp' hB hm hU hD hd (show 0 ≤ δ / 2 by positivity)
      (by linarith) ((mul_le_mul_of_nonneg_right hg hl).trans hK)).trans ?_
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by norm_num)
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg δ)]
  refine (PatternLoss.fidelity_le_one _ (faultWeight_nonneg (fun _ => hp) (fun _ => hp'))
    (sum_faultWeight _) hU hD).trans ?_
  have h₁ : δ ^ 3 * n ≤ 5 * (w : ℝ) :=
    (mul_le_mul_of_nonneg_right (show δ ^ 3 ≤ δ by
      simpa using pow_le_pow_of_le_one hδ hδ' (by norm_num : 1 ≤ (3 : ℕ)))
      (Nat.cast_nonneg _)).trans h
  have hx : -(1 / 2 : ℝ) ≤ -δ ^ 3 * n / (360 * w) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [h₁, Nat.cast_nonneg (α := ℝ) w]
  linarith only [hx, add_one_le_exp (-δ ^ 3 * n / (360 * w))]

end HazardLoss.Line
