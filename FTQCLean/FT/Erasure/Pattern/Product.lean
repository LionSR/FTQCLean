/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.ProductOverlap
import FTQCLean.FT.Erasure.Pattern.Cube
import FTQCLean.FT.Erasure.Pattern.SurvivorDistance
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A strong converse for erasures driven by independent samples

The erasure set can be any function of the samples, including highly
overlapping and nonmonotone losses. The dual mean budget for common
survivors enters with coefficient one. Two costs measure the effect
of changing the samples. The first is the Euclidean norm V of their
individual sensitivities. The second is the sum S of the t largest
sensitivities, paid twice for the two Hamming balls.

The proof combines a signed local approximation with pair extraction
inside an event of mass one half. No concentration assumption on an
optimal coupling of the two erasure patterns is needed.
-/

open Finset EfronStein Real Capacity

namespace PatternLoss.CommonBound

variable {Ω ι α k : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]
  [Fintype α] [DecidableEq α] [Fintype k] [DecidableEq k] [Nonempty k]
  {n t : ℕ} {X : (Fin n → Ω) → Finset ι} {r : Ω → ℝ} {c : Fin n → ℝ} {b V S : ℝ}
  {U : KrausFamily k (ι → α)} {D : KrausFamily (ι → Option α) k}

/-- **Finite overlap estimate for correlated erasures.** The radius t
is free. The term containing the signed approximation error is linear
in the fidelity, so its exponent is retained on solving the inequality. -/
theorem fidelity_sq_le (hb : CommonBound X (fun x => ∏ i, r (x i)) b)
    (hr : ∀ a, 0 ≤ r a) (h1 : ∑ a, r a = 1) (hc : BoundedChanges X c)
    (hV : 0 ≤ V) (hv : ∑ i, c i ^ 2 ≤ V ^ 2) (ht : t ≤ n)
    (hS : ∀ s : Finset (Fin n), #s ≤ t → ∑ i ∈ s, c i ≤ S)
    (hU : U.IsTP) (hD : D.IsTP) (hd : 2 ≤ Fintype.card α) :
    let F := fidelity X (fun x => ∏ i, r (x i)) U D
    F ^ 2 ≤ 2 * (24 ^ t) ^ 2 *
      exp ((b + V + 2 * S) * log (Fintype.card α) - log (Fintype.card k)) +
        4 * SignedCube.error n t ^ 2 * F := by
  classical
  let P (x) := entFidelity (D.map ∘ₗ (flaggedErasure (X x)).map ∘ₗ U.map)
  have hw (x : Fin n → Ω) : 0 ≤ ∏ i, r (x i) := prod_nonneg fun i _ => hr _
  obtain ⟨I, _, v, u, hv', hs, hu, hp⟩ := fidelity_tests hU hD
  have hP (x) : 0 ≤ P x := (sum_nonneg fun i _ => sq_nonneg _).trans (hu (X x))
  let d := (Fintype.card α : ℝ)
  let M := (Fintype.card k : ℝ)
  have hd' : (2 : ℝ) ≤ d := by unfold d; exact_mod_cast hd
  have hd₀ : 0 < d := by linarith
  have hM : 0 < M := by unfold M; positivity
  let B := exp ((b + V + 2 * S) * log d - log M)
  have he : fidelity X (fun x => ∏ i, r (x i)) U D = E r P := fidelity_eq X hw U D
  dsimp only
  rw [he]
  rcases (E_nonneg hr hP).eq_or_lt with hz | h
  · rw [← hz, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)]
    positivity
  obtain ⟨s, hmass, hgood⟩ := ProductApprox.good_set hr h1 ht h v (fun x => u (X x)) hv'.le
    (fun x => hs (X x)) (fun x => hu (X x))
  obtain ⟨x, hx, y, hy, hxy⟩ := hb.exists_pair hr h1 hc hV hv hmass
  refine hgood x hx y hy B (exp_pos _).le ?_
  intro a a' ha ha'
  have hdiff (z z' : Fin n → Ω) (hz : hammingDist z z' ≤ t) :
      (#(X z \ X z') : ℝ) ≤ S := by
    refine le_trans ?_ (hS _ hz)
    exact hc.diff_le z z' _ fun i hi => by simpa using hi
  have hcost : (#(X a ∪ X a')ᶜ : ℝ) ≤ b + V + 2 * S := by
    linarith only [covered (X x) (X y) (X a) (X a'), hxy, hdiff x a ha, hdiff y a' ha']
  have hdim : min M (d ^ #(X a ∪ X a')ᶜ) / M ≤ B := by
    refine (div_le_div_of_nonneg_right (min_le_right _ _) hM.le).trans ?_
    unfold B
    rw [exp_sub, exp_log hM]
    refine div_le_div_of_nonneg_right ?_ hM.le
    rw [← log_le_iff_le_exp (pow_pos hd₀ _), log_pow]
    exact mul_le_mul_of_nonneg_right hcost (log_nonneg (by linarith))
  refine (hp (X a) (X a')).trans (le_trans ?_ hdim)
  exact mul_le_of_le_one_right (by positivity)
    (by linarith only [pointwise_le_one hU hD (X a), pointwise_le_one hU hD (X a')])

private theorem solve {F X Y : ℝ} (hY : 0 < Y)
    (h : F ^ 2 ≤ 2 * Y ^ 2 + 4 * X * F) (hX : X ≤ Y) : F ≤ 9 / 2 * Y := by
  by_contra! hf
  have hF : 0 ≤ F := by linarith
  nlinarith only [h, mul_le_mul_of_nonneg_right hX hF, mul_pos (sub_pos.2 hf)
    (show 0 < F + Y / 2 by linarith), sq_nonneg Y]

private theorem cost {b V S ρ M d : ℝ} (hd : 2 ≤ d)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (ht : (t : ℝ) ≤ ρ * n)
    (hK : (b + V + 2 * S + 12 * ρ * n) * log d ≤ log M) :
    ((24 : ℝ) ^ t) ^ 2 * exp ((b + V + 2 * S) * log d - log M) ≤
      exp (-ρ ^ 2 * n / 2) ^ 2 := by
  have hl : 1 / 2 ≤ log d := by
    linarith only [log_le_log (by norm_num : (0 : ℝ) < 2) hd, log_two_gt_d9]
  have hlog : log 24 ≤ 5 * log d := by
    have h := log_le_log (by norm_num : (0 : ℝ) < 24) (show (24 : ℝ) ≤ 2 ^ 5 by norm_num)
    rw [log_pow] at h
    push_cast at h
    linarith only [h, log_le_log (by norm_num : (0 : ℝ) < 2) hd]
  have hx : ρ ^ 2 * n ≤ ρ * n := mul_le_mul_of_nonneg_right
    (by nlinarith only [hρ, hρ']) (Nat.cast_nonneg _)
  rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity)
    (by positivity), log_pow, log_pow, log_exp, log_pow, log_exp]
  push_cast
  linarith only [hK, hx, mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg t),
    mul_le_mul_of_nonneg_right ht (show 0 ≤ log d by linarith),
    mul_le_mul_of_nonneg_left hl (show 0 ≤ ρ * n by positivity)]

/-- **Quadratic strong converse.** If resampling a single input
adds at most A erasures, then a slack of V + 2ρ(A+6)n above the
common-survivor budget gives fidelity at most (9/2) exp(−ρ² n/2).
One may take V = A√n. -/
theorem fidelity_le_fraction (hb : CommonBound X (fun x => ∏ i, r (x i)) b)
    (hr : ∀ a, 0 ≤ r a) (h1 : ∑ a, r a = 1) {A : ℝ} (hA : 0 ≤ A)
    (hc : BoundedChanges X (fun _ => A)) (hV : 0 ≤ V) (hv : n * A ^ 2 ≤ V ^ 2)
    (hU : U.IsTP) (hD : D.IsTP) (hd : 2 ≤ Fintype.card α)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (hK : (b + V + 2 * ρ * (A + 6) * n) * log (Fintype.card α) ≤ log (Fintype.card k)) :
    fidelity X (fun x => ∏ i, r (x i)) U D ≤ 9 / 2 * exp (-ρ ^ 2 * n / 2) := by
  obtain ⟨t, ht, ht', hs⟩ := SignedCube.exists_radius hρ hρ' n
  have hS (s : Finset (Fin n)) (h : #s ≤ t) : ∑ _i ∈ s, A ≤ ρ * n * A := by
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.2 h).trans ht') hA
  have hv' : ∑ _i : Fin n, A ^ 2 ≤ V ^ 2 := by
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using hv
  have hc' := cost (by exact_mod_cast hd : (2 : ℝ) ≤ Fintype.card α)
    (M := Fintype.card k) hρ hρ' ht' (b := b) (V := V)
    (S := ρ * n * A) (by linarith only [hK])
  refine solve (exp_pos _) ((hb.fidelity_sq_le hr h1 hc hV hv' ht hS hU hD hd).trans
    (add_le_add_left ?_ _)) ?_
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hc' (by norm_num)
  refine (pow_le_pow_left₀ (exp_pos _).le hs 2).trans_eq ?_
  rw [sq, ← exp_add]
  congr 1
  ring

end PatternLoss.CommonBound
