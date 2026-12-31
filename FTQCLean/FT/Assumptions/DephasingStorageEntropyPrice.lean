/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.DephasingStorageFrameReward

/-!
# A bound on the final entropy of a noisy binary frame

Give each block containing the target shift a price no greater than
the sum of its expected rank gain and a bonus for losing the shift.
A lost shift stays lost. Concavity then pays for these prices from
the final entropy and the probability of a lost logical direction.
-/

open Module Real Finset

namespace DephasingStorageClifford

variable {V : Type*} [AddCommGroup V] [Fintype V] [Module F2 V]
  {P : V → ℝ} {p L : ℝ} {t : V} {W : Submodule F2 V} {T n : ℕ}

local notation "Space" => Submodule F2 V

open scoped Classical in
private noncomputable def bonus (t : V) (L : ℝ) (W : Space) : ℝ :=
  if t ∈ W then L else 0

private theorem accumulate (hp : 0 ≤ p) (hp' : 2 * p ≤ 1) (hL : 0 ≤ L)
    (M : Fin T → Fin n → V) (w : Fin T → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hm : ∀ i, 0 < w i → ∃ a : Fin n → F2, ∑ j, a j • M i j = t)
    (hd : ∀ i (r : ℕ), w i ≤ 2 * p * r * log 2 + (2 * p) ^ r * L)
    (hP : FrameLaw P) (hu : UniformAlong P W) :
    finrank F2 W * log 2 + bonus t L W ≤
      reward t L ((∑ i, w i) + L) (runSteps p T M P) := by
  classical
  induction T generalizing W P with
  | zero =>
    have ht := hu.entropy hP
    simp only [runSteps, reward, univ_eq_empty, sum_empty, zero_add, bonus]
    split
    next hh => rw [hu.tv_eq_zero hh]; linarith
    linarith only [ht, mul_le_mul_of_nonneg_left (hP.tv_le_one t) hL]
  | succ T ih =>
    let M' := fun i : Fin T => M i.castSucc
    let w' := fun i : Fin T => w i.castSucc
    let cs := List.ofFn (M (Fin.last T))
    let F := fun Q => reward t L ((∑ i, w' i) + L) (runSteps p T M' Q)
    have hw' : ∀ i, 0 ≤ w' i := fun i => hw _
    have hb : ∀ U, 0 ≤ bonus t L U := fun U => ite_nonneg hL le_rfl
    have hf : ∀ U Q, FrameLaw Q → UniformAlong Q U →
        finrank F2 U * log 2 + bonus t L U ≤ F Q := by
      intro U Q hQ hU
      exact ih M' w' hw' (fun i => hm i.castSucc) (fun i => hd i.castSucc) hQ hU
    have ha : 0 ≤ (∑ i, w' i) + L := add_nonneg (sum_nonneg fun i _ => hw' i) hL
    have h := block_gain hp hp' F (bonus t L) hb
      (reward_split t L ha hp hp' M') hf hP hu cs
    by_cases hu' : t ∈ W
    · have hur := hu.run p M
      rw [reward, hur.tv_eq_zero hu', bonus, ite_eq_left hu', mul_zero, sub_zero]
      exact add_le_add (hur.entropy (hP.run hp (by linarith) M)) le_rfl
    rw [runSteps, stepNoise, ← run_list]
    let r := finrank F2 (extendBlock W cs) - finrank F2 W
    have hw₁ : w (Fin.last T) ≤ 2 * p * r * log 2 +
        (2 * p) ^ r * bonus t L (extendBlock W cs) := by
      rcases (hw (Fin.last T)).eq_or_lt with he | he
      · rw [← he]
        have hl : 0 ≤ log 2 := log_nonneg (by norm_num)
        exact add_nonneg (by positivity) (mul_nonneg (by positivity) (hb _))
      obtain ⟨a, hsum⟩ := hm (Fin.last T) he
      have hmem : t ∈ extendBlock W cs := by
        rw [← hsum]
        refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
        exact Submodule.mem_sup_right (Submodule.subset_span (by simp [cs]))
      rw [bonus, ite_eq_left hmem]
      exact hd _ _
    have hlaw := hP.run hp (by linarith) M
    rw [runSteps, stepNoise, ← run_list] at hlaw
    have hwt := mul_le_mul_of_nonneg_left (hlaw.tv_le_one t) (hw (Fin.last T))
    rw [bonus, ite_eq_right hu', reward, Fin.sum_univ_castSucc]
    unfold F at h
    rw [reward] at h
    dsimp only [r, M', w', cs] at h hw₁
    linarith only [hwt, h, hw₁]

/-- **Finite entropy bound.** `D` selects the layers containing
the target shift in their span. For a trade of `L` nats per lost
direction, choose any common price `d` below the cost at every rank.
The initial law need not be pure or concentrated in a single coset. -/
theorem entropy_price (hp : 0 ≤ p) (hp' : 2 * p ≤ 1)
    (M : Fin T → Fin n → V) (D : Finset (Fin T))
    (hD : ∀ i ∈ D, ∃ a : Fin n → F2, ∑ j, a j • M i j = t)
    (hP : FrameLaw P) (hL : 0 ≤ L) {d : ℝ} (hd : 0 ≤ d)
    (hc : ∀ r : ℕ, d ≤ 2 * p * r * log 2 + (2 * p) ^ r * L) :
    let Q := runSteps p T M P
    (D.card * d + L) * tv t Q ≤ DiscreteEntropy.H Q + L := by
  let w := fun i => if i ∈ D then d else 0
  have hw : ∀ i, 0 ≤ w i := fun i => ite_nonneg hd le_rfl
  have hm : ∀ i, 0 < w i → ∃ a : Fin n → F2, ∑ j, a j • M i j = t := by
    intro i hi
    apply hD
    by_contra hn
    simp [w, hn] at hi
  have hc' : ∀ i (r : ℕ), w i ≤ 2 * p * r * log 2 + (2 * p) ^ r * L :=
    fun i r => le_trans (show w i ≤ d by
      unfold w
      split <;> first | exact le_rfl | exact hd) (hc r)
  have hu : UniformAlong P ⊥ := by
    intro x c hc
    simp [show c = 0 by simpa using hc]
  have h := accumulate hp hp' hL M w hw hm hc' hP hu
  have he : ∑ i, w i = D.card * d := by simp [w]
  have hb : 0 ≤ bonus t L (⊥ : Space) := by
    classical
    exact ite_nonneg hL le_rfl
  rw [reward, he] at h
  have hl : 0 ≤ log 2 := log_nonneg (by norm_num)
  exact sub_nonneg.mp ((add_nonneg (by positivity) hb).trans h)

end DephasingStorageClifford
