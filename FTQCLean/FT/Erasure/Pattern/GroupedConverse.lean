/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Pattern.Cube
import FTQCLean.FT.Erasure.Pattern.SurvivorProduct
import FTQCLean.FT.Noise.Models.SwapFlags

/-!
# A finite strong converse from local common survivors

A partition into independently refreshable groups gives a fidelity
bound for arbitrary quantum codes. Each group pays the chord bound
for its expected common survivors. Unassigned sites may be charged
in full. The actual loss can include additional faults, even ones
depending on several groups.
-/

open Finset Real SignedCube Bonami

namespace PatternLoss

variable {ι κ Ω α k : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype Ω] {w : Ω → ℝ} {n t : ℕ} {Q : Fin n → Ω → Finset κ}

namespace Refresh

/-- Disjoint groups of independent triggers can be refreshed. -/
def ofFlags {β : Type} [Fintype β] [DecidableEq β] (p : β → ℝ)
    (S : Fin n → Finset β) (hs : Pairwise (Function.onFun Disjoint S))
    (Q : Fin n → Finset β → Finset κ)
    (hsupp : ∀ i X Y, (∀ j ∈ S i, j ∈ X ↔ j ∈ Y) → Q i X = Q i Y) :
    Refresh (faultWeight p) Q where
  put i := refreshFlags (S i)
  same i x a := hsupp i _ _ fun j hj => by simp [mem_refreshFlags, hj]
  other := by
    intro i j h x a
    exact hsupp j _ _ fun l hl => by
      simp [mem_refreshFlags, disjoint_left.1 (hs h) hl]
  invariant i := sum_faultWeight_refresh p (S i)

private theorem common_agree (v : Fin n → Bool → Finset κ) (s z : Fin n → Bool)
    (hz : wt z ≤ t) :
    (∑ i, (#(v i (s i) ∪ v i (opposite s z i))ᶜ : ℝ)) ≤
      t * (Fintype.card κ : ℝ) + ∑ i, (#(v i true ∪ v i false)ᶜ : ℝ) := by
  have hi (i : Fin n) :
      (#(v i (s i) ∪ v i (opposite s z i))ᶜ : ℝ) ≤
        (if z i then (Fintype.card κ : ℝ) else 0) + #(v i true ∪ v i false)ᶜ := by
    by_cases h : z i = true
    · rw [ite_eq_left h]
      exact (show (#_ : ℝ) ≤ Fintype.card κ from by exact_mod_cast card_le_univ _).trans
        (le_add_of_nonneg_right (by positivity))
    rw [ite_eq_right h, zero_add]
    have hn := mt (opposite_agree s z i).1 h
    cases ha : s i <;> cases hb : opposite s z i <;> simp [ha, hb, union_comm] at hn ⊢
  refine (sum_le_sum fun i _ => hi i).trans ?_
  rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
  exact add_le_add_left (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hz) (by positivity)) _

variable [Fintype α] [DecidableEq α] [Fintype k] [DecidableEq k] [Nonempty k]
  {U : KrausFamily k (ι → α)} {D : KrausFamily (ι → Option α) k}

/-- **Finite fidelity bound for independent groups.** K is a lower
bound on the log of the logical dimension in units of the physical
alphabet. Each local loss pattern Q i is refreshable. The sole
geometric condition is the bound on common survivors in terms of
the local counts and a remainder r. -/
theorem fidelity_le (R : Refresh w Q) (hw : ∀ a, 0 ≤ w a) (hm : ∑ a, w a = 1)
    {b : Fin n → ℝ} (hb : ∀ i, CommonBound (Q i) w (b i))
    {loss : Ω → Finset ι} {r : ℝ}
    (hg : ∀ a c, (#(loss a ∪ loss c)ᶜ : ℝ) ≤ r + ∑ i, (#(Q i a ∪ Q i c)ᶜ : ℝ))
    (hU : U.IsTP) (hD : D.IsTP) (hd : 2 ≤ Fintype.card α) {K η : ℝ} (ht : t ≤ n) (hη : 0 ≤ η)
    (hη' : η ≤ log (Fintype.card α))
    (hK : K * log (Fintype.card α) ≤ log (Fintype.card k)) :
    fidelity loss w U D ≤ SignedCube.error n t +
      exp (η * (r + t * ((Fintype.card κ : ℝ) + 3) - K)) *
        ∏ i, (1 + CommonBound.slope η (Fintype.card κ) * b i) := by
  let A := exp (η * (r + t * ((Fintype.card κ : ℝ) + 3) - K))
  have hA : 0 ≤ A := (exp_pos _).le
  rw [fidelity_eq loss hw]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2 : ℝ) ^ n)
  refine (R.average_le hw hm hb (L := 2 ^ n * SignedCube.error n t) hη
    (show 0 ≤ 2 ^ n * A from by positivity) _ ?_).trans_eq ?_
  · intro g v hv
    let c (i : Fin n) : ℝ := #(v i true ∪ v i false)ᶜ
    refine (fidelity_cube_exp (C := r + t * (Fintype.card κ : ℝ) + ∑ i, c i)
      ht hU hD (loss ∘ g) hd ?_ hK hη hη').trans_eq ?_
    · intro s z hz
      have hc := hg (g s) (g (opposite s z))
      simp only [hv] at hc
      rw [add_assoc]
      exact hc.trans (add_le_add le_rfl (common_agree v s z hz))
    rw [← Real.exp_sum, ← mul_sum, mul_add, mul_assoc _ A]
    unfold A c
    rw [← exp_add]
    congr 3
    ring
  unfold A
  ring

end Refresh

end PatternLoss
