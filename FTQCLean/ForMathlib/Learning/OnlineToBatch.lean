/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.SampleCompression

/-!
# Online-to-batch conversion

An online learner sees examples `z₀, z₁, …` one at a time. In round `t` it commits to a
hypothesis `wₜ` that depends only on `z₀, …, z_{t-1}` (*causality*), then suffers the loss
`ℓ(wₜ, zₜ)`. Its regret against a comparator `u` is `∑ₜ ℓ(wₜ, zₜ) - ∑ₜ ℓ(u, zₜ)`.

**Theorem** (`OnlineToBatch.expected_risk_le`; Cesa-Bianchi, Conconi and Gentile 2004). Suppose
the stream is i.i.d. from `r` and the regret against `u` is at most `Reg` on every sequence.
Then the hypotheses produced have average expected risk
`E[(1/T) ∑ₜ R(wₜ)] ≤ R(u) + Reg / T`.
So every online algorithm with sublinear regret (Hedge, online gradient descent, …) is a
statistical learner. For a convex loss, the average iterate `w̄` satisfies the same bound by
Jensen's inequality.

**Proof.** Since `wₜ` does not depend on `zₜ`, integrating out the `t`-th coordinate
(`OnlineToBatch.expect_fresh`, based on `SampleCompression.sum_iid_restrict`) gives
`E[ℓ(wₜ, zₜ)] = E[R(wₜ)]`, and also `E[ℓ(u, zₜ)] = R(u)`. Take expectations of the regret
bound.

## References

* N. Cesa-Bianchi, A. Conconi and C. Gentile, *On the generalization ability of on-line learning
  algorithms*, IEEE Trans. Inform. Theory 50 (2004).
* S. Shalev-Shwartz, *Online learning and online convex optimization*, Found. Trends Mach.
  Learn. 4 (2012), §5.
-/

open Finset DiscreteEntropy

namespace OnlineToBatch

variable {α : Type*} [Fintype α] {r : α → ℝ} {T : ℕ}

/-- **Fresh examples average out**: if `F x` does not depend on the `t`-th coordinate of `x`, then
`E[F(x)(xₜ)] = E[∑ₐ r(a) F(x)(a)]`. -/
theorem expect_fresh [Nonempty α] (hr1 : ∑ a, r a = 1) (t : Fin T)
    (F : (Fin T → α) → α → ℝ) (hF : ∀ x y : Fin T → α, (∀ j, j ≠ t → x j = y j) → F x = F y) :
    ∑ x : Fin T → α, iid r x * F x (x t) = ∑ x : Fin T → α, iid r x * ∑ a, r a * F x a := by
  classical
  set p : Fin T → Prop := fun j => j ≠ t
  set ext : ({j // p j} → α) → Fin T → α := fun y j =>
    if h : p j then y ⟨j, h⟩ else Classical.arbitrary α
  have hext : ∀ x : Fin T → α, F (ext fun j => x j) = F x := by
    intro x
    refine hF _ _ fun j hj => ?_
    simp [ext, p, hj]
  set B : ({j // p j} → α) → α → ℝ := fun y a => F (ext y) a
  have h := SampleCompression.sum_iid_restrict hr1 p (fun _ => 1) B
  simp only [one_mul] at h
  have hsingle : ∀ G : Fin T → ℝ, ∏ j : {j : Fin T // ¬p j}, G j = G t := fun G =>
    (Fintype.prod_eq_single ⟨t, by simp [p]⟩ fun j hj =>
      absurd (Subtype.ext (not_not.1 j.property)) hj).trans rfl
  simp only [B, hext] at h
  calc ∑ x : Fin T → α, iid r x * F x (x t)
      = ∑ x : Fin T → α, iid r x * ∏ j : {j // ¬p j}, F x (x j) :=
        sum_congr rfl fun x _ => by rw [hsingle (fun j => F x (x j))]
    _ = ∑ x : Fin T → α, iid r x * ∏ _j : {j // ¬p j}, ∑ a, r a * F x a := h
    _ = _ := sum_congr rfl fun x _ => by rw [hsingle (fun _ => ∑ a, r a * F x a)]

/-- The expected loss of a fixed hypothesis in any round is its risk. -/
theorem expect_fixed (hr1 : ∑ a, r a = 1) (t : Fin T) (G : α → ℝ) :
    ∑ x : Fin T → α, iid r x * G (x t) = ∑ a, r a * G a :=
  sum_iid_mul_one hr1 t G

/-- **Online-to-batch conversion**: a causal online learner whose regret against `u` is at most
`Reg` on every sequence has `E[∑ₜ R(wₜ)] ≤ T R(u) + Reg` on an i.i.d. stream. -/
theorem expected_risk_le [Nonempty α] (hr0 : ∀ a, 0 ≤ r a) (hr1 : ∑ a, r a = 1) {W : Type*}
    (ℓ : W → α → ℝ) (w : (Fin T → α) → Fin T → W)
    (hcausal : ∀ x y : Fin T → α, ∀ t : Fin T, (∀ j : Fin T, j < t → x j = y j) →
      w x t = w y t)
    (u : W) {Reg : ℝ}
    (hreg : ∀ x : Fin T → α, ∑ t, ℓ (w x t) (x t) - ∑ t, ℓ u (x t) ≤ Reg) :
    ∑ x : Fin T → α, iid r x * ∑ t, ∑ a, r a * ℓ (w x t) a ≤
      T * ∑ a, r a * ℓ u a + Reg := by
  -- `E[ℓ(wₜ, zₜ)] = E[R(wₜ)]`
  have h1 : ∀ t : Fin T, ∑ x : Fin T → α, iid r x * ℓ (w x t) (x t) =
      ∑ x : Fin T → α, iid r x * ∑ a, r a * ℓ (w x t) a := fun t =>
    expect_fresh hr1 t (fun x a => ℓ (w x t) a) fun x y hxy => by
      rw [hcausal x y t fun j hj => hxy j (ne_of_lt hj)]
  calc ∑ x : Fin T → α, iid r x * ∑ t, ∑ a, r a * ℓ (w x t) a
      = ∑ t, ∑ x : Fin T → α, iid r x * ∑ a, r a * ℓ (w x t) a := by
        simp only [mul_sum]
        exact sum_comm
    _ = ∑ t, ∑ x : Fin T → α, iid r x * ℓ (w x t) (x t) :=
        sum_congr rfl fun t _ => (h1 t).symm
    _ = ∑ x : Fin T → α, iid r x * ∑ t, ℓ (w x t) (x t) := by
        simp only [mul_sum]
        exact sum_comm
    _ ≤ ∑ x : Fin T → α, iid r x * (∑ t, ℓ u (x t) + Reg) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by linarith [hreg x])
          (iid_nonneg hr0 x)
    _ = T * ∑ a, r a * ℓ u a + Reg := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, sum_iid hr1, one_mul, mul_sum]
        rw [sum_comm]
        simp only [← mul_sum, expect_fixed hr1, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul]

end OnlineToBatch
