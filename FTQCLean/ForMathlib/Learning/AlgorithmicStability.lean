/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Uniform stability implies generalisation

Let `p` be a distribution on a finite example space `Z`, and let `S = (S₁, …, Sₙ)` be an i.i.d.
sample from `p`. A learning algorithm `A` maps samples to hypotheses, and `ℓ h z` is the loss of
`h` on `z`. Write `R(h) = 𝔼_z ℓ(h, z)` for the risk and `R̂_S(h) = (1/n) ∑ᵢ ℓ(h, Sᵢ)` for the
empirical risk. `A` is **uniformly `β`-stable** if replacing one example of the sample changes
the loss at any point by at most `β`.

* `AlgorithmicStability.exchange`: the **replace-one exchange identity**
  `𝔼_{S, z} ℓ(A(S^{i←z}), z) = 𝔼_S ℓ(A(S), Sᵢ)`.
* `AlgorithmicStability.generalization`: for a uniformly `β`-stable algorithm,
  `𝔼_S [R(A(S)) - R̂_S(A(S))] ≤ β` (Bousquet–Elisseeff).

## References

* O. Bousquet, A. Elisseeff, *Stability and generalization*, JMLR 2 (2002).
* S. Shalev-Shwartz, S. Ben-David, *Understanding Machine Learning*, §13.2.
-/

open Finset

namespace AlgorithmicStability

variable {Z H : Type*} [Fintype Z] {n : ℕ}

/-- The product probability of a sample. -/
def P (p : Z → ℝ) (S : Fin n → Z) : ℝ := ∏ j, p (S j)

/-- The risk. -/
def risk (p : Z → ℝ) (ℓ : H → Z → ℝ) (h : H) : ℝ := ∑ z, p z * ℓ h z

/-- The empirical risk. -/
noncomputable def emp (ℓ : H → Z → ℝ) (S : Fin n → Z) (h : H) : ℝ := (∑ i, ℓ h (S i)) / n

/-- Uniform `β`-stability (one-sided form). -/
def Stable (A : (Fin n → Z) → H) (ℓ : H → Z → ℝ) (β : ℝ) : Prop :=
  ∀ S i z' z, ℓ (A S) z - ℓ (A (Function.update S i z')) z ≤ β

lemma sum_P {p : Z → ℝ} (hp1 : ∑ z, p z = 1) : ∑ S : Fin n → Z, P p S = 1 := by
  unfold P
  rw [← Fintype.prod_sum (fun _ z => p z)]
  simp [hp1]

omit [Fintype Z] in
lemma P_update_mul (p : Z → ℝ) (S : Fin n → Z) (i : Fin n) (z : Z) :
    P p (Function.update S i z) * p (S i) = P p S * p z := by
  unfold P
  have h1 : ∏ j, p (Function.update S i z j) = p z * ∏ j ∈ univ.erase i, p (S j) := by
    rw [← mul_prod_erase univ _ (mem_univ i), Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [h1, ← mul_prod_erase univ (fun j => p (S j)) (mem_univ i)]
  ring

/-- **Replace-one exchange.** -/
theorem exchange (p : Z → ℝ) (g : (Fin n → Z) → Z → ℝ) (i : Fin n) :
    ∑ S, ∑ z, P p S * p z * g (Function.update S i z) z = ∑ S, ∑ z, P p S * p z * g S (S i) := by
  -- the involution `(S, z) ↦ (S^{i←z}, Sᵢ)`
  let φ : (Fin n → Z) × Z → (Fin n → Z) × Z := fun x => (Function.update x.1 i x.2, x.1 i)
  have hφ : Function.Involutive φ := fun x => by
    obtain ⟨S, z⟩ := x
    simp only [φ, Function.update_self, Function.update_idem, Function.update_eq_self]
  let e := hφ.toPerm φ
  rw [← Fintype.sum_prod_type' (fun S z => P p S * p z * g (Function.update S i z) z),
    ← Fintype.sum_prod_type' (fun S z => P p S * p z * g S (S i))]
  rw [← Equiv.sum_comp e]
  refine Fintype.sum_congr _ _ fun x => ?_
  obtain ⟨S, z⟩ := x
  simp only [e, Function.Involutive.coe_toPerm, φ, Function.update_idem, Function.update_eq_self]
  rw [P_update_mul]

/-- **Bousquet–Elisseeff.** A uniformly `β`-stable algorithm has expected generalisation gap at
most `β`. -/
theorem generalization {p : Z → ℝ} (hp0 : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1) (hn : 0 < n)
    {A : (Fin n → Z) → H} {ℓ : H → Z → ℝ} {β : ℝ} (hA : Stable A ℓ β) :
    ∑ S, P p S * (risk p ℓ (A S) - emp ℓ S (A S)) ≤ β := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hP0 : ∀ S : Fin n → Z, 0 ≤ P p S := fun S => prod_nonneg fun j _ => hp0 _
  -- the empirical term, via the exchange identity
  have hemp : (∑ S, P p S * emp ℓ S (A S)) * n =
      ∑ i, ∑ S, ∑ z, P p S * p z * ℓ (A (Function.update S i z)) z := by
    simp_rw [exchange p (fun S z => ℓ (A S) z)]
    have h1 : ∀ (i : Fin n) (S : Fin n → Z),
        ∑ z, P p S * p z * ℓ (A S) (S i) = P p S * ℓ (A S) (S i) := fun i S => by
      rw [← sum_mul, ← mul_sum, hp1, mul_one]
    simp_rw [h1]
    rw [sum_comm, sum_mul]
    refine sum_congr rfl fun S _ => ?_
    unfold emp
    rw [mul_assoc, div_mul_cancel₀ _ hn'.ne', mul_sum]
  have hrisk : (∑ S, P p S * risk p ℓ (A S)) * n =
      ∑ _i : Fin n, ∑ S, ∑ z, P p S * p z * ℓ (A S) z := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    congr 1
    refine sum_congr rfl fun S _ => ?_
    unfold risk
    rw [mul_sum]
    exact sum_congr rfl fun z _ => by ring
  have hbound : ∀ i : Fin n, ∑ S, ∑ z, P p S * p z * ℓ (A S) z -
      ∑ S, ∑ z, P p S * p z * ℓ (A (Function.update S i z)) z ≤ β := by
    intro i
    rw [← sum_sub_distrib]
    calc ∑ S, (∑ z, P p S * p z * ℓ (A S) z -
          ∑ z, P p S * p z * ℓ (A (Function.update S i z)) z)
        = ∑ S, ∑ z, P p S * p z * (ℓ (A S) z - ℓ (A (Function.update S i z)) z) := by
          refine sum_congr rfl fun S _ => ?_
          rw [← sum_sub_distrib]
          exact sum_congr rfl fun z _ => by ring
      _ ≤ ∑ S, ∑ z, P p S * p z * β :=
          sum_le_sum fun S _ => sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left (hA S i z z) (mul_nonneg (hP0 S) (hp0 z))
      _ = β := by
          simp_rw [← sum_mul, ← mul_sum, hp1, mul_one, sum_P hp1, one_mul]
  have key : (∑ S, P p S * (risk p ℓ (A S) - emp ℓ S (A S))) * n ≤ β * n := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib, sub_mul, hrisk, hemp, ← sum_sub_distrib]
    calc _ ≤ ∑ _i : Fin n, β := sum_le_sum fun i _ => hbound i
      _ = β * n := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  exact le_of_mul_le_mul_right key hn'

end AlgorithmicStability
