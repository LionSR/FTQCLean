/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Dephasing.MaskChannel
import FTQCLean.Machine.Transport.Network.WireBudget

/-!
# What single-atom visibilities alone can buy

For mean traffic one can add the budgets of unfinished wires.
This uses only the marginal survival probability measured on that
atom. Simultaneous failures can be arbitrarily correlated.
-/

open Finset Real

namespace AtomArray.Transport.PhaseNoise

variable {A : Type} [Fintype A] [DecidableEq A] {μ : (A → F2) → ℝ}

namespace JointLaw

private theorem intact_le_one (hn : ∀ j, 0 ≤ μ j) (ht : ∑ j, μ j = 1) (S : Finset A) :
    intactMass μ S ≤ 1 := by
  unfold intactMass
  rw [← ht]
  exact sum_le_sum fun j _ => by split <;> first | exact le_rfl | exact hn j

/-- No dependence restriction at all. The all-ones cap is automatic.
The marginal converse uses the actual probabilities instead of this cap. -/
noncomputable def unrestricted (μ : Conf A → Op A → (A → F2) → ℝ)
    (hn : ∀ c o j, 0 ≤ μ c o j) (ht : ∀ c o, ∑ j, μ c o j = 1) : JointLaw A :=
  ofMasks ⟨fun _ _ _ => 1, fun _ _ _ => zero_le_one, fun _ _ _ => le_rfl⟩ μ hn ht
    fun c o S => by simpa using intact_le_one (hn c o) (ht c o) S

/-- Actual single-site visibilities even when the product caps are loose. -/
noncomputable def marginal (κ : JointLaw A) : SiteLaw A where
  keep c o i := intactMass (κ.masks c o) {i}
  nonneg c o i := sum_nonneg fun j _ => by split <;> first | exact κ.masks_nonneg .. | exact le_rfl
  le_one c o i := intact_le_one (κ.masks_nonneg c o) (κ.masks_total c o) _

theorem marginal_le (κ : JointLaw A) (c : Conf A) (o : Op A) (i : A) :
    κ.marginal.keep c o i ≤ κ.keep c o i := by
  simpa [marginal] using κ.survival c o {i}

end JointLaw

variable {params : Params} {c : Conf A} {o : Op A} {κ : JointLaw A}
  {u : ℕ} {H : ℕ → ℕ} {T₂ : ℝ} {β : Point → ℝ} {w : A → Point → ℝ} {b : A → ℝ}

/-- **Additive contraction.** Pay for closes and surviving excess on
each wire. The only average used is the chance of an open site. -/
theorem Pending.sum_bound (h : Pending u H T₂ c w b)
    (hk : κ.marginal.OnMovers T₂) (hb : ∀ p, 0 ≤ β p) (params : Params) (o : Op A) :
    (∑ i ∈ coupled o, (w i (c.pos i) - 1)) +
        ∑ j, κ.masks c o j * ∑ i, advanceBudget params T₂ β c o b i (j i) ≤
      (∑ i ∈ coupled o, β (c.pos i)) + ∑ i, b i := by
  simp_rw [Finset.mul_sum]
  rw [sum_comm (s := univ) (t := univ), ← univ_inter (coupled o),
    ← filter_mem_eq_inter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have he (x : ℝ) : (∑ j, κ.masks c o j * (if j i = 0 then x else 0)) =
      κ.marginal.keep c o i * x := by
    simp only [JointLaw.marginal, intactMass, sum_mul, mem_singleton, forall_eq]
    exact sum_congr rfl fun j _ => by split <;> simp
  unfold advanceBudget
  rw [he]
  by_cases hi : i ∈ coupled o
  · rw [ite_eq_left hi, ite_eq_left hi, ite_eq_left hi]
    linarith only [h.close i,
      mul_le_of_le_one_left (hb (c.pos i)) (κ.marginal.le_one c o i)]
  rw [ite_eq_right hi, ite_eq_right hi, ite_eq_right hi, zero_add, zero_add,
    mul_left_comm]
  have hq := hk.keep_le_travel params c o i
  rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)] at hq
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hq (h.budget i)

end AtomArray.Transport.PhaseNoise
