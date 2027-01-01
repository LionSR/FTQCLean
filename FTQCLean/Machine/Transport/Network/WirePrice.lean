/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Network.WireBudget
import FTQCLean.Machine.Transport.Pricing.SiteBudget

/-!
# One-step bound for a controller observing the masks

Closing wires at a contact pays their pending weights. The new excess is
charged only on the corresponding outgoing endpoints. The mask average
of the product of remaining budgets contracts on every other atom.
-/

open Finset Real

namespace AtomArray.Transport.PhaseNoise

variable {A : Type} [Fintype A] [DecidableEq A] {params : Params}
  {c : Conf A} {o : Op A} {κ : JointLaw A} {T₂ : ℝ} {α β : Point → ℝ}
  {u : ℕ} {H : ℕ → ℕ} {g : Link → ℝ} {w : A → Point → ℝ} {b : A → ℝ}

private theorem Pending.site (h : Pending u H T₂ c w b)
    (hk : κ.OnMovers T₂) (hb : ∀ p, 0 ≤ β p) (params : Params) (o : Op A) (i : A) :
    let a := κ.keep c o i
    let v := 1 + a * advanceBudget params T₂ β c o b i 0
    0 ≤ v ∧ (if i ∈ coupled o then w i (c.pos i) else 1) * v ≤
      (if i ∈ coupled o then 1 + β (c.pos i) else 1) * (1 + b i) := by
  intro a v
  have ha : 0 ≤ a := κ.nonneg ..
  have ha' : a ≤ 1 := κ.le_one ..
  have hi := h.budget i
  have hβ := hb (c.pos i)
  by_cases hc : i ∈ coupled o
  · have he : v = 1 + a * β (c.pos i) := by simp [v, advanceBudget, hc]
    rw [he, ite_eq_left hc, ite_eq_left hc, mul_comm (w _ _)]
    exact ⟨by positivity, mul_le_mul (by nlinarith) (h.close i)
      (h.nonneg i _) (by positivity)⟩
  let t := travel params c o i / T₂
  have he : v = 1 + (a * exp t) * b i := by simp [v, advanceBudget, hc, t]; ring
  have he' : a * exp t ≤ 1 := by
    have he'' : a ≤ exp (-t) := hk.keep_le_travel params c o i
    rwa [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)] at he''
  rw [he, ite_eq_right hc, ite_eq_right hc, one_mul, one_mul]
  exact ⟨by positivity, add_le_add_right (mul_le_of_le_one_left hi he') _⟩

theorem Pending.average (h : Pending u H T₂ c w b) (hk : κ.OnMovers T₂) (hb : ∀ p, 0 ≤ β p)
    (params : Params) (o : Op A) :
    (∏ i ∈ coupled o, w i (c.pos i)) *
      (∑ j, κ.masks c o j * ∏ i, (1 + advanceBudget params T₂ β c o b i (j i))) ≤
        (∏ i ∈ coupled o, (1 + β (c.pos i))) * ∏ i, (1 + b i) := by
  let f := fun i => advanceBudget params T₂ β c o b i 0
  have hf (i) : 0 ≤ f i := by
    simp only [f, advanceBudget, ↓reduceIte]
    split
    · exact hb _
    exact mul_nonneg (h.budget i) (exp_pos _).le
  have ht (i : A) (j : F2) :
      advanceBudget params T₂ β c o b i j = if j = 0 then f i else 0 := by
    by_cases hj : j = 0 <;> simp [f, advanceBudget, hj]
  simp_rw [ht]
  refine (mul_le_mul_of_nonneg_left
    ((κ.survival c o).product (fun _ => zero_le_one) hf)
    (prod_nonneg fun _ _ => h.nonneg ..)).trans ?_
  rw [← univ_inter (coupled o),
    ← filter_mem_eq_inter, prod_filter, prod_filter, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun i _ => mul_nonneg ?_ (h.site (κ := κ) hk hb params o i).1)
    (fun i _ => (h.site (κ := κ) hk hb params o i).2)
  split
  · exact h.nonneg ..
  exact zero_le_one

omit [Fintype A] [DecidableEq A] in
theorem SitePrice.contact_nonneg (h : SitePrice params u H T₂ α β g)
    (c : Conf A) (o : Op A) : 0 ≤ ((contacts c.pos o).map g).prod := by
  apply List.prod_nonneg
  intro z hz
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hz
  exact h.nonneg _

/-- Charge the site of a contact for its gate and its next wire. -/
noncomputable def endpointCost (α β : Point → ℝ) (c : Conf A) (o : Op A) : ℝ :=
  ∑ i ∈ coupled o, (α (c.pos i) + log (1 + β (c.pos i)))

/-- The two endpoints need not face the same continuation cost. -/
theorem SitePrice.step (hg : SitePrice params u H T₂ α β g) (hk : κ.OnMovers T₂)
    (hv : (Machine params A).valid c o = true) (h : Pending u H T₂ c w b) :
    ((contacts c.pos o).map g).prod * (∏ i ∈ coupled o, w i (c.pos i)) *
      (∑ j, κ.masks c o j * ∏ i, (1 + advanceBudget params T₂ β c o b i (j i))) ≤
        exp (endpointCost α β c o) * ∏ i, (1 + b i) := by
  have hh : ((contacts c.pos o).map g).prod ≤ exp (∑ i ∈ coupled o, α (c.pos i)) := by
    rw [← charge_contacts hv α, exp_list_sum, List.map_map]
    exact List.prod_map_le_prod_map₀ (s := contacts c.pos o) g _
      (fun e _ => hg.nonneg e) (fun e he => hg.contact e (contacts_length hv he))
  have he : exp (∑ i ∈ coupled o, log (1 + β (c.pos i))) =
      ∏ i ∈ coupled o, (1 + β (c.pos i)) := by
    rw [exp_sum]
    exact prod_congr rfl fun i _ => exp_log (add_pos_of_pos_of_nonneg zero_lt_one (hg.budget _))
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left
    (h.average (κ := κ) hk hg.budget params o) (hg.contact_nonneg c o)).trans ?_
  rw [← mul_assoc, endpointCost, sum_add_distrib, exp_add, he]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh
    (prod_nonneg fun _ _ => add_nonneg zero_le_one (hg.budget _)))
    (prod_nonneg fun i _ => add_nonneg zero_le_one (h.budget i))

end AtomArray.Transport.PhaseNoise
