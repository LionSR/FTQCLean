/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.WireBudget

/-!
# One-step bound for a controller observing the masks

Closing wires at a contact pays their pending weights. The new excess is
charged only on the corresponding outgoing endpoints. The mask average
of the product of remaining budgets contracts on every other atom.
-/

open Finset Real

namespace AtomArray.Transport.PhaseNoise

variable {A : Type} [Fintype A] [DecidableEq A] {params : Params}
  {c : Conf A} {o : Op A} {κ : SiteLaw A} {T₂ α β : ℝ}
  {u : ℕ} {H : ℕ → ℕ} {g : Link → ℝ} {w : A → Point → ℝ} {b : A → ℝ}

private theorem Pending.site (h : Pending u H T₂ c w b)
    (hk : κ.OnMovers T₂) (hb : 0 ≤ β) (params : Params) (o : Op A) (i : A) :
    let a := κ.keep c o i
    let v := a * (1 + advanceBudget params T₂ β c o b i 0) +
      (1 - a) * (1 + advanceBudget params T₂ β c o b i 1)
    0 ≤ v ∧ (if i ∈ coupled o then w i (c.pos i) else 1) * v ≤
      (if i ∈ coupled o then 1 + β else 1) * (1 + b i) := by
  intro a v
  have ha : 0 ≤ a := κ.nonneg ..
  have ha' : a ≤ 1 := κ.le_one ..
  have hi := h.budget i
  by_cases hc : i ∈ coupled o
  · have he : v = 1 + a * β := by simp [v, advanceBudget, hc]; ring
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

theorem Pending.average (h : Pending u H T₂ c w b) (hk : κ.OnMovers T₂) (hb : 0 ≤ β)
    (params : Params) (o : Op A) :
    (∏ i ∈ coupled o, w i (c.pos i)) *
      (∑ j, κ.masks c o j * ∏ i, (1 + advanceBudget params T₂ β c o b i (j i))) ≤
        (1 + β) ^ (coupled o).card * ∏ i, (1 + b i) := by
  rw [SiteLaw.masks, visibility_prod (κ.keep c o) (fun i j =>
    1 + advanceBudget params T₂ β c o b i j), ← prod_const, ← univ_inter (coupled o),
    ← filter_mem_eq_inter, prod_filter, prod_filter, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun i _ => mul_nonneg ?_ (h.site hk hb params o i).1)
    (fun i _ => (h.site hk hb params o i).2)
  split
  · exact h.nonneg ..
  exact zero_le_one

omit [Fintype A] [DecidableEq A] in
theorem LinkPrice.contact_nonneg (h : LinkPrice params u H T₂ α β g)
    (c : Conf A) (o : Op A) : 0 ≤ ((contacts c.pos o).map g).prod := by
  apply List.prod_nonneg
  intro z hz
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hz
  exact h.nonneg _

/-- The only charge is one contact and two new endpoint budgets per CZ. -/
theorem LinkPrice.step (hg : LinkPrice params u H T₂ α β g) (hk : κ.OnMovers T₂)
    (hv : (Machine params A).valid c o = true) (h : Pending u H T₂ c w b) :
    ((contacts c.pos o).map g).prod * (∏ i ∈ coupled o, w i (c.pos i)) *
      (∑ j, κ.masks c o j * ∏ i, (1 + advanceBudget params T₂ β c o b i (j i))) ≤
        exp (czCount o * (α + 2 * log (1 + β))) * ∏ i, (1 + b i) := by
  have hh : ((contacts c.pos o).map g).prod ≤ exp α ^ (contacts c.pos o).length := by
    simpa [List.map_const] using List.prod_map_le_prod_map₀ (s := contacts c.pos o) g
      (fun _ => exp α) (fun e _ => hg.nonneg e) (fun e he => hg.contact e (contacts_length hv he))
  have hc : (contacts c.pos o).length = czCount o := by
    cases o <;> simp [contacts, pulseLinks, czCount]
  have hb := hg.budget
  rw [hc] at hh
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (h.average hk hb params o) (hg.contact_nonneg c o)).trans ?_
  have hrate : (czCount o : ℝ) * (α + 2 * log (1 + β)) =
      czCount o * α + ((2 * czCount o : ℕ) : ℝ) * log (1 + β) := by push_cast; ring
  rw [card_coupled hv, ← mul_assoc, hrate, exp_add, exp_natCast_mul,
    exp_natCast_mul, exp_log (by positivity)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by positivity))
    (prod_nonneg fun i _ => add_nonneg zero_le_one (h.budget i))

end AtomArray.Transport.PhaseNoise
