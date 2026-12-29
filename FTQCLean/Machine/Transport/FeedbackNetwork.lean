/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Feedback
import FTQCLean.Machine.Transport.WirePrice

/-!
# Network weights with adaptive stopping

For each fixed history pay for the realized CZ gates and multiply the
weights of all surviving links. After compensating for that gate cost
the mean is at most one, even if the controller gets real-time flags of
the complete dephasings. There is no factor for the number of branches.
-/

open Finset Real AtomArray.Transport.MaskedLayer

namespace AtomArray.Transport.PhaseNoise.Feedback

variable {A Ω : Type} [Fintype A] [DecidableEq A] {params : Params}
  {κ : SiteLaw A} {ν : Conf A → PhaseNoise A} {c : Conf A} {prog : Feedback A Ω}
  {K : κ.Split ν params} {T₂ : ℝ} {α β : Point → ℝ} {u : ℕ} {H : ℕ → ℕ} {g : Link → ℝ}
  {w : A → Point → ℝ} {b : A → ℝ}

local notation "Layers" => List (MaskedLayer A)

/-- Sum of the charges at the contact positions along a schedule. -/
noncomputable def pathCost (params : Params) (α β : Point → ℝ) (c : Conf A) :
    List (Op A) → ℝ
  | [] => 0
  | o :: σ => endpointCost α β c o + pathCost params α β ((Machine params A).next c o) σ

private noncomputable def value (params : Params) (g : Link → ℝ) (α β : Point → ℝ)
    (w : A → Point → ℝ)
    (c : Conf A) (x : A → F2) (L : Layers) (r : List F2)
    (σ : List (Op A)) (R : Layers) (s : List F2) : ℝ :=
  exp (-pathCost params α β c σ) * liveProduct params g w c σ R * recordMass (L ++ R) x (r ++ s)

private theorem value_cons (K : κ.Split ν params) (hg : SitePrice params u H T₂ α β g)
    (w : A → Point → ℝ) (c : Conf A) (x : A → F2) (L : Layers) (r : List F2)
    (o : Op A) (j : A → F2) (a : List F2) (σ : List (Op A)) (R : Layers) (s : List F2) :
    value params g α β w c x L r (o :: σ) (K.layer c o j :: R) (a ++ s) =
      exp (-(endpointCost α β c o)) * ((contacts c.pos o).map g).prod *
        (∏ i ∈ coupled o, w i (c.pos i)) *
        value params g α β (advanceWeight g c o j w) ((Machine params A).next c o) x
          (L ++ [K.layer c o j]) (r ++ a) σ R s := by
  simp only [value, pathCost, neg_add,
    exp_add, K.liveProduct_cons g hg.self, List.append_assoc, List.singleton_append]
  ring

private theorem continuation (hl : Legal K u H c prog)
    (hk : κ.OnMovers T₂) (hH : ∀ i j, H i + H j ≤ H (i + j))
    (hg : SitePrice params u H T₂ α β g) (h : Pending u H T₂ c w b)
    (x : A → F2) (L : Layers) (r : List F2) :
    collect K c prog (fun _ => value params g α β w c x L r) ≤
      (∏ i, (1 + b i)) * recordMass L x r := by
  induction hl generalizing w b L r with
  | stop =>
    simp only [collect, value, pathCost,
      neg_zero, exp_zero, one_mul, liveProduct_nil, List.append_nil]
    exact mul_le_mul_of_nonneg_right
      (prod_le_prod₀ (fun _ _ => h.nonneg ..) (fun i _ => h.close i)) (recordMass_nonneg ..)
  | @act c o next hv hm _ ih =>
    let z := endpointCost α β c o
    let p := exp (-z) * ((contacts c.pos o).map g).prod * ∏ i ∈ coupled o, w i (c.pos i)
    let b' (j : A → F2) (i : A) := advanceBudget params T₂ β c o b i (j i)
    let U (j : A → F2) := ∏ i, (1 + b' j i)
    have hp : 0 ≤ p := mul_nonneg (mul_nonneg (exp_pos _).le (hg.contact_nonneg ..))
      (prod_nonneg fun _ _ => h.nonneg ..)
    have he : p * (∑ j, κ.masks c o j * U j) ≤ ∏ i, (1 + b i) := by
      unfold p
      rw [mul_assoc (exp _) _ (∏ _i ∈ coupled o, _), mul_assoc (exp _), exp_neg,
        inv_mul_le_iff₀ (exp_pos _)]
      exact hg.step hk hv h
    rw [collect]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right he (recordMass_nonneg L x r))
    rw [mul_sum, sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [mul_left_comm p, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (κ.masks_nonneg ..)
    rw [← recordMass_snoc L (K.layer c o j) x r, mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [mul_assoc p]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih j a (h.advance hH hg hm j)
      (L ++ [K.layer c o j]) (r ++ List.ofFn a)) hp)
    erw [← collect_mul]
    exact collect_le _ _ _ _ _ fun _ σ R s _ =>
      (value_cons K hg w c x L r o j (List.ofFn a) σ R s).le

/-- **Adaptive network product.** Charge a realized history for its own
gate count. Both contacts and future trajectories can be changed in
response to earlier measurement outcomes and dephasing flags. -/
theorem site_product (hl : Legal K u H c prog)
    (hk : κ.OnMovers T₂) (hH : ∀ i j, H i + H j ≤ H (i + j))
    (hg : SitePrice params u H T₂ α β g) (x : A → F2) :
    collect K c prog (fun _ σ R s => exp (-pathCost params α β c σ) *
      ((wireNetwork params c σ R).map g).prod * recordMass R x s) ≤ 1 := by
  have h : Pending u H T₂ c (fun _ _ => 1) (fun _ => 0) :=
    ⟨fun _ _ => zero_le_one, fun _ => le_rfl, by intros; simp⟩
  refine le_trans ?_ ((continuation hl hk hH hg h x [] []).trans_eq (by simp))
  exact collect_le _ _ _ _ _ fun _ _ _ _ _ => by simp [value, liveProduct_one]

/-- Log cost of the actual gates on this branch. -/
noncomputable def gatePrice (α β : ℝ) (σ : List (Op A)) : ℝ :=
  (σ.map czCount).sum * (α + 2 * log (1 + β))

private theorem uniform_cost {σ : List (Op A)} {tr : Trace (Machine params A)}
    (hr : Schedule.run (Machine params A) c σ = some tr) (a b : ℝ) :
    pathCost params (fun _ => a / 2) (fun _ => b) c σ = gatePrice a b σ := by
  induction σ generalizing c tr with
  | nil => simp [pathCost, gatePrice]
  | cons o σ ih =>
    obtain ⟨hv, tr', hr', _⟩ := Schedule.run_cons_eq_some hr
    rw [pathCost, ih hr', endpointCost, sum_const, nsmul_eq_mul, card_coupled hv]
    simp only [gatePrice, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring

/-- Constant pricing depends only on the realized gate count. -/
theorem network_product {a b : ℝ} (hl : Legal K u H c prog)
    (hk : κ.OnMovers T₂) (hH : ∀ i j, H i + H j ≤ H (i + j))
    (hg : LinkPrice params u H T₂ a b g) (x : A → F2) :
    collect K c prog (fun _ σ R s => exp (-gatePrice a b σ) *
      ((wireNetwork params c σ R).map g).prod * recordMass R x s) ≤ 1 := by
  refine le_trans (collect_le K c prog _ _ ?_) (site_product hl hk hH hg x)
  intro ω σ R s hpath
  obtain ⟨tr, hr⟩ := hpath.run hl
  rw [uniform_cost hr a b]

end AtomArray.Transport.PhaseNoise.Feedback
