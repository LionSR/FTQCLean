/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Feedback
import FTQCLean.Machine.Transport.LaunchLog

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

private noncomputable def value (q : PredictablePrice params u H T₂)
    (ξ : List Point) (w : A → Point → ℝ)
    (c : Conf A) (x : A → F2) (L : Layers) (r : List F2)
    (σ : List (Op A)) (R : Layers) (s : List F2) : ℝ :=
  let X := ξ ++ launchLog params c σ
  exp (-pathCost params (q.α X) (q.β X) c σ) * liveProduct params (q.g X) w c σ R *
    recordMass (L ++ R) x (r ++ s)

private theorem value_cons {o : Op A} (K : κ.Split ν params)
    (q : PredictablePrice params u H T₂) (ξ : List Point)
    (w : A → Point → ℝ) (x : A → F2) (L : Layers) (r : List F2)
    (hv : (Machine params A).valid c o = true) (j : A → F2)
    (a : List F2) (σ : List (Op A)) (R : Layers) (s : List F2) :
    let X := ξ ++ launchSites c o
    value q ξ w c x L r (o :: σ) (K.layer c o j :: R) (a ++ s) =
      exp (-(endpointCost (q.α X) (q.β X) c o)) * ((contacts c.pos o).map (q.g X)).prod *
        (∏ i ∈ coupled o, w i (c.pos i)) *
        value q X (advanceWeight (q.g X) c o j w) ((Machine params A).next c o) x
          (L ++ [K.layer c o j]) (r ++ a) σ R s := by
  intro X
  let Y := launchLog params ((Machine params A).next c o) σ
  have hs (i : A) (hi : i ∈ coupled o) : c.pos i ∈ X :=
    List.mem_append_right _ (mem_launchSites hi)
  have he : endpointCost (q.α (X ++ Y)) (q.β (X ++ Y)) c o =
      endpointCost (q.α X) (q.β X) c o := by
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨ha, hb, _⟩ := q.stable X Y _ (hs i hi)
    rw [ha, hb]
  have hm : (contacts c.pos o).map (q.g (X ++ Y)) = (contacts c.pos o).map (q.g X) :=
    List.map_congr_left fun e h => (q.stable X Y _ (List.mem_append_right _
      (contact_launch hv h))).2.2 e.2
  have hw : advanceWeight (q.g (X ++ Y)) c o j w = advanceWeight (q.g X) c o j w := by
    funext i p
    by_cases hi : i ∈ coupled o
    · simp only [advanceWeight, hi, ↓reduceIte, (q.stable X Y _ (hs i hi)).2.2 p]
    simp only [advanceWeight, hi, ↓reduceIte]
  dsimp only [value]
  rw [launchLog, ← List.append_assoc, pathCost, K.liveProduct_cons _ (q.price (X ++ Y)).self]
  rw [he, hm, hw]
  simp only [neg_add, exp_add, List.append_assoc, List.singleton_append, X, Y]
  ring

private theorem continuation (hl : Legal K u H c prog)
    (hk : κ.OnMovers T₂) (hH : ∀ i j, H i + H j ≤ H (i + j))
    (q : PredictablePrice params u H T₂) (h : Pending u H T₂ c w b)
    (ξ : List Point) (x : A → F2) (L : Layers) (r : List F2) :
    collect K c prog (fun _ => value q ξ w c x L r) ≤
      (∏ i, (1 + b i)) * recordMass L x r := by
  induction hl generalizing w b L r ξ with
  | stop =>
    simp only [collect, value, pathCost,
      neg_zero, exp_zero, one_mul, liveProduct_nil, List.append_nil]
    exact mul_le_mul_of_nonneg_right
      (prod_le_prod₀ (fun _ _ => h.nonneg ..) (fun i _ => h.close i)) (recordMass_nonneg ..)
  | @act c o next hv hm _ ih =>
    let X := ξ ++ launchSites c o
    have hg := q.price X
    let z := endpointCost (q.α X) (q.β X) c o
    let p := exp (-z) * ((contacts c.pos o).map (q.g X)).prod * ∏ i ∈ coupled o, w i (c.pos i)
    let b' (j : A → F2) (i : A) := advanceBudget params T₂ (q.β X) c o b i (j i)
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
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih j a (h.advance hH hg hm j) X
      (L ++ [K.layer c o j]) (r ++ List.ofFn a)) hp)
    erw [← collect_mul]
    exact collect_le _ _ _ _ _ fun _ σ R s _ =>
      (value_cons K q ξ w x L r hv j (List.ofFn a) σ R s).le

/-- **Predictable network product.** Profiles can react to the route
as long as a previously visited source is never repriced. -/
theorem predictable_product (hl : Legal K u H c prog)
    (hk : κ.OnMovers T₂) (hH : ∀ i j, H i + H j ≤ H (i + j))
    (q : PredictablePrice params u H T₂) (x : A → F2) :
    collect K c prog (fun _ σ R s =>
      let X := launchLog params c σ
      exp (-pathCost params (q.α X) (q.β X) c σ) *
        ((wireNetwork params c σ R).map (q.g X)).prod * recordMass R x s) ≤ 1 := by
  have h : Pending u H T₂ c (fun _ _ => 1) (fun _ => 0) :=
    ⟨fun _ _ => zero_le_one, fun _ => le_rfl, by intros; simp⟩
  refine le_trans ?_ ((continuation hl hk hH q h [] x [] []).trans_eq (by simp))
  exact collect_le _ _ _ _ _ fun _ _ _ _ _ => by simp [value, liveProduct_one]

/-- **Adaptive network product.** Charge a realized history for its own
gate count. Both contacts and future trajectories can be changed in
response to earlier measurement outcomes and dephasing flags. -/
theorem site_product (hl : Legal K u H c prog)
    (hk : κ.OnMovers T₂) (hH : ∀ i j, H i + H j ≤ H (i + j))
    (hg : SitePrice params u H T₂ α β g) (x : A → F2) :
    collect K c prog (fun _ σ R s => exp (-pathCost params α β c σ) *
      ((wireNetwork params c σ R).map g).prod * recordMass R x s) ≤ 1 := by
  exact predictable_product hl hk hH
    ⟨fun _ => α, fun _ => β, fun _ => g, fun _ => hg, by intros; simp⟩ x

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
