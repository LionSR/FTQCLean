/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Bounds.PeakCap

/-!
# Optimizing several readout resources at one gate budget

The three inputs to a cost are spare sites, controls and layers.
The cost need only be bounded below by the least input times `w`
and charge `w` per unit when all three are equal. This covers
weighted sums and the largest of the three inputs.
-/

open StabCode.Work

noncomputable section

namespace PauliReadout

/-- Least cost over physical lengths and schedules at the given premium.
As for `depthAtPremium`, use `premium k ≤ e` to ensure feasibility. -/
def resourceAtPremium (k e : ℕ) (R : ℕ → ℕ → ℕ → ℕ) :=
  sInf {u | ∃ n A T, Direct n k A (n + 2 * k + e) T ∧ R (n - k) A T ≤ u}

variable {n k A e T s w : ℕ} {R : ℕ → ℕ → ℕ → ℕ}

theorem Direct.resource_le (h : Direct n k A (n + 2 * k + e) T) (R : ℕ → ℕ → ℕ → ℕ) :
    resourceAtPremium k e R ≤ R (n - k) A T :=
  Nat.sInf_le ⟨n, A, T, h, le_rfl⟩

theorem resourceAtPremium_spec (R : ℕ → ℕ → ℕ → ℕ) (he : premium k ≤ e) :
    ∃ n A T, Direct n k A (n + 2 * k + e) T ∧ R (n - k) A T = resourceAtPremium k e R := by
  obtain ⟨n, A, T, h, hv⟩ := Nat.sInf_mem
    (s := {u | ∃ n A T, Direct n k A (n + 2 * k + e) T ∧ R (n - k) A T ≤ u})
    ⟨_, _, _, _, Direct.of_premium he, le_rfl⟩
  exact ⟨n, A, T, h, hv.antisymm (h.resource_le R)⟩

theorem resourceAtPremium_spare (he : premium k ≤ e) :
    resourceAtPremium k e (fun b _ _ => b) = spare k e := by
  obtain ⟨_, _, _, h, hx⟩ := resourceAtPremium_spec (fun b _ _ => b) he
  have := (iff_spare.mp h.work_bound).2
  have := (Direct.of_premium he).resource_le (fun b _ _ => b)
  omega

theorem resourceAtPremium_depth (he : premium k ≤ e) :
    resourceAtPremium k e (fun _ _ t => t) = depthAtPremium k e := by
  obtain ⟨_, _, _, h, hx⟩ := resourceAtPremium_spec (fun _ _ t => t) he
  obtain ⟨_, _, hd⟩ := depthAtPremium_spec he
  exact (hd.resource_le _).antisymm (h.depth_le.trans_eq hx)

theorem resourceAtPremium_wires (k e : ℕ) :
    resourceAtPremium k e (fun b a _ => b + a) = wiresAtPremium k e := rfl

/-- A simultaneous unit increase of all three budgets costs `w`. -/
structure ResourceCost (R : ℕ → ℕ → ℕ → ℕ) (w : ℕ) : Prop where
  lower : ∀ b a t, w * min t (min a b) ≤ R b a t
  same : ∀ s, R s s s ≤ w * s

namespace ResourceCost

theorem weighted (u v z : ℕ) :
    ResourceCost (fun b a t => u * b + v * a + z * t) (u + v + z) := by
  constructor
  · intro b a t
    rw [add_mul, add_mul]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega))
      (Nat.mul_le_mul_left _ (by omega))) (Nat.mul_le_mul_left _ (by omega))
  intro s
  simp only [add_mul, le_rfl]

theorem maximum : ResourceCost (fun b a t => max t (max a b)) 1 := by
  constructor <;> intros <;> simp only [one_mul] <;> omega

variable (r : ResourceCost R w)
include r

theorem upper (h : Direct (k + s) k s (k + s + 2 * k + e) s) :
    resourceAtPremium k e R ≤ w * s := by
  have hh := h.resource_le R
  rw [Nat.add_sub_cancel_left] at hh
  exact hh.trans (r.same s)

theorem floor (he : premium k ≤ e)
    (hl : ∀ {n A T}, Relaxed n k A (n + 2 * k + e) T → s ≤ min T (min A (n - k))) :
    w * s ≤ resourceAtPremium k e R := by
  obtain ⟨n, A, T, h, hx⟩ := resourceAtPremium_spec R he
  exact ((Nat.mul_le_mul_left w (hl h.relaxed)).trans (r.lower _ _ _)).trans_eq hx

/-- Exact price of every such cost when the individual
resource minima are attained by one schedule. -/
theorem exact_of_match (h : Direct (k + s) k s (k + s + 2 * k + e) s)
    (hl : ∀ {n A T}, Relaxed n k A (n + 2 * k + e) T → s ≤ min T (min A (n - k))) :
    resourceAtPremium k e R = w * s :=
  (r.upper h).antisymm (r.floor (iff_spare.mp h.work_bound).1 hl)

end ResourceCost

end PauliReadout
