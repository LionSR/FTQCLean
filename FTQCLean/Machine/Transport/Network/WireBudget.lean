/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Timing.ContactLength
import FTQCLean.Machine.Transport.Network.WireForward

/-!
# A budget for an unfinished coherent segment

The controller need not announce the endpoint of a flight. Bound the
extra weight at *every* reachable endpoint, discounted by the time to
get there. Conditional on no complete dephasing, the budget grows by
the inverse survival factor. When a mask cuts the wire the budget drops
to zero. This makes the cost of adaptive stopping explicit.
-/

open Finset Real

namespace AtomArray.Transport.PhaseNoise

variable {A : Type} [Fintype A] [DecidableEq A] {params : Params}
  {c : Conf A} {o : Op A} {κ : SiteLaw A} {T₂ : ℝ} {α β : Point → ℝ}
  {u : ℕ} {H : ℕ → ℕ} {g : Link → ℝ} {w : A → Point → ℝ} {b : A → ℝ}

/-- Charge each contact endpoint its own `α`. The excess from a
surviving outgoing link is charged at its source using `β`. -/
structure SitePrice (params : Params) (u : ℕ) (H : ℕ → ℕ) (T₂ : ℝ) (α β : Point → ℝ)
    (g : Link → ℝ) : Prop where
  self (p : Point) : g (p, p) = 1
  nonneg (e : Link) : 0 ≤ g e
  contact (e : Link) : length e ≤ contactLength params → g e ≤ exp (α e.1 + α e.2)
  wire (e : Link) (t : ℕ) : u * length e ≤ H t → (g e - 1) * exp (-(t / T₂)) ≤ β e.1

/-- The special case with a constant price per gate and per outgoing wire. -/
abbrev LinkPrice (params : Params) (u : ℕ) (H : ℕ → ℕ) (T₂ α β : ℝ) (g : Link → ℝ) :=
  SitePrice params u H T₂ (fun _ => α / 2) (fun _ => β) g

/-- Outstanding endpoint weights and their current excess budgets. -/
structure Pending (u : ℕ) (H : ℕ → ℕ) (T₂ : ℝ)
    (c : Conf A) (w : A → Point → ℝ) (b : A → ℝ) : Prop where
  nonneg (i : A) (p : Point) : 0 ≤ w i p
  budget (i : A) : 0 ≤ b i
  reach (i : A) (q : Point) (t : ℕ) :
    u * length (c.pos i, q) ≤ H t → (w i q - 1) * exp (-(t / T₂)) ≤ b i

theorem SitePrice.budget (h : SitePrice params u H T₂ α β g) (p : Point) : 0 ≤ β p := by
  simpa [h.self] using h.wire (p, p) 0 (by simp [length])

omit [Fintype A] [DecidableEq A] in
theorem Pending.close (h : Pending u H T₂ c w b) (i : A) :
    w i (c.pos i) ≤ 1 + b i := by
  have he := h.reach i (c.pos i) 0 (by simp [length])
  simp only [Nat.cast_zero, zero_div, neg_zero, exp_zero, mul_one] at he
  linarith

/-- Duration spent actually displacing a particular atom. -/
def travel (params : Params) (c : Conf A) (o : Op A) (i : A) : ℕ :=
  if Conf.pos ((Machine params A).next c o) i = c.pos i then 0 else moving o

theorem SiteLaw.OnMovers.keep_le_travel (hk : κ.OnMovers T₂)
    (params : Params) (c : Conf A) (o : Op A) (i : A) :
    κ.keep c o i ≤ exp (-(travel params c o i / T₂)) := by
  unfold travel
  split
  · simpa using κ.le_one c o i
  next he =>
    cases o with
    | move p t => exact hk c p t i he
    | _ => exact False.elim (he rfl)

theorem step_travel (hm : MoveLimit u H c o) (params : Params) (i : A) :
    u * length (c.pos i, Conf.pos ((Machine params A).next c o) i) ≤
      H (travel params c o i) := by
  unfold travel
  split
  next he => simp [he, length]
  exact hm.step_length i

/-- The excess budget drops to zero on a cut, restarts on a contact,
and otherwise compensates for the exposure of this particular atom. -/
noncomputable def advanceBudget (params : Params) (T₂ : ℝ) (β : Point → ℝ) (c : Conf A)
    (o : Op A)
    (b : A → ℝ) (i : A) (j : F2) : ℝ :=
  if j = 0 then
    (if i ∈ coupled o then β (c.pos i) else b i * exp (travel params c o i / T₂))
  else 0

theorem Pending.advance (h : Pending u H T₂ c w b)
    (hH : ∀ x y, H x + H y ≤ H (x + y)) (hg : SitePrice params u H T₂ α β g)
    (hm : MoveLimit u H c o) (j : A → F2) :
    Pending u H T₂ ((Machine params A).next c o) (advanceWeight g c o j w)
      (fun i => advanceBudget params T₂ β c o b i (j i)) := by
  constructor
  · intro i p
    unfold advanceWeight
    split_ifs
    · exact hg.nonneg _
    · exact h.nonneg i p
    · exact zero_le_one
  · intro i
    unfold advanceBudget
    split_ifs
    · exact hg.budget _
    · exact mul_nonneg (h.budget i) (exp_pos _).le
    · exact le_rfl
  intro i q t ht
  by_cases hj : j i = 0
  · simp only [advanceWeight, advanceBudget, hj, ↓reduceIte]
    by_cases hi : i ∈ coupled o
    · have he : Conf.pos ((Machine params A).next c o) i = c.pos i := by
        cases o <;> first | rfl | simp [coupled] at hi
      rw [he] at ht
      simpa only [hi, ↓reduceIte] using hg.wire _ _ ht
    simp only [hi, ↓reduceIte]
    let d := (Machine params A).next c o
    let s := travel params c o i
    have hl : length (c.pos i, q) ≤ length (c.pos i, d.pos i) + length (d.pos i, q) := by
      simp only [length]
      omega
    have hr : u * length (c.pos i, q) ≤ H (s + t) := by
      refine (Nat.mul_le_mul_left u hl).trans ?_
      rw [mul_add]
      exact (Nat.add_le_add (step_travel hm params i) ht).trans (hH _ _)
    have he := h.reach i q _ hr
    rw [Nat.cast_add, add_div, neg_add, exp_add, exp_neg (s / T₂), mul_comm (exp _)⁻¹,
      ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)] at he
    exact he
  simp [advanceWeight, advanceBudget, hj]

end AtomArray.Transport.PhaseNoise
