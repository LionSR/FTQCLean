/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Timing.ContactLength
import FTQCLean.Machine.Transport.Pricing.SiteLoad

/-!
# Coherent length as the physical hypothesis

For the spatial estimates it suffices to control the displacement
between consecutive contacts times the probability that the interval
survives. A speed or acceleration cap with exponential dephasing is one
way to obtain this. A bound on visibility as a function of distance is
another. In the second model there is no speed or clock assumption.
-/

open Finset Real

namespace AtomArray.Transport.PhaseNoise.SiteLaw

variable {A : Type} [Fintype A] [DecidableEq A] {params : Params} {κ : SiteLaw A}
  {c : Conf A} {σ : List (Op A)} {D T₂ : ℝ} {u : ℕ} {H : ℕ → ℕ}

/-- Maximum mean length of an uninterrupted wire, conditional on
its endpoints in the fixed schedule. -/
def BoundedLinks (κ : SiteLaw A) (params : Params) (c : Conf A) (D : ℝ) :
    List (Op A) → Prop
  | [] => True
  | o :: r =>
    (∀ i ∈ coupled o, κ.survival params c o r i * length (segment params c o r i) ≤ D) ∧
    κ.BoundedLinks params ((Machine params A).next c o) D r

theorem OnMovers.bounded (hκ : κ.OnMovers T₂) (hm : MovesWithin params c σ u H)
    (hu : 0 < u) (hH : ∀ a b, H a + H b ≤ H (a + b))
    (hD : ∀ t : ℕ, H t * exp (-(t / T₂)) ≤ u * D) :
    κ.BoundedLinks params c D σ := by
  induction σ generalizing c with
  | nil => trivial
  | cons o r ih =>
    refine ⟨fun i hi => ?_, ih (fun j => hm j.succ)⟩
    obtain ⟨t, ht, hv⟩ := hm.segment hH hκ hi
    have hh : (u : ℝ) * length (segment params c o r i) ≤ H t := by exact_mod_cast ht
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (u : ℝ))
    rw [mul_comm (κ.survival ..), ← mul_assoc]
    exact (mul_le_mul hh hv (κ.survival_nonneg ..) (by positivity)).trans (hD t)

/-- A local distance penalty. For positive `D`, visibility after a
displacement of length `x` is at most `D / (D + x)`. -/
def DistancePenalty (κ : SiteLaw A) (D : ℝ) : Prop :=
  ∀ c p t i, κ.keep c (.move p t) i * length (c.pos i, p i) ≤
    D * (1 - κ.keep c (.move p t) i)

theorem openTo_le_one (κ : SiteLaw A) (params : Params) (c : Conf A) (r : List (Op A))
    (i : A) : κ.openTo params c r i ≤ 1 := by
  induction r generalizing c with
  | nil => exact le_rfl
  | cons o r ih =>
    rw [openTo]
    split
    · exact le_rfl
    exact (mul_le_of_le_one_left (κ.openTo_nonneg ..) (κ.le_one ..)).trans (ih _)

private theorem DistancePenalty.interval (hκ : κ.DistancePenalty D) (hD : 0 ≤ D)
    (params : Params) (c : Conf A) (σ : List (Op A)) (i : A) :
    κ.openTo params c σ i * length (c.pos i, nextContact params c σ i) ≤
      D * (1 - κ.openTo params c σ i) := by
  induction σ generalizing c with
  | nil => simp [openTo, nextContact, length]
  | cons o r ih =>
    let d : Conf A := (Machine params A).next c o
    let q := nextContact params d r
    rw [openTo, nextContact]
    by_cases hi : i ∈ coupled o
    · simp [hi, length]
    simp only [hi, ↓reduceIte]
    have hc : κ.keep c o i * length (c.pos i, d.pos i) ≤ D * (1 - κ.keep c o i) := by
      cases o with
      | move p t => exact hκ c p t i
      | _ =>
        change _ * (length (c.pos i, c.pos i) : ℝ) ≤ _
        rw [show length (c.pos i, c.pos i) = 0 by simp [length], Nat.cast_zero, mul_zero]
        exact mul_nonneg hD (sub_nonneg.mpr (κ.le_one ..))
    have ht : length (c.pos i, q i) ≤ length (c.pos i, d.pos i) + length (d.pos i, q i) := by
      simp only [length]
      omega
    have ha := (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (κ.nonneg c o i) (κ.openTo_le_one params d r i))
      (Nat.cast_nonneg (length (c.pos i, d.pos i)))).trans hc
    have hb := mul_le_mul_of_nonneg_left (ih d) (κ.nonneg c o i)
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht)
      (mul_nonneg (κ.nonneg ..) (κ.openTo_nonneg ..))).trans ?_
    rw [Nat.cast_add]
    change κ.keep c o i * κ.openTo params d r i * (_ + _) ≤ D * (1 - _ * κ.openTo params d r i)
    unfold q
    linarith only [ha, hb]

/-- Algebraic visibility loss on each displacement controls every
contact interval, even under subdivision into arbitrarily many moves. -/
theorem DistancePenalty.bounded (hκ : κ.DistancePenalty D) (hD : 0 ≤ D)
    (params : Params) (c : Conf A) (σ : List (Op A)) :
    κ.BoundedLinks params c D σ := by
  induction σ generalizing c with
  | nil => trivial
  | cons o r ih =>
    let d : Conf A := (Machine params A).next c o
    refine ⟨fun i hi => ?_, ih _⟩
    have he : c.pos i = d.pos i := by cases o <;> first | rfl | simp [coupled] at hi
    refine (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (κ.openTo_nonneg params d r i) (κ.le_one c o i))
      (Nat.cast_nonneg _)).trans ?_
    rw [segment, he]
    exact (hκ.interval hD params d r i).trans
      (mul_le_of_le_one_right hD (sub_le_self _ (κ.openTo_nonneg ..)))

end AtomArray.Transport.PhaseNoise.SiteLaw
