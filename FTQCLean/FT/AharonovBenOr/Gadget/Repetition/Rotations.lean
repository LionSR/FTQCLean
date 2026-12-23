/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Repetition.Thresholds
import FTQCLean.FT.AharonovBenOr.Gadget.Readout.SignedRotation

/-!
# An executable coherent-noise family for the recursive simulator

Every nonempty output bank undergoes a one-bit unitary overrotation.
The angle can vary from one physical occurrence to another. The
rotation at each terminal detector is performed on that bit before
the actual measurement. These unitary faults need no classical coin.
-/

open Matrix Finset
open scoped ComplexOrder

namespace FTQCLean.AharonovBenOr.Repetition

open SignedClock SupportedChannel

noncomputable section

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {R : X → Y → Prop} (K : SupportedChannel R) (a : Axis Y) (q : Turn)

def turnAfter (u : Mode) (f : Bool) : SupportedChannel (fun x y => f = false → R x y) :=
  if h : f = flag u then
    ⟨(q.channel a u).comp K.channel, (q.tp a u).comp K.tp, by
      intro i x y hi hf
      have hu : u = .ideal := by
        have h₀ := h.symm.trans hf
        simpa [flag] using h₀
      subst u
      change ((q.rotation a .ideal) * K.channel.op i.2) y x ≠ 0 at hi
      rw [Turn.ideal, Matrix.one_mul] at hi
      exact K.support i.2 x y hi⟩
  else K.weaken fun _ _ h _ => h

omit [Fintype X] in
theorem turnAfter_eq (u : Mode) :
    (turnAfter K a q u (flag u)).channel = (q.channel a u).comp K.channel := by
  rw [turnAfter, dite_eq_left rfl]

theorem turnAfter_response :
    Response True q.sine (fun u => (turnAfter K a q u (flag u)).channel) := by
  simp only [turnAfter_eq]
  exact ((Response.const False q.sine K.channel).comp (q.response a) False.elim).extend
    (fun _ => trivial)

def rotated (q : Turn) (u : Mode) : Local := by
  classical
  exact fun {I O} _ _ _ _ g f =>
    if h : Nonempty O then turnAfter (compute g) (siteAxis (Classical.choice h)) q u f
    else quiet g f

theorem rotated_compare : Compare q.sine (rotated q) := by
  classical
  intro I O _ _ _ _ g
  by_cases h : Nonempty O
  · simp only [rotated, dite_eq_left h]
    exact turnAfter_response _ _ _
  · simp only [rotated, dite_eq_right h]
    exact Response.const _ _ (compute g).channel

def passthrough : SupportedChannel (fun (x y : Bool) => y = x) where
  channel := KrausFamily.single 1
  tp := by rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single]; simp
  support i x y h := by simpa [Matrix.one_apply] using h

/-- Each address gets a separate physical rotation amplitude. -/
def rotations {n m t r : ℕ} (angles : Clock n m t r → Turn) : Perturbation n m t r where
  scale i := (angles i).sine
  nonneg i := (angles i).nonneg
  device u :=
    ⟨fun i a => rotated (angles (.inl i, a)) u,
      fun v i a => rotated (angles (.inr (.inl (v, i)), a)) u,
      fun i a => turnAfter passthrough bitAxis (angles (.inr (.inr i), a)) u⟩
  start _ _ := rotated_compare _
  body _ _ _ := rotated_compare _
  stop _ _ := turnAfter_response _ _ _

theorem rotations_threshold {n m k t : ℕ} (hk : 0 < k) (hm : 4 * k < m)
    (p : Program n m t) (z : Data n m) {ε : ℝ} (hε : 0 < ε) :
    let r := SignedClock.depth k (roots n m t) ε
    ∀ (angles : Clock n m t r → Turn),
      (∀ i, 2 * (angles i).sine ≤ limit (width m)) →
      ∀ (ρ : Matrix (State n m r) (State n m r) ℂ), ρ.PosSemidef → ρ.trace.re = 1 →
        statDist ((rotations angles).observe p z ρ (fun _ => .actual))
          (point (computeProgram p z)) ≤ ε := by
  intro r angles h ρ hρ ht
  exact ((signed_threshold hk hm p z hε).2.2 (rotations angles) h ρ hρ ht).2

end

end FTQCLean.AharonovBenOr.Repetition
