/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Digits.Point
import FTQCLean.FT.AharonovBenOr.Computation.Input.GuardedPoint

/-!
# The comparison observable on a retained digit experiment
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel SignedClock RecordChronology

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {L R : Reader G S m}

open Entrance

variable [DecidableEq J] [Fintype J] [Nonempty Q] [Nonempty S] [Nonempty A]
    {u : Net G J A B} {e : A ↪ J} {t : Chain m w r (gates e)}
    {F : Finset (J × Address m r)}

omit [Nonempty Q] [Nonempty S] [Nonempty A] [DecidableEq J] [Fintype J] in
theorem full_restrict (b : Net G J A B) {p : J → Bool}
    (hp : ∀ i ∈ b.events, p i) (f : J → Bool) :
    b.full (G.intact _) (retain p f) = b.full (G.intact _) f := by
  have h := b.full_index id (retain p f) f
    (fun j hj => by simp [retain, hp j hj])
  have hi : b.index id = b := by
    clear h hp
    induction b <;> simp_all only [Net.index, id_eq]
  rwa [hi] at h

theorem Retains.point (h : Retains c v P L u e t) (hr : RecoveryRange c v)
    (a : Adapter Q T) (hF : t.project F = ∅) (x : Wire A Q)
    {K : Pull T (region S r A) (region S r B)}
    (hk : K ∈ ((Entrance.compile P L r e u).guard a).full ((G.guard a).intact _)
      (flatten m r (marks F)))
    (h1 : K 1 (a.input (repetition S r x)) (a.input (repetition S r x)) = 1) (M : Act Q B B) :
    K ((a.unpack _).adjoint.map ((repeatedRead c v r B).adjoint.map M))
      (a.input (repetition S r x)) (a.input (repetition S r x)) = u.ideal.adjoint.map M x x := by
  obtain ⟨_, _, j, _, p, ha, hw, he, hu, hi, h⟩ := h
  have hpaid : ∀ i ∈ ((Entrance.compile P L r e u).guard a).events, scope m r p i := by
    rw [Net.guard_events]
    exact paid_scope P L hu hi r
  rw [← full_restrict _ hpaid] at hk
  obtain ⟨N, hn, hx⟩ :=
    ((compile_shadow he ha e L r).guard a).full (a.embed a.fallback) _ hk
  have hc' (Y : Act Q (region S r B) (region S r B)) :
      a.lowerPull N (expose (regionMap S r j) Y) = a.lowerPull K Y := by
    rw [a.lowerPull_apply, a.lowerPull_apply, a.unpack_expose, hx, expose_id]
  have hK : a.lowerPull K 1 (repetition S r x) (repetition S r x) = 1 := by
    have hu : (a.unpack (region S r B)).adjoint.map 1 = 1 := by
      simpa only [KrausFamily.map_apply, KrausFamily.adjoint, Matrix.mul_one,
        Matrix.conjTranspose_conjTranspose, KrausFamily.effect] using
        KrausFamily.isTP_iff_effect_eq_one.mp (a.unpack_tp (region S r B))
    rw [a.lowerPull_apply, hu, a.pack_pull]
    exact h1
  have ht := h.normalized hr hw he hF x
    (a.lowerPull_path _ _ (Net.full_le _ _ hn)) hc' hK M
  rwa [a.lowerPull_apply, a.pack_pull] at ht

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
