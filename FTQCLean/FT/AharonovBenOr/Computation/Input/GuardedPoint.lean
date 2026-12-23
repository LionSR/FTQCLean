/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Input.Point
import FTQCLean.FT.AharonovBenOr.Computation.Input.Sparse
import FTQCLean.FT.AharonovBenOr.Threshold.RepeatedInput.Sparse

/-!
# Compress an occupied input and its actual terminal ballot through the adapter
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q radius : ℕ}

open scoped ComplexOrder

open PhysicalClock Entrance SupportedChannel

variable {P : Book G S m} {c : Code Q S} {v : Script H S S} {L R : Reader G S m}
    {D : Companion G} [Nonempty Q] [Nonempty S] [Nonempty A] [Nonempty B]
    [Finite O] [DecidableEq O]

theorem Corrects.guarded_point (a : Adapter Q T)
    (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hb : radius + 1 ≤ q) (hp : P.LocalRule (cut c radius) k) (hl : Loads L c k radius)
    (hv : Consistent R c k radius) (ha : P.Aligned D)
    {u : Net G J A B} (hu : Completed D u) (e : A ↪ J) (o : B ↪ J)
    (x : Wire A Q) (f : Wire B Q → O) {p : J → Labels m r}
    (hs : ∀ j, Labels.Sparse k (p j)) {M : Pull T (region S r A) (region S r B)} :
    let t := (Terminal.root G o).compile P R r
    let b := compile P L r e u
    ((t.finish b).guard a).AtInput (flatten m r p) (a.input (repetition S r x)) M →
      Point.outcome (a.input (repetition S r x)) (f ∘ R.ballot r B ∘ a.output) M =
        expected u x f := by
  intro t b hm
  obtain ⟨_, j, _, hw, he⟩ := hu
  have hd := sparse_observation hc hr hb hp hv u o f hs
  have ht := guard_prefix (P := P) (L := L) a r e u (flatten m r p)
  rw [Terminal.guard_finish] at hm
  obtain ⟨K, hk, h1, eq⟩ := (hd.guard a).point ht hm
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
  rw [expected, Point.observed]
  funext z
  have hz := hc.loaded_point hr (by omega : radius ≤ q) hp hl hw he hs x
    (a.lowerPull_path _ _ (Net.full_le _ _ hn)) hc' hK (test f z)
  rw [a.lowerPull_apply, a.pack_pull] at hz
  rw [Point.outcome, Point.outcome]
  rw [← eq z] at hz
  exact congrArg Complex.re hz

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
