/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.RepeatedInput.Response
import FTQCLean.FT.AharonovBenOr.Threshold.RepeatedInput.Reader

/-!
# Sparse physical comparison on the given external word

The scalar is determined after undoing the leakage adapter on both
histories. This allows a noninjective classical map before the first
physical gate without asserting a channel identity on other inputs.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X Y Z : Ports}

namespace Entrance

variable (a : Adapter Q T) [Nonempty S] [Nonempty A] [Nonempty B]

variable {P : Book G S m} {L R : Reader G S m} {c : Coding Q S} {D : Companion G}

theorem sparse_point [Finite O] [DecidableEq O] (l : P.LocalRule c.cut k)
    (hc : c.Margin) (hl : L.Writes c k) (hr : R.Correct c k)
    (hp : P.Aligned D) {u : Net G J A B} (hu : Completed D u)
    (e : A ↪ J) (o : B ↪ J) (x : Wire A Q) (f : Wire B Q → O)
    {p : J → Labels m r} (ha : ∀ j, Labels.Sparse k (p j))
    {M : Pull T (region S r A) (region S r B)} :
    let v := (Terminal.root G o).compile P R r
    let b := compile P L r e u
    ((v.finish b).guard a).AtInput (flatten m r p) (a.input (repetition S r x)) M →
      Point.outcome (a.input (repetition S r x)) (f ∘ R.ballot r B ∘ a.output) M =
        expected u x f := by
  intro v b hm
  obtain ⟨_, _, _, hw, hs⟩ := hu
  have hv := Terminal.sparse l hc hr u o f ha
  have hb := guard_prefix (P := P) (L := L) a r e u (flatten m r p)
  rw [Terminal.guard_finish] at hm
  obtain ⟨K, hk, h1, eq⟩ := Terminal.point_before (hv.guard a) hb hm
  obtain ⟨N, hn, he⟩ :=
    ((compile_shadow hs hp e L r).guard a).full (a.embed a.fallback) _ hk
  refine eq.trans ((a.lower_point _ _ _).symm.trans ?_)
  refine simple_point (e := e) l hl hw ha hs x f
    (N := a.lowerPull N) (a.lowerPull_path _ _ (Net.full_le _ _ hn)) ?_ ?_
  · intro X
    rw [a.lowerPull_apply, a.lowerPull_apply, a.unpack_expose, he, expose_id]
  have hd : (a.unpack (region S r B)).adjoint.map 1 = 1 := by
    simpa only [KrausFamily.map_apply, KrausFamily.adjoint, Matrix.mul_one,
      Matrix.conjTranspose_conjTranspose, KrausFamily.effect] using
      KrausFamily.isTP_iff_effect_eq_one.mp (a.unpack_tp (region S r B))
  rw [a.lowerPull_apply, hd, a.pack_pull]
  exact h1

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
