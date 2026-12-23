/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Read.Intertwine
import FTQCLean.FT.AharonovBenOr.Network.Response.JointOutput

/-!
# Physical decoder completeness

Cross terms between arbitrary histories are preserved. Completeness
of the decoder channel removes its action on the identity effect.
This is the point at which conditioning on acceptance alone would
fail to suffice.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open SupportedChannel

variable {α : A → Bool} {β : B → Bool} {δ : C → Bool}
    {U : Space Q B A} {V : Space (words S Q) B A}

namespace Terminal.Records

variable [Finite O] [DecidableEq O] {v : Terminal G J B} {u : Net G J A B}
    {h : J → Bool} {f g : Wire B Q → O} {M : Act Q B A} {L : Pull Q B B}

theorem pull (hv : v.Records u h f g) (hm : M ∈ u.path h)
    (hl : L ∈ cross (v.directions h)) (z : O) :
    L (test g z) * M = L 1 * (test f z * M) := by
  refine Submodule.span_induction
    (p := fun (R : Pull Q B B) _ => R (test g z) * M = R 1 * (test f z * M)) ?_ ?_ ?_ ?_ hl
  · rintro _ ⟨T, _, V, hv', rfl⟩
    simp only [sandwich_apply, Matrix.mul_assoc, Matrix.one_mul, hv.intertwines hm hv']
  · simp
  · intro X Y _ _ hx hy
    rw [LinearMap.add_apply, LinearMap.add_apply, Matrix.add_mul, Matrix.add_mul, hx, hy]
  · intro a X _ hx
    rw [LinearMap.smul_apply, LinearMap.smul_apply, Matrix.smul_mul, Matrix.smul_mul, hx]

theorem pull_complete (hv : v.Records u h f g)
    (hl : L ∈ cross (v.directions h)) (ht : L 1 = 1)
    {K : Pull Q A B} (hk : K ∈ cross (u.path h)) (z : O) :
    K (L (test g z)) = K (test f z) := by
  refine Submodule.span_induction
    (p := fun (R : Pull Q A B) _ => R (L (test g z)) = R (test f z)) ?_ ?_ ?_ ?_ hk
  · rintro _ ⟨T, _, V, hv', rfl⟩
    rw [sandwich_apply, sandwich_apply, Matrix.mul_assoc, Matrix.mul_assoc, hv.pull hv' hl,
      ht, Matrix.one_mul]
  · rfl
  · intro X Y _ _ hx hy
    rw [LinearMap.add_apply, LinearMap.add_apply, hx, hy]
  · intro a X _ hx
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hx]

theorem output (hv : v.Records u h f g) {K : Device Q A B} {D : Device Q B B}
    (hk : K.adjoint.map ∈ cross (u.path h)) (hd : D.adjoint.map ∈ cross (v.directions h))
    (ht : D.IsTP) : born g ((D.comp K).map 1) = born f (K.map 1) := by
  funext z
  rw [born, born, trace_dual, trace_dual, pull_comp, hv.pull_complete hd (pull_one _ ht) hk]

end Terminal.Records

end

end FTQCLean.AharonovBenOr.LevelReduction
