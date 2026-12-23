/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Basis.Prefix

/-!
# The readout law survives changing the input preparation

Right multiplication cannot add any populated output port to a
projected history. Thus the same physical decoder works for every
prefix. We keep the entire matrix identity until the last step.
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

theorem before (hv : v.Records u h f g) (hm : M ∈ serial (u.path h) ⊤)
    (hl : L ∈ cross (v.directions h)) (ht : L 1 = 1) (z : O) :
    L (test g z) * M = test f z * M := by
  refine Submodule.span_induction
    (p := fun (R : Act Q B A) _ => L (test g z) * R = test f z * R) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨T, he, N, _, rfl⟩
    rw [← Matrix.mul_assoc, hv.pull he hl, ht, Matrix.one_mul, Matrix.mul_assoc]
  · simp
  · intro X Y _ _ hx hy
    rw [Matrix.mul_add, Matrix.mul_add, hx, hy]
  · intro a X _ hx
    rw [Matrix.mul_smul, Matrix.mul_smul, hx]

theorem complete_before (hv : v.Records u h f g)
    (hl : L ∈ cross (v.directions h)) (ht : L 1 = 1)
    (hu : U ≤ serial (u.path h) ⊤) {K : Pull Q A B} (hk : K ∈ cross U) (z : O) :
    K (L (test g z)) = K (test f z) := by
  refine Submodule.span_induction
    (p := fun (R : Pull Q A B) _ => R (L (test g z)) = R (test f z)) ?_ ?_ ?_ ?_ hk
  · rintro _ ⟨T, _, V, hv', rfl⟩
    rw [sandwich_apply, sandwich_apply, Matrix.mul_assoc, Matrix.mul_assoc,
      hv.before (hu hv') hl ht]
  · rfl
  · intro X Y _ _ hx hy
    rw [LinearMap.add_apply, LinearMap.add_apply, hx, hy]
  · intro a X _ hx
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hx]

omit [Finite O] in
theorem mass_at (K : Device Q A B) (X : Act Q A A) (f : Wire B Q → O) (o : O) :
    mass f (K.map X) o = (X * K.adjoint.map (test f o)).trace := by
  rw [← trace_test, Matrix.trace_mul_comm, K.trace_map_mul]

theorem output_before (hv : v.Records u h f g) {K : Device Q A B} {D : Device Q B B}
    (hu : U ≤ serial (u.path h) ⊤) (hk : K.adjoint.map ∈ cross U)
    (hd : D.adjoint.map ∈ cross (v.directions h)) (ht : D.IsTP) (X : Act Q A A) :
    born g ((D.comp K).map X) = born f (K.map X) := by
  funext z
  rw [born, born, mass_at, mass_at, pull_comp,
    hv.complete_before hd (pull_one _ ht) hu hk]

end Terminal.Records

end

end FTQCLean.AharonovBenOr.LevelReduction
