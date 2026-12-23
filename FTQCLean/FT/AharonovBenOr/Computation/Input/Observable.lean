/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Response.QuantumResponse
import FTQCLean.FT.AharonovBenOr.Network.Basis.Readout
import FTQCLean.FT.AharonovBenOr.Computation.Response.ReplacedRead

/-!
# Transporting a readout test past an input prefix
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open SupportedChannel

variable [Finite O] [DecidableEq O] {w : Terminal G J B} {u : Net G J A B}
    {h : J → Bool} {D : O → Act Q B B} {g : Wire B Q → O}
    {M : Act Q B A} {L : Pull Q B B} {U : Space Q B A}

theorem Observes.prefixed (hv : Observes w u h D g) (hm : M ∈ serial (u.path h) ⊤)
    (hl : L ∈ cross (w.directions h)) (ht : L 1 = 1) (z : O) :
    L (test g z) * M = D z * M := by
  refine Submodule.span_induction
    (p := fun (R : Act Q B A) _ => L (test g z) * R = D z * R) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨T, he, N, _, rfl⟩
    rw [← Matrix.mul_assoc, hv.pull he hl, ht, Matrix.one_mul, Matrix.mul_assoc]
  · simp
  · intro X Y _ _ hx hy
    rw [Matrix.mul_add, Matrix.mul_add, hx, hy]
  · intro a X _ hx
    rw [Matrix.mul_smul, Matrix.mul_smul, hx]

theorem Observes.before_loader (hv : Observes w u h D g)
    (hl : L ∈ cross (w.directions h)) (ht : L 1 = 1)
    (hu : U ≤ serial (u.path h) ⊤) {K : Pull Q A B} (hk : K ∈ cross U) (z : O) :
    K (L (test g z)) = K (D z) := by
  refine Submodule.span_induction
    (p := fun (R : Pull Q A B) _ => R (L (test g z)) = R (D z)) ?_ ?_ ?_ ?_ hk
  · rintro _ ⟨T, _, V, hv', rfl⟩
    rw [sandwich_apply, sandwich_apply, Matrix.mul_assoc, Matrix.mul_assoc,
      hv.prefixed (hu hv') hl ht]
  · rfl
  · intro X Y _ _ hx hy
    rw [LinearMap.add_apply, LinearMap.add_apply, hx, hy]
  · intro a X _ hx
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hx]

theorem Observes.prior (hw : Observes w u h D g)
    {b : Net G J A B} (hb : b.path h ≤ serial (u.path h) ⊤)
    (d : Hardware G J) (z : O) :
    ((w.finish b).run h d).adjoint.map (test g z) = (b.run h d).adjoint.map (D z) := by
  have hf := cross_pull (b.run h d) (b.run_mem h d)
  rcases w with ⟨_ | t, e⟩
  · exact hw.before_loader (L := .id) (by
      rw [← sandwich_one]
      have hi : (1 : Act Q B B) ∈ Submodule.span ℂ {(1 : Act Q B B)} :=
        Submodule.subset_span (Set.mem_singleton _)
      exact cross_mem hi hi) rfl hb hf z
  change ((t.run h d).comp (b.run h d)).adjoint.map (test g z) = _
  rw [pull_comp]
  exact hw.before_loader (cross_pull (t.run h d) (t.run_mem h d))
    (pull_one _ (t.run_tp h d)) hb hf z

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
