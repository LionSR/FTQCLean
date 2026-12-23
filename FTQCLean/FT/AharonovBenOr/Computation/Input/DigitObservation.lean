/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Input.DigitFilter
import FTQCLean.FT.AharonovBenOr.Computation.Input.Observable
import FTQCLean.FT.AharonovBenOr.Threshold.RepeatedInput.Reader

/-!
# The physical ballot remains valid after digit substitution
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open SupportedChannel

variable {u : Net G J A B} {w : Terminal G J B} {D : O → Act Q B B} {g : Wire B Q → O}
    {h : J → Bool}

theorem Observes.guard (hv : Observes w u h D g) (a : Adapter Q T) :
    Observes (w.guard a) (u.guard a) h (fun z => (a.unpack B).adjoint.map (D z))
      (g ∘ a.output) where
  resolves := by
    intro _
    rw [← map_sum, hv.resolves]
    simpa only [KrausFamily.map_apply, KrausFamily.adjoint, Matrix.mul_one,
      Matrix.conjTranspose_conjTranspose, KrausFamily.effect] using
      KrausFamily.isTP_iff_effect_eq_one.mp (a.unpack_tp B)
  ready := hv.ready.imp (fun hs z => stable_digit a (hs z)) id
  report := by
    intro z x hx y hy
    have hp := Adapter.population
      (digit_event a (D := D z) (u := u) (hv.ready.imp (fun hs => hs z) id) w) hx
    exact hv.report z _ hp _ (fun i hi => congrArg a.report (hy i hi))

theorem Observes.point [Finite O] [DecidableEq O] (hv : Observes w u h D g)
    {b : Net G J A B} (hb : b.path h ≤ serial (u.path h) ⊤)
    {x : Wire A Q} {M : Pull Q A B} (hm : (w.finish b).AtInput h x M) :
    ∃ K ∈ b.full (G.intact _) h, K 1 x x = 1 ∧ ∀ z, M (test g z) = K (D z) := by
  rcases w with ⟨_ | t, e⟩
  · refine ⟨M, hm.mem, hm.norm, fun z => ?_⟩
    exact hv.before_loader (L := .id) (by
      rw [← sandwich_one]
      have hi : (1 : Act Q B B) ∈ Submodule.span ℂ {(1 : Act Q B B)} :=
        Submodule.subset_span (Set.mem_singleton _)
      exact cross_mem hi hi) rfl hb (b.full_le _ hm.mem) z
  obtain ⟨K, hk, L, hl, he, rfl⟩ := hm.cut
  refine ⟨K, hk, ?_, fun z => hv.before_loader (t.full_le _ hl) he hb (b.full_le _ hk) z⟩
  have hh := hm.norm
  rw [LinearMap.comp_apply, he] at hh
  exact hh

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
