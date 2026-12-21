/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.ReductionBasisShadow

/-!
# Logical statistics of the external input

The unobserved continuation can be a linear response. The total
mass of the observed front is one because the physical front is
trace preserving. This determines the scalar on the pure shadow.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
local instance in13Inst1 : IsEmpty start.Carrier := ⟨fun e => Empty.elim e⟩

namespace Entrance

variable {e : A ↪ J} {L R : Reader G S m} {x : Wire A Q} {β : A → Bool}

open SupportedChannel

variable [Nonempty S] [Nonempty A] {D : Companion G} {o : B → C}
    {u : Net G J A B} {v : Net G J A C} {a : J → Labels m r}
    {K : Device Q (region S r A) (region S r B)}

theorem Lifted.compare (h : Lifted P L r e v o a K)
    (l : P.LocalRule c.cut k) (hl : L.Writes c k) (hv : v.Simple)
    (ha : ∀ j, Labels.Sparse k (a j)) (hk : K.IsTP) (x : Wire A Q) :
    ∃ N : Pull Q (region S r A) (region S r C),
      (∀ M, N (expose (regionMap S r o) M) = K.adjoint.map M) ∧
      (prepare (repetition S r x)).adjoint.map.comp (N.comp (c.unpack r C).adjoint.map) =
        (v.ideal.comp (prepare x)).adjoint.map := by
  obtain ⟨N, hn, he⟩ := h
  obtain ⟨z, hz⟩ := simple_input l hl hv ha hn x
  have h1 := he 1
  rw [expose_one, pull_one _ hk] at h1
  have hs := LinearMap.congr_fun hz 1
  rw [LinearMap.comp_apply, LinearMap.comp_apply, pull_one _ (c.unpack_tp _ _), h1,
    pull_one _ (prepare_tp _), LinearMap.smul_apply,
    pull_one _ (v.ideal_tp.comp (prepare_tp _))] at hs
  have hu : z = 1 := by
    have hdiag := congrArg (fun M : Act Q start start => M default default) hs
    simpa only [Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_one] using hdiag.symm
  rw [hu, one_smul] at hz
  exact ⟨N, he, hz⟩

theorem Lifted.output [DecidableEq O] (h : Lifted P L r e v o a K)
    (l : P.LocalRule c.cut k) (hl : L.Writes c k) (hv : v.Simple)
    (ha : ∀ j, Labels.Sparse k (a j)) (hk : K.IsTP)
    (he : Shadow D id o u v) (x : Wire A Q) (f : Wire B Q → O) :
    born (f ∘ c.outcome r B) (K.map (density (repetition S r x))) = expected u x f := by
  obtain ⟨N, hn, hh⟩ := h.compare l hl hv ha hk x
  have hd : Link id o u.ideal v.ideal := he.extension.run _ _
  rw [expected, ← hd.born, density, density, ← KrausFamily.map_comp, ← KrausFamily.map_comp]
  funext z
  have hz := LinearMap.congr_fun hh (test (project o f) z)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, c.outcome_test,
    c.project_test, hn] at hz
  rw [born, born, trace_dual, trace_dual, pull_comp, hz]

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
