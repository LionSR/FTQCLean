/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.RepeatedInput.Test
import FTQCLean.FT.AharonovBenOr.Network.Basis.Output

/-!
# Normalizing a sparse response on its actual input

The completed circuit has a one-dimensional response after fixing
the input. Testing the identity on that same input determines the
scalar even when the chosen linear lift is not itself a channel.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X Y Z : Ports}

namespace Entrance

open SupportedChannel

local instance rcEmpty2 : IsEmpty start.Carrier := ⟨fun e => Empty.elim e⟩

variable [Nonempty S] [Nonempty A] {D : Companion G} {o : B → C}
    {P : Book G S m} {c : Coding Q S} {e : A ↪ J} {L : Reader G S m}
    {u : Net G J A B} {v : Net G J A C} {p : J → Labels m r}

theorem simple_point [DecidableEq O] (l : P.LocalRule c.cut k)
    (hl : L.Writes c k) (hv : v.Simple) (ha : ∀ j, Labels.Sparse k (p j))
    (he : Shadow D id o u v) (x : Wire A Q) (f : Wire B Q → O)
    {M : Pull Q (region S r A) (region S r B)}
    {N : Pull Q (region S r A) (region S r C)}
    (hn : N ∈ cross ((compile P L r e v).path (flatten m r p)))
    (hc : ∀ X, N (expose (regionMap S r o) X) = M X)
    (hu : M 1 (repetition S r x) (repetition S r x) = 1) :
    Point.outcome (repetition S r x) (f ∘ c.outcome r B) M = expected u x f := by
  obtain ⟨z, hz⟩ := simple_input l hl hv ha hn x
  have h1 := hc 1
  rw [expose_one] at h1
  have hs := LinearMap.congr_fun hz 1
  rw [LinearMap.comp_apply, LinearMap.comp_apply, pull_one _ (c.unpack_tp _ _), h1,
    LinearMap.smul_apply, pull_one _ (v.ideal_tp.comp (prepare_tp _))] at hs
  have hdiag := congrArg (fun X : Act Q start start => X default default) hs
  have hz1 : z = 1 := by
    simpa only [Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_one,
      Point.prepared, hu] using hdiag.symm
  rw [hz1, one_smul] at hz
  have hd : Link id o u.ideal v.ideal := he.extension.run _ _
  rw [expected, ← hd.born, Point.observed]
  funext b
  have hb := LinearMap.congr_fun hz (test (project o f) b)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, c.outcome_test, c.project_test, hc,
    pull_comp] at hb
  have heq := congrArg (fun X : Act Q start start => X default default) hb
  rw [Point.prepared, Point.prepared] at heq
  exact congrArg Complex.re heq

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
