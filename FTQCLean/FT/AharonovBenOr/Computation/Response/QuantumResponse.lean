/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Response.QuantumOutcome

/-!
# The physical report tests agree on a complete tail at the actual cut
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open SupportedChannel

variable {P : Book G S m} {c : Code Q S} {v : Script H S S} {R : Reader G S m}
    {u : Net G J A B} {w : Terminal G J B} {D : O → Act Q B B} {g : Wire B Q → O}

variable [Finite O] [DecidableEq O] {h : J → Bool}
    {M : Act Q B A} {L : Pull Q B B}

theorem Observes.pull (hv : Observes w u h D g) (hm : M ∈ u.path h)
    (hl : L ∈ cross (w.directions h)) (z : O) :
    L (test g z) * M = L 1 * (D z * M) := by
  refine Submodule.span_induction
    (p := fun (R : Pull Q B B) _ => R (test g z) * M = R 1 * (D z * M)) ?_ ?_ ?_ ?_ hl
  · rintro _ ⟨T, _, V, hv', rfl⟩
    simp only [sandwich_apply, Matrix.mul_assoc, Matrix.one_mul, hv.intertwines hm hv']
  · simp
  · intro X Y _ _ hx hy
    rw [LinearMap.add_apply, LinearMap.add_apply, Matrix.add_mul, Matrix.add_mul, hx, hy]
  · intro a X _ hx
    rw [LinearMap.smul_apply, LinearMap.smul_apply, Matrix.smul_mul, Matrix.smul_mul, hx]

theorem Observes.pull_complete (hv : Observes w u h D g)
    (hl : L ∈ cross (w.directions h)) (ht : L 1 = 1)
    {K : Pull Q A B} (hk : K ∈ cross (u.path h)) (z : O) :
    K (L (test g z)) = K (D z) := by
  refine Submodule.span_induction
    (p := fun (R : Pull Q A B) _ => R (L (test g z)) = R (D z)) ?_ ?_ ?_ ?_ hk
  · rintro _ ⟨T, _, V, hv', rfl⟩
    rw [sandwich_apply, sandwich_apply, Matrix.mul_assoc, Matrix.mul_assoc, hv.pull hv' hl,
      ht, Matrix.one_mul]
  · rfl
  · intro X Y _ _ hx hy
    rw [LinearMap.add_apply, LinearMap.add_apply, hx, hy]
  · intro a X _ hx
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hx]

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
