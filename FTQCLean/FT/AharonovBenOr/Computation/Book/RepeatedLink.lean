/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Book.CompareLink
import FTQCLean.FT.AharonovBenOr.Computation.Book.SparseMass

/-!
# Sparse response of a computation with preparation and discard
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q ρ : ℕ}

open scoped ComplexOrder

variable {P : Book G S m} {c : Code Q S} {v : Script H S S}

theorem RecoveryRange.repeated_link [Nonempty Q] (hr : RecoveryRange c v)
    (r : ℕ) {i : A → B} (hi : Function.Injective i) :
    Link (regionMap S r i) i (repeatedRead c v r A) (repeatedRead c v r B) := by
  induction r generalizing A B with
  | zero =>
    intro M
    change (KrausFamily.single (1 : Act Q B B)).adjoint.map (expose i M) =
      expose i ((KrausFamily.single (1 : Act Q A A)).adjoint.map M)
    simp only [KrausFamily.map_apply, KrausFamily.adjoint, KrausFamily.single,
      Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Fintype.sum_unique]
  | succ r ih => exact (ih (grid_injection hi S)).thenDo (hr.compare_link hi)

variable {a : J → Labels m r} {u : Net G J start B} {D : Companion G}
    {L : Pull Q (region S r start) (region S r B)}

theorem Corrects.mixed_mass [Nonempty Q] (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hk : ρ ≤ q) (hp : P.LocalRule (cut c ρ) k) (hd : P.Aligned D) (hu : Completed D u)
    (ha : ∀ j, Labels.Sparse k (a j))
    (hl : L ∈ (P.compile r u).response (flatten m r a)) (M : Act Q B B) :
    (L ((repeatedRead c v r B).adjoint.map M)).trace =
      (L 1).trace * (u.ideal.adjoint.map M).trace := by
  obtain ⟨_, o, w, hw, e⟩ := hu
  obtain ⟨N, hn, he⟩ := e.project hd a hl
  have hk' := he 1
  rw [expose_one] at hk'
  have hs := hc.pure_mass hr hk hp hw ha hn (expose o M)
  have hm : Link id o u.ideal w.ideal := e.extension.run _ _
  rwa [hr.repeated_link r (visible_injection e), he, hk', hm, expose_id] at hs

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
