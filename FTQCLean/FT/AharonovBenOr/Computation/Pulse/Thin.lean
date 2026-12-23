/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Pulse.Scope
import FTQCLean.FT.AharonovBenOr.Computation.Input.Visible

/-!
# Projecting a clean retained circuit to the selected logical input
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {R : Reader G S m}

open Entrance

variable [DecidableEq J] [Fintype J] [Nonempty Q] [Nonempty S] [Nonempty A]
    {L : Reader G S m} {p : J → Bool} {e : A ↪ J} {y : Net G J A C}
    {t : Chain m w r (gates e)} {F : Finset (J × Address m r)}

theorem Loaded.thin (h : Loaded c v P L y e p t) (hy : y.Simple) (hF : t.project F = ∅)
    {N : Pull Q (region S r A) (region S r C)}
    (hn : N ∈ LevelReduction.cross ((Entrance.compile P L r e y).path
      (retain (scope m r p) (flatten m r (marks F))))) (x : Wire A Q) :
    ∃ z : ℂ, (prepare (repetition S r x)).adjoint.map.comp
      (N.comp (repeatedRead c v r C).adjoint.map) =
        z • (y.ideal.comp (prepare x)).adjoint.map := by
  refine cross_pure _ (y.ideal_tp.comp (prepare_tp _)) (Classical.arbitrary Q) ?_
    (source_thin y hy x) (cross_enclose _ _ ?_ hn)
  · intro i
    exact serial_mem (y.ideal_mem i.1) (own x _)
  intro M hm i _
  have hh := h F x M hm i
  have he : retain p (bits (t.project F)) = fun _ => false := by
    funext j
    simp [retain, hF, bits]
  rw [he] at hh
  exact hh

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
