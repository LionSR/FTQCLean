/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Quantum.Trim
import FTQCLean.FT.AharonovBenOr.Network.Response.CompressBoth

/-!
# Comparison on the full logical operator space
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

open PhysicalClock SignedClock RecordChronology

variable [DecidableEq J] [Fintype J] {u : Net G J A B} {p : J → Bool}

variable [Nonempty Q] {t : Chain m w r (univ : Finset J)}
    {F : Finset (J × Address m r)}

theorem Trimmed.pure (h : Trimmed c v P u p t) (hu : u.Simple) (hF : t.project F = ∅)
    {K : Pull Q (region S r A) (region S r B)}
    (hk : K ∈ LevelReduction.cross ((P.compile r u).path
      (retain (scope m r p) (flatten m r (marks F))))) :
    ∃ z : ℂ, (repeatedEncode c r A).adjoint.map.comp
      (K.comp (repeatedRead c v r B).adjoint.map) = z • u.ideal.adjoint.map := by
  refine cross_pure u.ideal u.ideal_tp (Classical.arbitrary Q) u.ideal_mem (u.simple_thin hu)
    (cross_enclose _ _ ?_ hk)
  intro M hm i j
  have hh := h F M hm i j
  have he : retain p (bits (t.project F)) = fun _ => false := by
    funext j
    simp [retain, hF, bits]
  rwa [he] at hh

omit [DecidableEq J] [Fintype J] [Nonempty Q] in
theorem enclosed_scope (P : Book G S m) (hu : ∀ i ∈ u.events, p i) (r : ℕ) :
    ∀ i ∈ (P.compile r u).events, scope m r p i := by
  induction r generalizing J A B with
  | zero => exact hu
  | succ r ih =>
    exact ih (u := P.grow u) (p := child p) (fun i hi => hu _ (P.parent_mem u i hi))

def Logical (c : Code Q S) (v : Script H S S) (P : Book G S m)
    (u : Net G J A B) (t : Chain m w r (univ : Finset J)) :=
  ∀ F, t.project F = ∅ → ∀ K : Device Q (region S r A) (region S r B), K.IsTP →
    Admitted (P.compile r u) (flatten m r (marks F)) K →
      ∀ M : Act Q B B, (repeatedEncode c r A).adjoint.map
        (K.adjoint.map ((repeatedRead c v r B).adjoint.map M)) = u.ideal.adjoint.map M

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
