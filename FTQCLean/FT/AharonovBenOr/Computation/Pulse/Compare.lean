/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Pulse.Thin

/-!
# A single comparison for both local replacements and joint fault records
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
    {L : Reader G S m} {p : J → Bool} {e : A ↪ J} {y : Net G J A C} {o : B → C}
    {t : Chain m w r (gates e)} {u : Net G J A B} {D : Companion G}

def Compares (c : Code Q S) (v : Script H S S) (P : Book G S m) (L : Reader G S m)
    (u : Net G J A B) (e : A ↪ J) (t : Chain m w r (gates e)) :=
  ∀ F, t.project F = ∅ →
    ∀ K : Device Q (region S r A) (region S r B), K.IsTP →
      Admitted (Entrance.compile P L r e u) (flatten m r (marks F)) K →
        ∀ (x : Wire A Q) (M : Act Q B B), (prepare (repetition S r x)).adjoint.map
          (K.adjoint.map ((repeatedRead c v r B).adjoint.map M)) =
          (prepare x).adjoint.map (u.ideal.adjoint.map M)

theorem Loaded.compare (h : Loaded c v P L y e p t) (hr : RecoveryRange c v)
    (hy : y.Simple) (hs : Shadow D id o u y) (ha : P.Aligned D)
    (hu : ∀ i ∈ u.events, p i) (he : ∀ i, p (e i)) :
    Compares c v P L u e t := by
  intro F hF K ht hk x M
  obtain ⟨N, hn, hh⟩ := (hk.restrict (paid_scope P L hu he r)).extend
    (compile_shadow hs ha e L r)
  obtain ⟨z, hz⟩ := h.thin hy hF hn x
  exact hr.normalize_shadow hs ht hh x hz M

omit [Nonempty Q] in
theorem Compares.born [DecidableEq O] (h : Compares c v P L u e t)
    {F : Finset (J × Address m r)} (hF : t.project F = ∅)
    {K : Device Q (region S r A) (region S r B)} (ht : K.IsTP)
    (hk : Admitted (Entrance.compile P L r e u) (flatten m r (marks F)) K)
    (x : Wire A Q) (f : Wire B Q → O) :
    SupportedChannel.born f ((repeatedRead c v r B).map
      (K.map (density (repetition S r x)))) = expected u x f := by
  rw [expected, density, density, ← KrausFamily.map_comp, ← KrausFamily.map_comp,
    ← KrausFamily.map_comp]
  funext z
  rw [SupportedChannel.born, SupportedChannel.born, trace_dual, trace_dual, pull_comp,
    pull_comp, pull_comp, h F hF K ht hk x]

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
