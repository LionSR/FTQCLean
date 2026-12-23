/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Basis.Cost
import FTQCLean.FT.AharonovBenOr.Network.Response.JointThreshold

/-!
# Law on the actual input-to-output experiment

The supplied state is a normalized computational basis word repeated
through the site tree. A mark on the ensuing physical trajectory is
charged once, even when the simultaneous fault is not a product.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open PhysicalClock

namespace Entrance

variable (P : Book G S m) (L R : Reader G S m) [Nonempty S] [Nonempty A] [Nonempty B]

open scoped ComplexOrder

omit [Nonempty A] in
theorem density_psd (x : Wire A Q) : (density x).PosSemidef :=
  (prepare x).map_posSemidef Matrix.PosSemidef.one

omit [Nonempty A] [Nonempty B] in
theorem expected_dist [Fintype O] [DecidableEq O] (u : Net G J A B)
    (a : Wire A Q) (f : Wire B Q → O) : IsProbDist (expected u a f) := by
  refine SupportedChannel.born_dist _ (u.ideal.map_posSemidef (density_psd _)) ?_
  rw [KrausFamily.trace_map u.ideal_tp, density_trace, Complex.one_re]

variable [Fintype J] [DecidableEq J] [DecidableEq O]

abbrev Joint (r : ℕ) (u : Net G J A B) (ht : (executed P L R r u).Timed)
    (F : Finset (Occurrence P L R r u)) :=
  (fullTimeline P L R r u ht).Noise (flags P L R u F)

def conditional (r : ℕ) (u : Net G J A B) (ht : (executed P L R r u).Timed)
    (a : Wire A Q) (f : Wire B Q → O)
    (F : Finset (Occurrence P L R r u)) (d : Joint P L R r u ht F) : O → ℝ :=
  SupportedChannel.born (f ∘ R.ballot r B)
    (((fullTimeline P L R r u ht).operate (flags P L R u F) d).map (density (repetition S r a)))

theorem conditional_dist [Fintype O] (r : ℕ) (u : Net G J A B)
    (ht : (executed P L R r u).Timed) (a : Wire A Q) (f : Wire B Q → O)
    (F : Finset (Occurrence P L R r u)) (d : Joint P L R r u ht F) :
    IsProbDist (conditional P L R r u ht a f F d) := by
  let M := (fullTimeline P L R r u ht).operate (flags P L R u F) d
  have hm : M.IsTP := (fullTimeline P L R r u ht).operate_tp (flags P L R u F) d
  refine SupportedChannel.born_dist _ (M.map_posSemidef (density_psd _)) ?_
  rw [KrausFamily.trace_map hm, density_trace, Complex.one_re]

theorem conditional_eq [Finite O] {D : Companion G} (l : P.LocalRule c.cut k)
    (hc : c.Margin) (hl : L.Writes c k) (hr : R.Correct c k) (hp : P.Aligned D)
    (u : Net G J A B) (hu : Completed D (front u))
    (ht : (executed P L R r u).Timed) (a : Wire A Q) (f : Wire B Q → O)
    (F : Finset (Occurrence P L R r u)) (d : Joint P L R r u ht F)
    (hg : coarse (locate P L R r u) k F = ∅) :
    conditional P L R r u ht a f F d = expected u a f := by
  rw [← expected_front u]
  exact sparse_joint l hc hl hr hp hu (initial J A B) (final J A B) a f
    ((classified _).mp hg) ht d

def mixture {Ω : Type} [Fintype Ω] (r : ℕ) (u : Net G J A B)
    (ht : (executed P L R r u).Timed) (a : Wire A Q) (f : Wire B Q → O)
    (law : FaultRecordLaw (Occurrence P L R r u) Ω)
    (d : ∀ F : Finset (Occurrence P L R r u), Ω → Joint P L R r u ht F) : O → ℝ :=
  mix law fun x => conditional P L R r u ht a f x.1 (d x.1 x.2)

def Accuracy [Fintype O] (r : ℕ) (u : Net G J A B)
    (ht : (executed P L R r u).Timed) (a : Wire A Q) (f : Wire B Q → O)
    (q ε : ℝ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (law : FaultRecordLaw (Occurrence P L R r u) Ω),
    (∀ i, law.rates i ≤ q) →
    ∀ d, IsProbDist (mixture P L R r u ht a f law d) ∧
      statDist (mixture P L R r u ht a f law d) (expected u a f) ≤ ε

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
