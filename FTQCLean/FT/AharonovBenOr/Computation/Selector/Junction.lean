/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selector.Coherence

/-!
# Reducing a physical junction to wiring and marked last gates
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Selector

open Stored

variable {x a : Q}

variable {u : Net G J C (grid Q S)} {d' : Hardware G J} {h : J → Bool}
    {p : S → Bool} {b : Wire S Q} {y : Wire A Q}
    {U : Space Q S A} {V : Space Q (grid Q S) (grid (side one Q) S)}

def junction (control : Net H I A S) (prep : Net H I C (grid Q S))
    (pick : Net H I (grid (side one Q) S) (grid Q S)) :=
  (control.both prep).thenDo (pick.wires (connect Q S) (.refl _))

theorem junction_full
    {control : Net H I A S} {prep : Net H I C (grid Q S)}
    {pick : Net H I (grid (side one Q) S) (grid Q S)} {mask : I → Bool}
    (hu : Signal y b p (control.path mask)) (hv : Acts x b p (pick.path mask))
    (hp : ∀ i, u.struck h i = false → p i.2 = false)
    (hs : prep.full (H.intact _) mask ≤ u.full d' h) :
    (junction control prep pick).full (H.intact _) mask ≤
      ((selected x b u).full d' h).comap (cascade (atWords C y y)) := by
  apply paired_le
  intro L hl R hr
  obtain ⟨N, hn, rfl⟩ := hr
  have he : (control.both prep).full (H.intact _) mask ≤
      (((selected x b u).full d' h).comap (cascade (atWords C y y))).comap
        (cascade.flip (realign (connect Q S) (.refl _) N)) := by
    apply paired_le
    intro M hm K hk
    exact physical_terms hu hv hp (control.full_le _ hm) (hs hk) (pick.full_le _ hn)
  exact he hl

end Selector

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
