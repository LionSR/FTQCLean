/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Interface.OpenHardware

/-!
# The hardware channel contract fixes the rate before the source type
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Seam

-- A change to a one-word interface cannot encode two different symbols.
example [Nontrivial Q] : ¬Nonempty (Adapter Q (words start T)) := by
  rintro ⟨a⟩
  obtain ⟨x, y, h⟩ := exists_pair_ne Q
  apply h
  apply a.embed.injective
  funext i
  exact Empty.elim i

example [DecidableEq I] {W : Alphabet T} {z : Rows W I C F}
    {E : KrausFamily (Wire A Q) (Wire C T)} {D : KrausFamily (Wire F T) (Wire B Q)}
    {u : Net G J A B} {μ ε : ℝ} (h : Implemented E D z u μ ε) :
    E.IsTP ∧ D.IsTP ∧ z.net.Timed ∧ z.net.events.Nodup :=
  ⟨h.encoder, h.decoder, h.timed, h.once⟩

example [DecidableEq I] {W : Alphabet T} {z : Rows W I C F}
    {E : KrausFamily (Wire A Q) (Wire C T)} {D : KrausFamily (Wire F T) (Wire B Q)}
    {u : Net G J A B} {μ ε : ℝ} (h : Implemented E D z u μ ε)
    (d : Hardware W I) (hd : d.Close μ) :
    Diamond (bridgeMap E D (z.net.run (fun _ => true) d).map - u.ideal.map) ε :=
  h.coherent d hd

#check Complete.transport
#check Respects.joint_bound
#check Respects.local_bound
#check Respects.transfer
#check digit_source
#check coding_respects
#check two_dimensions
#check TwoBlockSumBoundary.PolynomialFrame.Thirteen.theorem14_open_hardware

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
