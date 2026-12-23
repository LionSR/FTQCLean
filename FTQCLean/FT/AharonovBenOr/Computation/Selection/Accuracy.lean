/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selection.Protected
import FTQCLean.FT.AharonovBenOr.Computation.Exposure.Precision

/-!
# Select the depth from program volume and requested accuracy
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

open Selector Target

variable [Nonempty S] [Nonempty A] [Nonempty B] [Fintype J]
    {h : Definition20 (alphabet W) W S q ℓ} {Z : Installation W S H}
    (u : Net (alphabet W).clocked J start (grid Q A))
    (p : Net (alphabet W).clocked J (grid Q A) B)

omit [Nonempty S] [Nonempty A] [Nonempty B] [Fintype J] in
theorem Panel.Gives.transfer {z : Panel H A B} [Fintype O] [DecidableEq O]
    {y : Wire A Q} {f : Wire B Q → O} {p p' : O → ℝ} {μ ε δ η : ℝ}
    (hh : z.Gives y f p μ ε) (hp : statDist p p' ≤ δ) (he : ε + δ ≤ η) :
    z.Gives y f p' μ η := by
  refine ⟨?_, hh.2.transfer hp he⟩
  intro Ω _ l hl d
  obtain ⟨ho, hs⟩ := hh.1 Ω l hl d
  exact ⟨ho, (statDist_triangle _ p _).trans ((add_le_add hs hp).trans he)⟩

theorem Installation.Ready.at_depth (hz : Z.Ready h)
    (hn : (u.thenDo p).events.Nodup) (ht : (u.thenDo p).Timed) {ε : ℝ} (he : 0 < ε) :
    let r := PhysicalClock.depth 1 (Fintype.card (J ⊕ B)) (precision ε)
    ∃ z : Panel H A B, Z.Cost r u p z ∧
      ∀ (b : Wire A Q) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O),
        z.Gives b f ((chosenRun u W.blank b p).expected f) Z.device.threshold (ε / 2) := by
  intro r
  have hr : 0 < r := Nat.succ_pos _
  obtain ⟨z, hc, hh⟩ := hz.protect u p hr hn ht
  refine ⟨z, hc, fun y O _ _ f => ?_⟩
  have hb := amount_at_depth Z.code.slots Z.width (Fintype.card (J ⊕ B)) he
  refine (hh y O f).transfer (δ := 0) ?_ (by rwa [add_zero])
  simp [statDist]

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
