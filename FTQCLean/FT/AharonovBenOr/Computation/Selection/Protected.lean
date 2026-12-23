/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selection.Installation

/-!
# Deploy the supplied code on both sides of the physical selector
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

def Installation.Cost (Z : Installation W S H) (r : ℕ)
    (u : Net (alphabet W).clocked J start (grid Q A))
    (p : Net (alphabet W).clocked J (grid Q A) B) (z : Panel H A B) :=
  selectionCost S r Z.code.slots Z.code.period (max Z.code.width Z.code.reader.body.space)
    (Z.code.period + Z.code.reader.body.ticks) Z.device.slots Z.device.width Z.device.ticks u p z

theorem Installation.Ready.protect (hz : Z.Ready h) (hr : 0 < r)
    (hn : (u.thenDo p).events.Nodup) (ht : (u.thenDo p).Timed) :
    ∃ z : Panel H A B, Z.Cost r u p z ∧
      ∀ (b : Wire A Q) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O),
        z.Gives b f ((chosenRun u W.blank b p).expected f) Z.device.threshold
          (2 * amount Z.code.slots Z.width r (Fintype.card (J ⊕ B))) := by
  classical
  let P := Z.code.book
  let R := Z.code.reader
  obtain ⟨a, ha⟩ := terminal_body P R
    (Terminal.root (alphabet W).clocked (Release.leaf J B)) hr
  obtain ⟨ho, hz', _⟩ := prepare_cost P R r u p Z.code.schedule hn ht ha
  obtain ⟨h₁, h₂⟩ := before_timed P u p W.blank ho hz'
  let q := Z.device.clock _ h₂ h₁.once
  refine ⟨layout P R u p W.blank Z.device q,
    layout_cost P R u p W.blank Z.code.schedule hn ht ha Z.device q, ?_⟩
  intro b O _ _ f
  have hc := hz.1 _ _ _ (chosenRun u W.blank b p) hn ht r
  exact layout_report P R u p W.blank h.range (clocked_arity h.universal) hz.2 ho hz'
    ha Z.device q b f hc

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
