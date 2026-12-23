/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bank.Layout

/-!
# Execute the original source with repeated inputs and a noisy readout
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Launch

open Selector PhysicalClock SupportedChannel

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

open Seam Target

variable {Z : Installation W S H} {h : Definition20 (alphabet W) W S q ℓ}

def Simulates (z : Seam.Panel H A B) (u : Net G J A B) (μ ε : ℝ) :=
  ∀ (b : Wire A Q) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O),
    z.Gives b f (Entrance.expected u b f) μ ε

variable [Nonempty S] [Nonempty A] [Nonempty B] [Fintype J] {u : Net G J A B}
    {L : Implementation (symbols G W.blank) (alphabet W).clocked s}

theorem execute (hz : Z.Ready h) (hg : G.Bounded k) (hn : u.Numbered)
    (ht : u.Timed) (he : 0 < ε) (hs : L.Fits t w)
    (ha : L.Approximates (perGate k u.events.length ε)) (z : Seam.Panel H A B) :
    let r := depth 1 (Fintype.card (((Labels A J) × Fin s) ⊕ B)) (precision ε)
    LaidOut Z r (L.expand (first G J W.blank A)) (L.expand (rest W.blank u)) z →
      Z.Cost r (L.expand (first G J W.blank A)) (L.expand (rest W.blank u)) z
      ∧ Simulates z u Z.device.threshold ε := by
  intro r hz'
  have ho := hs.nodup _ (program_once W.blank u hn.once)
  have hc := hs.timed_expand _ (program_timed W.blank u ht)
  obtain ⟨hcost, hh⟩ := LaidOut.guarantee _ _ hz ho hc he hz'
  refine ⟨hcost, fun b O _ _ f => ?_⟩
  exact (hh b O f).transfer (translated_error hg hn hs ha he b f) (by linarith)

end Launch

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
