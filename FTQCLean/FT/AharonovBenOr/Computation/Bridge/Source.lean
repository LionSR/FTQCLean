/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bridge.Guarantee

/-!
# Local approximations transfer the bound to the original source
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Transit

open Selector PhysicalClock SupportedChannel

open Seam

variable {c : Code Q S} {v : Script H S S} {P : Book G S m} {R : Reader G S m}
    {E : Ports}

open Target

variable {W : SetUp Q} {Y : Alphabet T} {ε μ : ℝ} {g : Adapter Q (words E T)}
    {a : Adapter T (words X Q)} {Z : Installation W S H}
    {h : Definition20 (alphabet W) W S q ℓ}

open Launch

variable {D : Backend Z g Y} {V : Alphabet T} {u : Net V J A B}

theorem numbered [Fintype J] (a : Adapter T (words X Q)) (hu : u.Numbered) :
    (a.expand u).Numbered := by
  constructor
  · rw [a.events]
    exact hu.once
  rw [a.events]
  exact hu.covered

variable [Nonempty S] [Nonempty A] [Nonempty B] [Nonempty X] [Fintype J]
    {L : Implementation (symbols (a.gates V) W.blank) (alphabet W).clocked s}

theorem execute (hz : Z.Ready h) (hg : V.Bounded k) (hn : u.Numbered)
    (ht : u.Timed) (he : 0 < ε) (hs : L.Fits t w)
    (ha : L.Approximates (perGate (k * Fintype.card X) (a.expand u).events.length ε))
    (z : Seam.Panel Y A B) :
    let r := depth 1 (Fintype.card (((Launch.Labels (grid A X) J) × Fin s) ⊕ grid B X))
      (precision ε)
    let i := L.expand (first (a.gates V) J W.blank (grid A X))
    let j := L.expand (rest W.blank (a.expand u))
    OnHardware D a r i j z → Costed D r i j z ∧ Simulates z u D.threshold ε := by
  intro r i j hz'
  have hu := numbered a hn
  have ho := hs.nodup _ (program_once W.blank (a.expand u) hu.once)
  have hc := hs.timed_expand _ (program_timed W.blank _ ((a.timed u).mpr ht))
  obtain ⟨hcost, hh⟩ := OnHardware.guarantee i j hz ho hc he hz'
  refine ⟨hcost, fun b O _ _ f => ?_⟩
  have hh' := translated_error (a.bounded hg) hu hs ha he (a.load b) (f ∘ a.read)
  rw [a.expected] at hh'
  exact (hh b O f).transfer hh' (by linarith)

end Transit

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
