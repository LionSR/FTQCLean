/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.RepeatedInput.RepeatedMixedThreshold
import FTQCLean.FT.AharonovBenOr.Threshold.Backend.Variation
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.SourceWidth

/-!
# The universal threshold with external qudit repetitions

A fixed alphabet, clock and readout serve both noise models.
The input to the physical schedule uses only copies of individual
letters, including when the local dimension exceeds seventeen.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

noncomputable section

variable {I J : Type}

open PhysicalClock

namespace Thirteen

attribute [local instance] prime
local instance rcqudit2316Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17

local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity

def ports (T : Ports) (r : ℕ) (A : Ports) :=
  grid (LevelReduction.region Sites r (grid A T)) Q₁

theorem ports_size (T : Ports) (r : ℕ) (A : Ports) :
    Fintype.card (ports T r A) = Fintype.card A * Fintype.card T * 13 ^ r * 17 := by
  rw [ports, grid_card, Entrance.region_count, grid_card,
    show Fintype.card Sites = 13 by decide]
  have ht : Fintype.card (fieldPorts 17) = 17 := ZMod.card _
  rw [ht]

def readQudits {T : Ports} (g : Adapter Q₁ (words Q₁ T)) (a : Adapter T (words T Q₁))
    (r : ℕ) (B : Ports) :
    LevelReduction.Wire (ports T r B) T → LevelReduction.Wire B T :=
  a.read ∘ sourceDecoder.ballot r (grid B T) ∘ g.read

theorem theorem14_qudits {T : Ports} (K W : Target.SetUp T) (hk : K.Valid) (hw : W.Valid) :
    ∃ (g : Adapter Q₁ (words Q₁ T)) (a : Adapter T (words T Q₁))
      (q : ℝ) (C : Entrance.Budget), 0 < q ∧
      ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B), u.Timed →
      ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows (Target.alphabet W) I (ports T r A) (ports T r B)),
        z.net.events.Nodup ∧ z.net.Timed ∧ C.Holds u z.net (Fintype.card A) ε ∧
        ∀ (x : LevelReduction.Wire A T) (O : Type) [Fintype O] [DecidableEq O]
          (f : LevelReduction.Wire B T → O),
        (∀ (Ω : Type) [Fintype Ω] (p : FaultRecordLaw z.net.Live Ω),
          (∀ i, p.rates i ≤ q) → ∀ d : ∀ F, Ω → z.Fault F,
          let out := z.law (Entrance.copies Sites T Q₁ r x) (f ∘ readQudits g a r B) p d
          IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε) ∧
        (∀ η : ℝ, 0 ≤ η → η < q →
          ∀ d : PostGate (Target.alphabet W) I, d.Within η →
          let out := z.net.noisy d.after (Entrance.density (Entrance.copies Sites T Q₁ r x))
            (f ∘ readQudits g a r B)
          IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε) := by
  obtain ⟨g, a, q, hq, hs⟩ := repeated_mixed _ (Alphabet.universal_target hw)
  obtain ⟨C, hall⟩ := hs (Fintype.card K.arity)
  refine ⟨g, a, q, C, hq, ?_⟩
  intro J A B u ht ε he
  obtain ⟨hA, hB⟩ := Target.source_ports hk u
  obtain ⟨r, I, z, hn, ht', hc, hz⟩ :=
    hall _ (Target.source_bounded hk) J A B u ht ε he
  rw [(Target.source_width u).1] at hc
  refine ⟨r, I, z, hn, ht', hc, ?_⟩
  intro x O _ _ f
  obtain ⟨hs, hd⟩ := hz x O f
  exact ⟨fun _ _ => hs.recorded, fun _ => hd.physical⟩


end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
