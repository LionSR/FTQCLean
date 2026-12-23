/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.ReplacementComplete
import FTQCLean.FT.AharonovBenOr.Threshold.RepeatedInput.RepeatedQuditThreshold

/-!
# Mixed-arity presentations on finite hardware

A family of native gates may realize each unitary of the universal
set by a bounded timed program. This allows different arities and
inverse words without treating the constituent locations as clean.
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
local instance btcss1835Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17

local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity

theorem theorem14_native {T : Ports} {m k : ℕ} (K W : Target.SetUp T)
    (hk : K.Valid) (hw : W.Valid) (H : Alphabet T)
    (h : H.Replaces (Target.alphabet W) m k) (ht : m ≤ k) (hp : 0 < k) (hs : H.Pulses) :
    ∃ (g : Adapter Q₁ (words Q₁ T)) (a : Adapter T (words T Q₁))
      (q : ℝ) (C : Entrance.Budget), 0 < q ∧
      ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B), u.Timed →
      ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows H I (ports T r A) (ports T r B)),
        z.net.events.Nodup ∧ z.net.Timed ∧ C.Holds u z.net (Fintype.card A) ε ∧
        ∀ (x : LevelReduction.Wire A T) (O : Type) [Fintype O] [DecidableEq O]
          (f : LevelReduction.Wire B T → O),
        (∀ (Ω : Type) [Fintype Ω] (p : FaultRecordLaw z.net.Live Ω),
          (∀ i, p.rates i ≤ q) → ∀ d : ∀ F, Ω → z.Fault F,
          let out := z.law (Entrance.copies Sites T Q₁ r x) (f ∘ readQudits g a r B) p d
          IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε) ∧
        (∀ η : ℝ, 0 ≤ η → η < q →
          ∀ d : PostGate H I, d.Within η →
          let out := z.net.noisy d.after (Entrance.density (Entrance.copies Sites T Q₁ r x))
            (f ∘ readQudits g a r B)
          IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε) := by
  obtain ⟨g, a, q, hq, hs⟩ := repeated_mixed_of_complete H hw.alphabet_size
    (h.complete ht hp hs (Target.complete W hw))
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
