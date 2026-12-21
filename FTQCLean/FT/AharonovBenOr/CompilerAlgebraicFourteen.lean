/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.CompilerAlgebraicDeployment

/-!
# Universal compilation with a bit-machine approximation step

The fixed clock protects the very circuit written by the machine.
The classical time estimate ends at the field translation. Physical
charges include the entire repeated input and the final hardware.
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
local instance jrjoint2945Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17

local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity


open Turing CircuitCode FinitePrecision.BitTime

def physicalAccuracy {T A B : Ports} {H : Alphabet T} [DecidableEq I]
    (z : Rows H I A B) (x : LevelReduction.Wire A T)
    {O : Type} [Fintype O] [DecidableEq O] (f : LevelReduction.Wire B T → O)
    (ideal : O → ℝ) (q ε : ℝ) :=
  (∀ (Ω : Type) [Fintype Ω] (p : FaultRecordLaw z.net.Live Ω),
    (∀ i, p.rates i ≤ q) → ∀ d : ∀ F, Ω → z.Fault F,
    let out := z.law x f p d
    IsProbDist out ∧ Entrance.variation out ideal ≤ ε) ∧
  (∀ η : ℝ, 0 ≤ η → η < q →
    ∀ d : PostGate H I, d.Within η →
    let out := z.net.noisy d.after (Entrance.density x) f
    IsProbDist out ∧ Entrance.variation out ideal ≤ ε)

theorem theorem14_printed {T : Ports} [Nonempty T] (W : Target.SetUp T) (hw : W.Valid) :
    ∃ (g : Adapter Q₁ (words Q₁ T)) (a : Adapter T (words T Q₁))
      (Y : JointBackend (InputMap.alphabet (g.gates G₁)) (Target.alphabet W) Count),
      0 < Y.threshold ∧
      ∀ (K : Target.SetUp T), K.Valid → K.letters.Finite →
        FinitePrecision.AlgebraicSet K.letters →
      ∃ (s : (a.gates (Target.source K)).Symbol → Bits) (b : (polynomialAlphabet 17).Symbol → Bits)
        (w d : ℕ) (M : FinitePrecision.BitTime.Block) (p : Polynomial ℕ) (C : Entrance.Budget),
        Function.Injective (job s) ∧ Function.Injective (file b) ∧ 0 < w ∧
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B]
        (u : Net (Target.source K) J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (I : Ports) (v : Net G₁ I (grid A T) (grid B T)) (r : ℕ)
        (h : Entrance.Simulation sourceBook sourceLoader sourceDecoder (a.expand u)
          v w d frame.machineTime synchronized.capacity r sourceRate sourceLimit (ε / 2)),
        let z := launched g a Y u v h
        let k := localBits u.events.length (min (ε / 2) 1)
        (k : ℝ) ≤ 28 * Entrance.logSize u.events.length ε ∧
        Nonempty (TM2OutputsInTime M.bundle (job s (k, encode (a.expand u)))
          (some (file b (encode v)))
          (p.eval (2 * k + 1 + (file s (encode (a.expand u))).length))) ∧
        z.net.events.Nodup ∧ z.net.Timed ∧ C.Holds u z.net (Fintype.card A) ε ∧
        ∀ (x : LevelReduction.Wire A T) (O : Type) [Fintype O] [DecidableEq O]
          (f : LevelReduction.Wire B T → O),
        physicalAccuracy z (Entrance.copies Sites T Q₁ r x) (f ∘ readQudits g a r B)
          (Entrance.expected u x f) Y.threshold ε := by
  have hu := Alphabet.universal_target hw
  obtain ⟨g, a, Y, hq, hs⟩ := printed_mixed _ hu.dimension hu.complete
  refine ⟨g, a, Y, hq, fun K hk hf ha => ?_⟩
  let := source_finite hf
  obtain ⟨s, b, w, d, M, p, C, hi, hj, h₀, hall⟩ := hs _ (source_valid hk ha)
  refine ⟨s, b, w, d, M, p, C, hi, hj, h₀, ?_⟩
  intro J A B _ _ u ht ε he
  obtain ⟨I, v, r, h, hk, hm, hn, ht', hc, hz⟩ := hall J A B u ht ε he
  rw [(Target.source_width u).1] at hc
  refine ⟨I, v, r, h, hk, hm, hn, ht', hc, ?_⟩
  intro x O _ _ f
  obtain ⟨hs, hd⟩ := hz x O f
  exact ⟨fun _ _ => hs.recorded, fun _ => hd.physical⟩

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
