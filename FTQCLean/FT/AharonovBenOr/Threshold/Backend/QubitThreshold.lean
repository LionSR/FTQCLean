/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Backend.BinaryCompiler
import FTQCLean.FT.AharonovBenOr.Threshold.Backend.Variation

/-!
# One end-to-end simulation for probabilistic and general noise

The first conclusion allows any recorded locally stochastic law and
one arbitrary joint channel on the struck outputs of each tick.
The second uses the tensor product model of Section 8. The hardware
letters, waits, fresh blanks and discards are those of Section 9.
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
local instance jrjoint2822Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17

local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity


theorem theorem14_joint (K W : Target.SetUp bit) (hk : K.Valid) (hw : W.Valid) :
    ∃ (q : ℝ) (C : Entrance.Budget), 0 < q ∧
      ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B), u.Timed →
      ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows (Target.alphabet W) I (bundle r A) (bundle r B)),
        z.net.events.Nodup ∧ z.net.Timed ∧ C.Holds u z.net (Fintype.card A) ε ∧
        ∀ (x : LevelReduction.Wire A bit) (O : Type) [Fintype O] [DecidableEq O]
          (f : LevelReduction.Wire B bit → O),
        (∀ (Ω : Type) [Fintype Ω] (p : FaultRecordLaw z.net.Live Ω),
          (∀ i, p.rates i ≤ q) → ∀ d : ∀ F, Ω → z.Fault F,
          let out := z.law (supply r x) (f ∘ tallyBits r B) p d
          IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε) ∧
        (∀ η : ℝ, 0 ≤ η → η < q →
          ∀ d : PostGate (Target.alphabet W) I, d.Within η →
          let out := z.net.noisy d.after (Entrance.density (supply r x)) (f ∘ tallyBits r B)
          IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε) := by
  obtain ⟨q, hq, hs⟩ := joint_mixed W hw
  obtain ⟨C, hall⟩ := hs (Fintype.card K.arity)
  refine ⟨q, C, hq, ?_⟩
  intro J A B u ht ε he
  obtain ⟨hA, hB⟩ := Target.source_ports hk u
  obtain ⟨r, I, z, hn, ht', hc, hz⟩ :=
    hall _ (Target.source_bounded hk) J A B u ht ε he
  rw [(Target.source_width u).1] at hc
  refine ⟨r, I, z, hn, ht', hc, ?_⟩
  intro x O _ _ f
  obtain ⟨hs, hd⟩ := hz x O f
  exact ⟨fun _ _ => hs.recorded, fun _ => hd.physical⟩

/-- The probabilistic conclusion over the same universal letters with
the blank, discard and wait operations. No code supplied by the user
or assumed local correction criterion enters this theorem. -/
theorem theorem12_qubits (K : Target.SetUp bit) (hk : K.Valid) :
    ∃ (q : ℝ) (C : Entrance.Budget), 0 < q ∧
      ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B), u.Timed →
      ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows (Target.alphabet K) I (bundle r A) (bundle r B)),
        z.net.events.Nodup ∧ z.net.Timed ∧ C.Holds u z.net (Fintype.card A) ε ∧
        ∀ (x : LevelReduction.Wire A bit) (O : Type) [Fintype O] [DecidableEq O]
          (f : LevelReduction.Wire B bit → O),
        ∀ η : ℝ, 0 ≤ η → η ≤ 1 → η < q →
        ∀ d : ∀ F, z.Fault F,
          let out := z.sampled (supply r x) (f ∘ tallyBits r B) η d
          IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε := by
  obtain ⟨q, C, hq, hs⟩ := theorem14_joint K K hk hk
  refine ⟨q, C, hq, ?_⟩
  intro J A B u ht ε he
  obtain ⟨r, I, z, hn, ht', hc, hz⟩ := hs J A B u ht ε he
  refine ⟨r, I, z, hn, ht', hc, ?_⟩
  intro x O _ _ f η h₀ h₁ hr d
  dsimp only [Rows.sampled]
  rw [independent_eq h₀ h₁]
  exact (hz x O f).1 Unit (coins _ η h₀ h₁) (fun _ => hr.le) (fun F _ => d F)

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
