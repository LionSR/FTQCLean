/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Raw.Schedule
import FTQCLean.FT.AharonovBenOr.Printer.File.Mixed
import FTQCLean.FT.AharonovBenOr.Threshold.RepeatedInput.RepeatedQuditThreshold

/-!
# Connecting the raw hardware file to the actual repeated-input simulation
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

noncomputable section

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

variable {I J O : Type} {A B : Ports} {r : ℕ} {ε μ : ℝ}

namespace Thirteen

attribute [local instance] prime
local instance rawSites : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single

open Turing CircuitCode PhysicalClock

local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity

variable {T : Ports} {K W : Alphabet T} {w d k : ℕ}

variable [Nonempty T] [Nonempty A] [Nonempty B]
    (a : Adapter T (words T Q₁)) (g : Adapter Q₁ (words Q₁ T))
    (R : Bank (a.gates K) G₁ w d)

theorem raw_simulation (u : Net K J A B) (ht : u.Timed) (k : ℕ) :
    let c := offset w d
    Entrance.Simulation sourceBook sourceLoader sourceDecoder (a.expand u)
      (translated a R c u k) (work w d) d frame.machineTime synchronized.capacity
      (rounds c k u.events.length) sourceRate sourceLimit (reserve c k u.events.length) := by
  let c := offset w d
  let e := reserve c k u.events.length
  let v := translated a R c u k
  have he : 0 < e := reserve_pos _ _ _
  have hm : min e 1 = e := reserve_one _ _ _
  have hv := front_estimate a R c u ht k
  have ht' : Entrance.Translation (a.expand u) v (work w d) d (min e 1) := by
    rw [hm]
    exact hv
  have hp : 0 < min e 1 := by rwa [hm]
  obtain ⟨hc, _, hj⟩ := frame.full_stochastic positive radius Thirteen.single v
    hv.numbered hv.timed (show 0 < min e 1 / 2 / 2 by positivity)
  obtain ⟨_, _, _, hl⟩ := frame.full_coherent positive radius Thirteen.single v
    hv.numbered hv.timed (show 0 < min e 1 / 2 by positivity)
  have hs := Entrance.simulation sourceBook sourceLoader sourceDecoder he ht'
    (frame.boundary_pos positive radius Thirteen.single) frame.machineTime_pos
    synchronized.capacity_pos hc hj hl
  have hd : rounds c k u.events.length = depth 1 (Entrance.volume v) (min e 1 / 2 / 2) := by
    rw [hm]
    exact front_depth a R (polynomial_small 17) u ht k
  rw [← hd] at hs
  exact hs

/-- Retain the equality operation used by the occupancy ledger. -/
def rawPorts {I : Type} {inst : DecidableEq I} [Fintype I] {C D : Ports}
    {u : Net K J A B} {z : Rows W I C D}
    {s : LevelReduction.Wire A T → LevelReduction.Wire C T}
    {f : LevelReduction.Wire D T → LevelReduction.Wire B T}
    {w d a b c g h j l n : ℕ} {q ε : ℝ}
    (_ : @Entrance.JointCompiled T A B C D K J T W I inst
      u z s f w d a b c g h j l n q ε) : Ports :=
  @Ports.of I _ inst

theorem raw_deployment (Y : JointBackend (InputMap.alphabet (g.gates G₁)) W Count)
    (u : Net K J A B) (ht : u.Timed) (k : ℕ) :
    let c := offset w d
    let r := rounds c k u.events.length
    let ε := reserve c k u.events.length
    ∃ (I : Ports) (z : Rows W I (ports T r A) (ports T r B)) (p : CircuitCode.Wiring W),
      p.Parses (rawFile a g R sourceBook sourceLoader sourceDecoder Y.compiler c (query u k)) ∧
      Indexed z.net (hardwareOrder T Sites Q₁ r A) (hardwareOrder T Sites Q₁ r B) p ∧
      Entrance.JointCompiled u z (Entrance.copies Sites T Q₁ r) (readQudits g a r B)
        (work w d) d (Fintype.card Sites) Count Period Storage
        (Fintype.card T * Fintype.card Q₁) Y.slots Y.ticks
        (Fintype.card T * (Fintype.card Q₁ * Y.width)) Y.threshold ε := by
  let c := offset w d
  let r := rounds c k u.events.length
  have hv := raw_simulation a R u ht k
  let z := g.expand (protectedNet a R sourceBook sourceLoader sourceDecoder c u k)
  let e := Y.clock (z.primeInputs (Entrance.selection Sites r A a g))
    ((Net.prime_timed _ _).mpr ((g.timed _).mpr hv.clock))
    (by rw [Net.prime_events, g.events]; exact hv.packed.once)
  have hz := hv.deploy_copies (c := polynomialCoding frame positive radius)
    (frame.full_rule positive radius Thirteen.single) (frame.polynomial_margin positive radius)
    (frame.full_writes positive radius Thirteen.single)
    (frame.full_correct positive radius Thirteen.single)
    (frame.full_aligned positive radius Thirteen.single) (polynomial_complete _)
    (reserve_pos _ _ _) Y e
  let U := rawPorts hz
  have hn : (e.rows.net.events : List U).Nodup := by
    obtain ⟨hn, _⟩ := hz
    exact hn
  obtain ⟨p, hp, hi⟩ := raw_scheduled a g R sourceBook sourceLoader sourceDecoder
    Y.compiler c Y.schedule u k e hn
  exact ⟨U, e.rows, p, hp, hi, hz⟩

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
