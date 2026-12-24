/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Printing.TheoremSeven
import FTQCLean.FT.AharonovBenOr.Threshold.RepeatedInput.Threshold

/-!
# Printed input of the recursive threshold

Mixed algebraic sources on one universal hardware clock, and the classical running time up to the
input of recursive protection.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

noncomputable section

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets
open Turing CircuitCode

variable {I J : Type}

open PhysicalClock

namespace Thirteen

attribute [local instance] prime

/-!
## The very same printed field translation feeds both checked noise models

The output of the machine here is the pre-protection translation.
The theorem states the physical bounds and noisy execution on the
recursive protection of this exact output.
-/

section

local instance algSites : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17

variable {K : Alphabet (fieldPorts 17)} {w d : ℕ} {A B : Ports}

theorem protect_printed [Nonempty A] [Nonempty B] (R : Bank K G₁ w d)
    (u : Net K J A B) (ht : u.Timed) {ε : ℝ} (hp : 0 < ε) :
    ∃ (I : Ports) (v : Net G₁ I A B) (r : ℕ),
      R.run (localBits u.events.length (min ε 1), encode u) = encode v ∧
      Entrance.Simulation sourceBook sourceLoader sourceDecoder u v (work w d) d
        frame.machineTime synchronized.capacity r sourceRate sourceLimit ε := by
  have he : 0 < min ε 1 := lt_min hp zero_lt_one
  obtain ⟨I, v, hv, hv'⟩ := R.entrance u ht he
  obtain ⟨hc, _, hj⟩ := frame.full_stochastic positive radius Thirteen.single v
    hv.numbered hv.timed (show 0 < min ε 1 / 2 / 2 by positivity)
  obtain ⟨_, _, _, hl⟩ := frame.full_coherent positive radius Thirteen.single v
    hv.numbered hv.timed (show 0 < min ε 1 / 2 by positivity)
  exact ⟨I, v, _, hv', Entrance.simulation sourceBook sourceLoader sourceDecoder hp hv
    (frame.boundary_pos positive radius Thirteen.single) frame.machineTime_pos
    synchronized.capacity_pos hc hj hl⟩

end

/-!
## Classical running time up to the input of recursive protection
-/

section

attribute [local instance] algSites
attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17

open FinitePrecision.BitTime

variable {K : Alphabet (fieldPorts 17)}

theorem printed_threshold [Finite K.Symbol] (hk : Source K) :
    0 < sourceRate ∧ 0 < sourceLimit ∧
    ∃ (a : K.Symbol → Bits) (b : (polynomialAlphabet 17).Symbol → Bits) (w d : ℕ)
      (M : FinitePrecision.BitTime.Block) (p : Polynomial ℕ),
      Function.Injective (job a) ∧ Function.Injective (file b) ∧ 0 < w ∧
      ∀ {J : Type} {A B : Ports} [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (I : Ports) (v : Net G₁ I A B) (r : ℕ),
        Entrance.Simulation sourceBook sourceLoader sourceDecoder u v w d frame.machineTime
          synchronized.capacity r sourceRate sourceLimit ε ∧
        let k := localBits u.events.length (min ε 1)
        (k : ℝ) ≤ 14 * Entrance.logSize u.events.length ε ∧
        Nonempty (TM2OutputsInTime M.bundle (job a (k, encode u))
          (some (file b (encode v))) (p.eval (2 * k + 1 + (file a (encode u)).length))) := by
  let := Fintype.ofFinite K.Symbol
  let e := Fintype.equivFin K.Symbol
  let f := Fintype.equivFin (polynomialAlphabet 17).Symbol
  obtain ⟨w, d, hw, ⟨R⟩⟩ := build_bank hk realizes_field
  obtain ⟨M, p, h⟩ := (R.run_fast e (symbol f)).budget (FinitePrecision.BitTime.Bound.same _)
  refine ⟨sourceRate_pos, sourceLimit_pos, symbol e, symbol f, work w d, d, M, p,
    job_inj (symbol_inj e), file_inj (symbol_inj f), hw.trans_le (work_le _ _), ?_⟩
  intro J A B _ _ u ht ε hp
  obtain ⟨I, v, r, he, hv⟩ := protect_printed R u ht hp
  refine ⟨I, v, r, hv, bits_bound u.events_pos hp, ?_⟩
  have hm := h (localBits u.events.length (min ε 1), encode u)
  rw [he] at hm
  simpa only [FinitePrecision.BitTime.length, job, both, pair_length, unary_length] using hm

end

end Thirteen

end

section

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

noncomputable section

variable {I J : Type}

open PhysicalClock

namespace Thirteen

attribute [local instance] prime

/-!
## The protected schedule for a bit-machine output

The first step remaps physical inputs inside the first gate on
each leg. The last step clocks the implementation with both noise
bounds. This definition fixes the rows without an existential
choice of a different schedule.
-/

section

local instance jrjoint1857Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity

open Turing CircuitCode FinitePrecision.BitTime

variable {T : Ports} {K W : Alphabet T} {A B I' : Ports} {w d r : ℕ} {ε : ℝ}

def launched [Nonempty A] [Nonempty B] [Nonempty T]
    (g : Adapter Q₁ (words Q₁ T)) (a : Adapter T (words T Q₁))
    (Y : JointBackend (InputMap.alphabet (g.gates G₁)) W Count)
    (u : Net K J A B) (v : Net G₁ I' (grid A T) (grid B T))
    (h : Entrance.Simulation sourceBook sourceLoader sourceDecoder (a.expand u)
      v w d frame.machineTime synchronized.capacity r sourceRate sourceLimit ε) :=
  let z := g.expand (Entrance.physical sourceBook sourceLoader sourceDecoder r v)
  (Y.clock (z.primeInputs (Entrance.selection Sites r A a g))
    ((Net.prime_timed _ _).mpr ((g.timed _).mpr h.clock))
    (by rw [Net.prime_events, g.events]; exact h.packed.once)).rows

theorem deployed [Nonempty A] [Nonempty B] [Nonempty T]
    (g : Adapter Q₁ (words Q₁ T)) (a : Adapter T (words T Q₁))
    (Y : JointBackend (InputMap.alphabet (g.gates G₁)) W Count)
    (u : Net K J A B) (v : Net G₁ I' (grid A T) (grid B T))
    (h : Entrance.Simulation sourceBook sourceLoader sourceDecoder (a.expand u)
      v w d frame.machineTime synchronized.capacity r sourceRate sourceLimit ε) (he : 0 < ε) :
    Entrance.JointCompiled u (launched g a Y u v h) (Entrance.copies Sites T Q₁ r)
      (readQudits g a r B) w d (Fintype.card Sites) Count Period Storage
      (Fintype.card T * Fintype.card Q₁) Y.slots Y.ticks
      (Fintype.card T * (Fintype.card Q₁ * Y.width)) Y.threshold ε := by
  unfold launched readQudits
  exact h.deploy_copies (c := polynomialCoding frame positive radius)
    (frame.full_rule positive radius Thirteen.single) (frame.polynomial_margin positive radius)
    (frame.full_writes positive radius Thirteen.single)
    (frame.full_correct positive radius Thirteen.single)
    (frame.full_aligned positive radius Thirteen.single) (polynomial_complete _) he Y _

end

/-!
## Mixed algebraic sources with one universal hardware clock

The positive hardware rate and the translation from protected
operations to physical rows are fixed before the choice of source.
A bit machine compiles the digit-expanded source to the field
circuit used by the recursive protection.
-/

section

local instance jrjoint2887Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity

open Turing CircuitCode FinitePrecision.BitTime

variable {T : Ports} [Nonempty T]

theorem printed_mixed (W : Alphabet T) (hn : Nontrivial T) (hw : Script.Complete W) :
    ∃ (g : Adapter Q₁ (words Q₁ T)) (a : Adapter T (words T Q₁))
      (Y : JointBackend (InputMap.alphabet (g.gates G₁)) W Count),
      0 < Y.threshold ∧
      ∀ (K : Alphabet T) [Finite K.Symbol], Source K →
      ∃ (s : (a.gates K).Symbol → Bits) (b : (polynomialAlphabet 17).Symbol → Bits)
        (w d : ℕ) (M : FinitePrecision.BitTime.Block) (p : Polynomial ℕ) (C : Entrance.Budget),
        Function.Injective (job s) ∧ Function.Injective (file b) ∧ 0 < w ∧
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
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
        z.net.events.Nodup ∧ z.net.Timed ∧ C.Holds u z.net u.space ε ∧
        ∀ (x : LevelReduction.Wire A T) (O : Type) [Fintype O] [DecidableEq O]
          (f : LevelReduction.Wire B T → O),
          let x' := Entrance.copies Sites T Q₁ r x
          let f' := f ∘ readQudits g a r B
          z.Accurate x' f' (Entrance.expected u x f) Y.threshold (ε / 2) ∧
          z.net.LocalOutput x' f' (Entrance.expected u x f) Y.threshold (ε / 2) := by
  have hd : Nontrivial (fieldPorts 17).Carrier := inferInstanceAs (Nontrivial (ZMod 17))
  obtain ⟨g⟩ := indicator_adapter (fieldPorts 17) T hn
  obtain ⟨a⟩ := indicator_adapter T (fieldPorts 17) hd
  obtain ⟨Y⟩ := JointBackend.exists_of_complete inferInstance hw
    (InputMap.bounded (g.bounded (polynomial_bounded 17))) Count
  refine ⟨g, a, Y, Y.positive, ?_⟩
  intro K _ hk
  let : Finite (a.gates K).Symbol := inferInstanceAs (Finite K.Symbol)
  obtain ⟨_, _, s, b, w, d, M, p, hs, hb, h₀, hc⟩ := printed_threshold (hk.gates a)
  let l := Fintype.card T * (Fintype.card (fieldPorts 17) * Y.width)
  refine ⟨s, b, w, d, M, p,
    (Entrance.charges w d Storage Period Count l Y.ticks Y.slots).increase, hs, hb, h₀, ?_⟩
  intro J A B _ _ u ht ε hp
  have he : 0 < ε / 2 := by positivity
  obtain ⟨I, v, r, hv, hk, hm⟩ := hc (a.expand u) ((a.timed _).mpr ht) _ he
  have hz := deployed g a Y u v hv he
  refine ⟨I, v, r, hv, ?_, ?_, hz.once, hz.timed, (hz.cost.budget he).half hp, hz.robust⟩
  · rw [a.events] at hk
    linarith [Entrance.logSize_half u.events_pos hp]
  rw [a.events] at hm
  exact hm

end

/-!
## Universal compilation with a bit-machine approximation step

The fixed clock protects the very circuit written by the machine.
The classical time estimate ends at the field translation. Physical
charges include the entire repeated input and the final hardware.
-/

section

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
    (∀ i, p.rates i ≤ q) → ∀ d : ∀ F, Ω → z.Strategy F,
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

end

end Thirteen

end

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
