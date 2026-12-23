/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Machine
import FTQCLean.FT.AharonovBenOr.Numbers.Printing.UniversalSource

/-!
# Compilation of mixed sources to protected circuits

The printed file has the depth and the clock of the threshold theorem, for arbitrary tolerance and
for native qubit hardware.
-/

open scoped Kronecker
open Matrix Finset

/-!
## Unary accuracy and the arbitrary positive tolerance formulation
-/

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

variable {c k v w d b n : ℕ} {ε : ℝ}

open PhysicalClock

structure Precision (k : ℕ) (ε : ℝ) : Prop where
  sufficient : FinitePrecision.radius k ≤ ε
  efficient : k ≤ Program.request ε

theorem Precision.request (h : 0 < ε) : Precision (Program.request ε) ε :=
  ⟨by linarith [Program.request_bound h, FinitePrecision.radius_pos (Program.request ε)],
    le_rfl⟩

theorem Precision.dyadic (k : ℕ) : Precision k (FinitePrecision.radius k) := by
  refine ⟨le_rfl, ?_⟩
  by_contra! h
  have hn := FinitePrecision.radius_anti h.le
  have hp := FinitePrecision.radius_pos k
  linarith [Program.request_bound hp]

theorem Precision.positive (h : Precision k ε) : 0 < ε :=
  (FinitePrecision.radius_pos _).trans_le h.sufficient

theorem Precision.local (h : Precision k ε) (c v : ℕ) :
    reserve c k v ≤ ε / 2 := by
  apply (reserve_le _ _ _).trans
  rw [FinitePrecision.radius_step]
  exact div_le_div_of_nonneg_right h.sufficient (by norm_num)

theorem Precision.log (h : Precision k ε) (hv : 0 < v) :
    (k : ℝ) ≤ 20 * Entrance.logSize v ε :=
  (show (k : ℝ) ≤ (↑(bitCount (Program.request ε) v + 1) : ℝ) by
    exact_mod_cast (h.efficient.trans ((Nat.le_add_right _ v.size).trans (Nat.le_succ _)))).trans
      (precision_bound hv h.positive)

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

noncomputable section

variable {I J : Type}

open PhysicalClock

namespace Thirteen

attribute [local instance] prime

/-!
## The computer selects the very depth of both physical noise proofs
-/

section

local instance jrjoint1751Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity

open Turing CircuitCode

attribute [local instance] jrjoint34one jrjoint34five

local notation "U" => LevelReduction.one
local notation "H" => (panel.gates G₁)

variable {K W : Alphabet bit} {w d k : ℕ} {A B : Ports} [Nonempty A] [Nonempty B]
    (R : Bank (liftBit.gates K) G₁ w d)

def offset (w d : ℕ) := installation (work w d) d

theorem compiled_simulation (u : Net K J A B) (ht : u.Timed) (k : ℕ) :
    let c := offset w d
    Entrance.Simulation sourceBook sourceLoader sourceDecoder (liftBit.expand u)
      (translated liftBit R c u k) (work w d) d frame.machineTime synchronized.capacity
      (rounds c k u.events.length) sourceRate sourceLimit (reserve c k u.events.length) := by
  let c := offset w d
  let e := reserve c k u.events.length
  let v := translated liftBit R c u k
  have he : 0 < e := reserve_pos _ _ _
  have hm : min e 1 = e := reserve_one _ _ _
  have hv := front_estimate liftBit R c u ht k
  have ht' : Entrance.Translation (liftBit.expand u) v (work w d) d (min e 1) := by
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
    exact front_depth liftBit R (polynomial_small 17) u ht k
  rw [← hd] at hs
  exact hs

end

/-!
## The compiled protected file describes the clock used by both guarantees
-/

section

local instance jrjoint2088Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity

open Turing CircuitCode

attribute [local instance] jrjoint34one jrjoint34five

local notation "U" => LevelReduction.one
local notation "H" => (panel.gates G₁)

variable {K W : Alphabet bit} {w d k : ℕ} {A B : Ports} [Nonempty A] [Nonempty B]
    (R : Bank (liftBit.gates K) G₁ w d)

def orderBits (r : ℕ) (A : Ports) : bundle r A → ℕ := hardwareOrder U Sites five r A

/-- Keep exactly the equality test used to form the events of this installation. -/
def deploymentPorts {I : Type} {inst : DecidableEq I} [Fintype I] {C D : Ports}
    {u : Net K J A B} {z : Rows W I C D}
    {s : LevelReduction.Wire A bit → LevelReduction.Wire C bit}
    {f : LevelReduction.Wire D bit → LevelReduction.Wire B bit}
    {w d a b c g h j l n : ℕ} {q ε : ℝ}
    (_ : @Entrance.JointCompiled bit A B C D K J bit W I inst
      u z s f w d a b c g h j l n q ε) : Ports :=
  @Ports.of I _ inst

theorem deployed_file (Y : JointBackend H W Count) (u : Net K J A B) (ht : u.Timed) (k : ℕ) :
    let c := offset w d
    let r := rounds c k u.events.length
    let ε := reserve c k u.events.length
    ∃ (I : Ports) (z : Rows W I (bundle r A) (bundle r B)),
      Scheduled z (orderBits r A) (orderBits r B)
        (printHardware liftBit panel R sourceBook sourceLoader sourceDecoder Y.compiler c
          (query u k)) ∧
      Entrance.JointCompiled u z (supply r) (tallyBits r B) (work w d) d 13 Count
        Period Storage 5 Y.slots Y.ticks (5 * Y.width) Y.threshold ε := by
  let c := offset w d
  have hv := compiled_simulation R u ht k
  let p := panel.expand (protectedNet liftBit R sourceBook sourceLoader sourceDecoder c u k)
  let e := Y.clock p ((panel.timed _).mpr hv.clock) (by rw [panel.events]; exact hv.packed.once)
  have hz := hv.deploy_both (c := polynomialCoding frame positive radius)
    (frame.full_rule positive radius Thirteen.single) (frame.polynomial_margin positive radius)
    (frame.full_writes positive radius Thirteen.single)
    (frame.full_correct positive radius Thirteen.single)
    (frame.full_aligned positive radius Thirteen.single) (polynomial_complete _)
    (reserve_pos _ _ _) Y e
  rw [supply_eq, show Fintype.card LevelReduction.one = 1 by decide,
    show Fintype.card five = 5 by decide, show Fintype.card Sites = 13 by decide,
    Nat.one_mul, Nat.one_mul] at hz
  exact ⟨deploymentPorts hz, e.rows,
    scheduled_file liftBit panel R sourceBook sourceLoader sourceDecoder Y.compiler c u k e, hz⟩

end

/-!
## Converting the internal tolerance to the paper's unhalved variation
-/

section

local instance jrjoint938Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity

open Turing CircuitCode

theorem physical_of_reserve {T A B : Ports} {G : Alphabet T} [DecidableEq I]
    {z : Rows G I A B} {x : LevelReduction.Wire A T}
    {O : Type} [Fintype O] [DecidableEq O] {f : LevelReduction.Wire B T → O}
    {ideal : O → ℝ} {q ε : ℝ} {k c v : ℕ} (hp : Precision k ε)
    (hs : z.Accurate x f ideal q (reserve c k v))
    (hd : z.net.LocalOutput x f ideal q (reserve c k v)) :
    physicalAccuracy z x f ideal q ε := by
  have es : z.Accurate x f ideal q (ε / 2) := by
    intro Ω _ p h d
    obtain ⟨ho, he⟩ := hs Ω p h d
    exact ⟨ho, he.trans (hp.local c v)⟩
  have ed : z.net.LocalOutput x f ideal q (ε / 2) := by
    intro η h₀ h d hg
    obtain ⟨ho, he⟩ := hd η h₀ h d hg
    exact ⟨ho, he.trans (hp.local c v)⟩
  exact ⟨fun _ _ => es.recorded, fun _ => ed.physical⟩

end

/-!
## Polynomial-time fabrication for mixed inputs with polynomial-time entries
-/

section

local instance jrjoint2321Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity

open Turing CircuitCode

attribute [local instance] jrjoint34one jrjoint34five

local notation "U" => LevelReduction.one
local notation "H" => (panel.gates G₁)

structure ProtectedFile {K W : Alphabet bit} (M : Printer K W) (C : Entrance.Budget)
    {A B : Ports} (u : Net K J A B) (n k r : ℕ) {I : Ports}
    (z : Rows W I (bundle r A) (bundle r B)) (q ε : ℝ) : Prop where
  printed : M.Fabricates u k z (orderBits r A) (orderBits r B)
  once : z.net.events.Nodup
  timed : z.net.Timed
  cost : C.Holds u z.net n ε
  robust : ∀ (x : LevelReduction.Wire A bit) (O : Type) [Fintype O] [DecidableEq O]
      (f : LevelReduction.Wire B bit → O),
    physicalAccuracy z (supply r x) (f ∘ tallyBits r B) (Entrance.expected u x f) q ε

/-- A single backend and a single error threshold work for all sources.
For each fixed finite source with polynomial-time entries, one machine outputs the
complete protected hardware circuit, including both boundary stages. -/
theorem polytime_entries (W : Alphabet bit) (hw : Script.Complete W) :
    ∃ q : ℝ, 0 < q ∧
    ∀ (K : Alphabet bit) [Finite K.Symbol], PolySource K →
    ∃ (M : Printer K W) (C : Entrance.Budget) (c : ℕ),
    ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
    u.Timed → ∀ (k : ℕ) (ε : ℝ), Precision k ε →
      let r := rounds c k u.events.length
      ∃ (I : Ports) (z : Rows W I (bundle r A) (bundle r B)),
        ProtectedFile M C u u.space k r z q ε := by
  obtain ⟨Y⟩ := JointBackend.exists_of_complete ⟨false⟩ hw
    (panel.bounded (polynomial_bounded 17)) Count
  refine ⟨Y.threshold, Y.positive, ?_⟩
  intro K _ hk
  let : Finite (liftBit.gates K).Symbol := inferInstanceAs (Finite K.Symbol)
  obtain ⟨w, d, _, ⟨R⟩⟩ := installed_poly_bank (hk.gates liftBit)
  let c := offset w d
  obtain ⟨M, hm⟩ := hardware_machine liftBit panel R sourceBook sourceLoader sourceDecoder
    Y.compiler c
  let C := Entrance.charges (work w d) d Storage Period Count (5 * Y.width) Y.ticks Y.slots
  refine ⟨M, adjusted c C, c, ?_⟩
  intro J A B _ _ u ht k ε hp
  obtain ⟨I, z, hs, hz⟩ := deployed_file R Y u ht k
  have hc := hz.cost.budget (reserve_pos _ _ _)
  refine ⟨I, z, ⟨⟨_, hm (query u k), hs⟩, hz.once, hz.timed,
    bill hc hp.positive hp.efficient, ?_⟩⟩
  intro x O _ _ f
  obtain ⟨ho, hd⟩ := hz.robust x O f
  exact physical_of_reserve hp ho hd

theorem polytime_mixed (W : Alphabet bit) (hw : Script.Complete W) :
    ∃ q : ℝ, 0 < q ∧
    ∀ (K : Alphabet bit) [Finite K.Symbol], Source K →
    ∃ (M : Printer K W) (C : Entrance.Budget) (c : ℕ),
    ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
    u.Timed → ∀ (k : ℕ) (ε : ℝ), Precision k ε →
      let r := rounds c k u.events.length
      ∃ (I : Ports) (z : Rows W I (bundle r A) (bundle r B)),
        ProtectedFile M C u u.space k r z q ε := by
  obtain ⟨q, hq, h⟩ := polytime_entries W hw
  exact ⟨q, hq, fun K _ hk => h K hk.poly⟩

end

/-!
## The universal source and an exact bound on the size of the request
-/

section

local instance jrjoint1767Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity

open Turing CircuitCode

attribute [local instance] jrjoint34one jrjoint34five

local notation "U" => LevelReduction.one
local notation "H" => (panel.gates G₁)

theorem polytime_universal (W : Alphabet bit) (hw : Script.Complete W) :
    ∃ q : ℝ, 0 < q ∧
    ∀ K : Target.SetUp bit, K.Valid → K.letters.Finite →
    FinitePrecision.AlgebraicSet K.letters →
    ∃ (M : Printer (Target.source K) W) (C : Entrance.Budget) (c : ℕ),
    ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B),
    u.Timed → ∀ (k : ℕ) (ε : ℝ), Precision k ε →
      let r := rounds c k u.events.length
      ∃ (I : Ports) (z : Rows W I (bundle r A) (bundle r B)),
        ProtectedFile M C u (Fintype.card A) k r z q ε := by
  obtain ⟨q, hq, hv⟩ := polytime_mixed W hw
  refine ⟨q, hq, fun K hk hf ha => ?_⟩
  let := source_finite hf
  obtain ⟨M, C, c, h⟩ := hv _ (source_valid hk ha)
  refine ⟨M, C, c, ?_⟩
  intro J A B u ht k ε hp
  obtain ⟨hA, hB⟩ := Target.source_ports hk u
  obtain ⟨I, z, hz⟩ := h J A B u ht k ε hp
  rw [(Target.source_width u).1] at hz
  exact ⟨I, z, hz⟩

theorem ProtectedFile.run {K W : Alphabet bit} {M : Printer K W} {C : Entrance.Budget}
    {A B : Ports} {u : Net K J A B} {n k r : ℕ} {I : Ports}
    {z : Rows W I (bundle r A) (bundle r B)} {q ε : ℝ}
    (h : ProtectedFile M C u n k r z q ε) :
    ∃ l, OnMenu M.menu l ∧
      Nonempty (TM2OutputsInTime M.program.bundle (input M.read (query u k))
        (some (file M.write l))
        (M.cost.eval (4 * k + 4 * Fintype.card A + 2 * Fintype.card B +
          (file M.read (encode u)).length + 5))) ∧
      CircuitCode.count l = z.net.events.length ∧
        Scheduled z (orderBits r A) (orderBits r B) l := by
  obtain ⟨l, ⟨hl, ht⟩, hs⟩ := h.printed
  rw [query_length] at ht
  exact ⟨l, hl, ht, hs.occurrences, hs⟩

end

/-!
## Integer requests compile at every binary precision
-/

section

local instance jrjoint2149Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity

open Turing CircuitCode

attribute [local instance] jrjoint34one jrjoint34five

local notation "U" => LevelReduction.one
local notation "H" => (panel.gates G₁)

/-- Here even the interface uses only the circuit and a natural number.
The caller gives the number of accuracy bits, with error at most two to
the negative of that number. -/
theorem theorem14_bits (W : Alphabet bit) (hw : Script.Complete W) :
    ∃ q : ℝ, 0 < q ∧
    ∀ K : Target.SetUp bit, K.Valid → K.letters.Finite →
    FinitePrecision.AlgebraicSet K.letters →
    ∃ (M : Printer (Target.source K) W) (C : Entrance.Budget) (c : ℕ),
    ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B),
    u.Timed → ∀ k : ℕ,
      let r := rounds c k u.events.length
      ∃ (I : Ports) (z : Rows W I (bundle r A) (bundle r B)),
        ProtectedFile M C u (Fintype.card A) k r z q (FinitePrecision.radius k) := by
  obtain ⟨q, hq, hv⟩ := polytime_universal W hw
  refine ⟨q, hq, fun K hk hf ha => ?_⟩
  obtain ⟨M, C, c, h⟩ := hv K hk hf ha
  exact ⟨M, C, c, fun J A B u ht k => h J A B u ht k _ (Precision.dyadic k)⟩

/-- The very same implementation recovers the paper's arbitrary positive
tolerances by choosing a logarithmic number of accuracy bits. -/
theorem theorem14_polytime (W : Target.SetUp bit) (hw : W.Valid) :
    ∃ q : ℝ, 0 < q ∧
    ∀ K : Target.SetUp bit, K.Valid → K.letters.Finite →
    FinitePrecision.AlgebraicSet K.letters →
    ∃ (M : Printer (Target.source K) (Target.alphabet W)) (C : Entrance.Budget) (c : ℕ),
    ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B),
    u.Timed → ∀ ε : ℝ, 0 < ε →
      let k := Program.request ε
      let r := rounds c k u.events.length
      (k : ℝ) ≤ 20 * Entrance.logSize u.events.length ε ∧
      ∃ (I : Ports) (z : Rows (Target.alphabet W) I (bundle r A) (bundle r B)),
        ProtectedFile M C u (Fintype.card A) k r z q ε := by
  obtain ⟨q, hq, hv⟩ := polytime_universal _ (Target.complete W hw)
  refine ⟨q, hq, fun K hk hf ha => ?_⟩
  obtain ⟨M, C, c, h⟩ := hv K hk hf ha
  refine ⟨M, C, c, fun J A B u ht ε he => ?_⟩
  have hp := Precision.request he
  exact ⟨hp.log u.events_pos, h J A B u ht _ _ hp⟩

end

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

/-!
## Kraus entries of all ten native qubit instructions
-/

namespace FTQCLean.AharonovBenOr.CSSGates

noncomputable section

open PolynomialDensity FinitePrecision FinitePrecision.BitTime
open LevelReduction LevelReduction.CircuitCode

theorem unary_algebraic (g : Unary) : Algebraic (unary g).val := by
  cases g with
  | wait => exact Algebraic.one _
  | bitFlip => exact algebraic_perm _
  | phase => exact algebraic_axis true i_algebraic Complex.norm_I
  | hadamard => exact algebraic_hadamard

theorem binary_algebraic (g : Binary) : Algebraic (binary g).val := by
  cases g with
  | cnot | swap => exact algebraic_perm _
  | controlledPhase =>
    exact algebraic_axis (true, true) (isAlgebraic_one.neg) (by simp)

theorem algebraic_action (g : Gate) : Program.AlgebraicKraus g.action := by
  cases g with
  | single g => exact fun _ => (unary_algebraic g).reindex _
  | pair g => exact fun _ => (binary_algebraic g).reindex _
  | toffoli => exact fun _ => (algebraic_perm toffoli).reindex _
  | blank => exact fun _ => load_algebraic (Q := bit) (A := one) (fun _ => false)
  | discard => exact trace_algebraic _ _

theorem native_source : Source alphabet :=
  fun g => ⟨(bounded g).1, algebraic_action g⟩

end

end FTQCLean.AharonovBenOr.CSSGates

/-!
## The complete protected machine for native qubit hardware
-/

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

noncomputable section

variable {I J : Type}

open PhysicalClock

namespace Thirteen

attribute [local instance] prime

local instance jrjoint2435Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity

open Turing CircuitCode

attribute [local instance] jrjoint34one jrjoint34five

local notation "U" => LevelReduction.one
local notation "H" => (panel.gates G₁)

/-- Any inverse-closed universal presentation implemented by fixed
timed replacements over a pulsed hardware alphabet. -/
theorem theorem14_native_polytime {m t : ℕ} (P : Target.SetUp bit) (hp : P.Valid)
    (W : Alphabet bit) (h : W.Replaces (Target.alphabet P) m t)
    (ht : m ≤ t) (hn : 0 < t) (hs : W.Pulses) :
    ∃ q : ℝ, 0 < q ∧
    ∀ K : Target.SetUp bit, K.Valid → K.letters.Finite →
    FinitePrecision.AlgebraicSet K.letters →
    ∃ (M : Printer (Target.source K) W) (C : Entrance.Budget) (c : ℕ),
    ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B),
    u.Timed → ∀ k : ℕ,
      let r := rounds c k u.events.length
      ∃ (I : Ports) (z : Rows W I (bundle r A) (bundle r B)),
        ProtectedFile M C u (Fintype.card A) k r z q (FinitePrecision.radius k) :=
  theorem14_bits W (h.complete ht hn hs (Target.complete P hp))

theorem theorem14_css_polytime :
    ∃ q : ℝ, 0 < q ∧
    ∀ K : Target.SetUp bit, K.Valid → K.letters.Finite →
    FinitePrecision.AlgebraicSet K.letters →
    ∃ (M : Printer (Target.source K) CSSGates.alphabet) (C : Entrance.Budget) (c : ℕ),
    ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B),
    u.Timed → ∀ k : ℕ,
      let r := rounds c k u.events.length
      ∃ (I : Ports) (z : Rows CSSGates.alphabet I (bundle r A) (bundle r B)),
        ProtectedFile M C u (Fintype.card A) k r z q (FinitePrecision.radius k) :=
  theorem14_bits _ CSSGates.complete

/-- Fixed hardware on both sides, now with native source letters
including creation and destruction of wires. -/
theorem css_polytime :
    ∃ (q : ℝ) (M : Printer CSSGates.alphabet CSSGates.alphabet)
      (C : Entrance.Budget) (c : ℕ), 0 < q ∧
    ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B]
      (u : Net CSSGates.alphabet J A B),
    u.Timed → ∀ k : ℕ,
      let r := rounds c k u.events.length
      ∃ (I : Ports) (z : Rows CSSGates.alphabet I (bundle r A) (bundle r B)),
        ProtectedFile M C u u.space k r z q (FinitePrecision.radius k) := by
  let : Finite CSSGates.alphabet.Symbol := inferInstanceAs (Finite CSSGates.Gate)
  obtain ⟨q, hq, hv⟩ := polytime_mixed _ CSSGates.complete
  obtain ⟨M, C, c, h⟩ := hv _ CSSGates.native_source
  exact ⟨q, M, C, c, hq, fun J A B _ _ u ht k =>
    h J A B u ht k _ (Precision.dyadic k)⟩

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
