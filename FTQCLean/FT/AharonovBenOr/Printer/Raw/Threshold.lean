/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Raw.Rows
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.ClassicalPrograms

/-!
# The printed circuit with raw inputs

A polynomial-time printer for circuits with raw classical inputs, and the noise bounds for each
realization of its file.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

open InputMap Entrance

variable {W : Alphabet T} {U' : Alphabet T} [Nonempty X] [Nonempty S]
    (a : Adapter T (words X Q)) (g : Adapter Q (words Y T))
    (D : Bank (a.gates U') G w d) (P : Book G S m) (L R : Reader G S m)
    (Z : Implementation (alphabet (g.gates G)) W t)

/-!
## A polynomial-time finite-stack machine for the raw-input hardware alphabet
-/

def rawBody (c : ℕ) (p : Request U'.Symbol) :=
  rawProtected g a L P R (rounds c p.1.1 (CircuitCode.count p.2) - 1)
    p.1.2.1 p.1.2.2 (enter a D c p)

def rawFile (c : ℕ) (p : Request U'.Symbol) := expandFile Z (rawBody a g D P L R c p)

theorem raw_body_fast (e : U'.Symbol ≃ Fin n) (c : ℕ) (f : G.Symbol ≃ Fin r)
    (b : (alphabet (g.gates G)).Symbol → Bits) :
    Fast (input (symbol e)) (file b) (rawBody a g D P L R c) := by
  have hk : Fast (input (symbol e)) unary (fun p => p.1.1) := Fast.fst.comp Fast.fst
  have hx : Fast (input (symbol e)) unary (fun p => p.1.2.1) :=
    Fast.fst.comp (Fast.snd.comp Fast.fst)
  have hy : Fast (input (symbol e)) unary (fun p => p.1.2.2) :=
    Fast.snd.comp (Fast.snd.comp Fast.fst)
  have hv : Fast (input (symbol e)) unary (fun p => CircuitCode.count p.2) :=
    (count_fast _).comp Fast.snd
  exact raw_fast g a L P R f b (enter_fast a D e c _) hx hy
    (Fast.pred.comp (rounds_fast c hk hv))
    ((rounds_bound c hk hv).mono fun _ => Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))

theorem input_symbols [Finite G.Symbol] : Finite (alphabet G).Symbol :=
  inferInstanceAs (Finite (Σ a : G.Symbol, Option (G.input a → Q → Q)))

theorem raw_machine [Finite U'.Symbol] [Finite G.Symbol] (c : ℕ) :
    ∃ M : Printer U' W, ∀ p, M.Halts p (rawFile a g D P L R Z c p) := by
  let := Fintype.ofFinite U'.Symbol
  let e := Fintype.equivFin U'.Symbol
  let := Fintype.ofFinite G.Symbol
  let f := Fintype.equivFin G.Symbol
  let : Finite (g.gates G).Symbol := inferInstanceAs (Finite G.Symbol)
  let : Finite (alphabet (g.gates G)).Symbol := input_symbols
  let := Fintype.ofFinite (alphabet (g.gates G)).Symbol
  let h := Fintype.equivFin (alphabet (g.gates G)).Symbol
  obtain ⟨S', hs, hv⟩ := finite_menu (bodyFile Z)
  obtain ⟨b, hb⟩ := dictionary hs
  have he := (expand_fast Z h b).comp (raw_body_fast a g D P L R e c f (symbol h))
  obtain ⟨M, q, hq⟩ := he.budget (Bound.same _)
  exact ⟨⟨symbol e, b, S', M, q, input_inj (symbol_inj e), hs, restricted_file hb⟩,
    fun p => ⟨hv 1 _, hq p⟩⟩

/-!
## The raw file certifies the physical schedule after occurrence renumbering
-/

section

variable [Nonempty A] [Nonempty B]

theorem raw_scheduled (c : ℕ) {s q : ℕ} (ht : Z.Fits s q)
    (u : Net U' J A B) (k : ℕ)
    (z : Z.Schedule ((g.expand (protectedNet a D P L R c u k)).primeInputs
      (selection S (rounds c k u.events.length) A a g)) true)
    (hn : z.rows.net.events.Nodup) :
    ∃ p : Wiring W, p.Parses (rawFile a g D P L R Z c (query u k)) ∧
      Indexed z.rows.net
        (hardwareOrder X S Y (rounds c k u.events.length) A)
        (hardwareOrder X S Y (rounds c k u.events.length) B) p := by
  let r := rounds c k u.events.length - 1
  have he := raw_protected g Z a L P R ht (enter_file a D c u k) r
  have hd : r + 1 = rounds c k u.events.length := rfl
  rw [hd] at he
  obtain ⟨p, hp, hu⟩ := he
  refine ⟨p, ?_, ?_⟩
  · have hb : rawBody a g D P L R c (query u k) =
        rawProtected g a L P R r (Fintype.card A) (Fintype.card B)
          (enter a D c (query u k)) := by
      change rawProtected g a L P R (rounds c k (CircuitCode.count (encode u)) - 1)
        (Fintype.card A) (Fintype.card B) (enter a D c (query u k)) = _
      rw [count_encode]
    rw [rawFile, hb]
    exact hp
  exact (hu.indexed (z.orders.events.nodup_iff.mpr hn)).reorder z.orders

end

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

noncomputable section

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

variable {I J O : Type} {A B : Ports} {r : ℕ} {ε μ : ℝ}

namespace Thirteen

attribute [local instance] prime

/-!
## Connecting the raw hardware file to the actual repeated-input simulation
-/

section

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

end

section

attribute [local instance] rawSites
attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single

open Turing CircuitCode PhysicalClock

section

local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity

variable {T : Ports} {K W : Alphabet T} {w d k : ℕ}

section

variable {M : Printer K W} {C : Entrance.Budget} {u : Net K J A B}
    {a : Adapter T (words T Q₁)} {g : Adapter Q₁ (words Q₁ T)}
    {s : ℕ} {l : List (Token W.Symbol)} {p : CircuitCode.Wiring W}

/-!
## A single realized table for every raw symbol and every conforming hardware layout
-/

structure QuditFile (M : Printer K W) (C : Entrance.Budget)
    (u : Net K J A B) (s k r : ℕ)
    (g : Adapter Q₁ (words Q₁ T)) (a : Adapter T (words T Q₁))
    (l : List (Token W.Symbol)) (p : CircuitCode.Wiring W) (μ ε : ℝ) : Prop where
  printed : M.Halts (query u k) l
  parsed : l.foldl CircuitCode.Wiring.next [] = [p]
  volume : CircuitCode.count l = p.size
  inputs : p.inputs = Fintype.card A * Fintype.card T * 13 ^ r * 17
  outputs : p.outputs = Fintype.card B * Fintype.card T * 13 ^ r * 17
  realized : ∃ (I : Ports) (z : Rows W I (ports T r A) (ports T r B)),
    FitsTable p.table z (hardwareOrder T Sites Q₁ r A) (hardwareOrder T Sites Q₁ r B)
  every : ∀ (I : Type) [DecidableEq I] (X Y : Ports) (v : Rows W I X Y)
      (b : X → ℕ) (d : Y → ℕ), FitsTable p.table v b d →
    v.net.events.Nodup ∧ v.net.Timed ∧ v.net.events.length = p.size ∧ v.net.ticks = p.ticks ∧
    C.Holds u v.net s ε ∧
    ∃ (i : ports T r A ≃ X) (o : ports T r B ≃ Y),
      (∀ j, hardwareOrder T Sites Q₁ r A j = b (i j)) ∧
      (∀ j, hardwareOrder T Sites Q₁ r B j = d (o j)) ∧
      ∀ (x : LevelReduction.Wire A T) (O : Type) [Fintype O] [DecidableEq O]
        (f : LevelReduction.Wire B T → O),
        physicalAccuracy v (move T i (Entrance.copies Sites T Q₁ r x))
          (f ∘ readQudits g a r B ∘ (move T o).symm) (Entrance.expected u x f) μ ε

theorem QuditFile.unique (h : QuditFile M C u s k r g a l p μ ε)
    {l' : List (Token W.Symbol)} {p' : CircuitCode.Wiring W}
    (hl : M.Halts (query u k) l') (hp : l'.foldl CircuitCode.Wiring.next [] = [p']) :
    l' = l ∧ p' = p := by
  have he := hl.canonical h.printed
  rw [he, h.parsed] at hp
  exact ⟨he, (List.cons.inj hp).1.symm⟩

theorem QuditFile.bounds (h : QuditFile M C u s k r g a l p μ ε) :
    (CircuitCode.count l : ℝ) ≤ u.events.length * C.size.cost u.events.length ε ∧
    (p.ticks : ℝ) ≤ u.ticks * C.time.cost u.events.length ε := by
  obtain ⟨I, z, hz⟩ := h.realized
  obtain ⟨_, _, hs, ht, hc, _⟩ := h.every I _ _ z _ _ hz
  rw [h.volume, ← hs, ← ht]
  exact ⟨hc.size, hc.time⟩

/-!
## The stochastic and signed comparisons for every realization of the printed file
-/

theorem issue_qudit [Nonempty T] {I : Ports} {z : Rows W I (ports T r A) (ports T r B)}
    (hl : M.Halts (query u k) l) (hp : p.Parses l)
    (hz : Indexed z.net (hardwareOrder T Sites Q₁ r A) (hardwareOrder T Sites Q₁ r B) p)
    (hc : C.Holds u z.net s ε)
    (hr : ∀ (x : LevelReduction.Wire A T) (O : Type) [Fintype O] [DecidableEq O]
        (f : LevelReduction.Wire B T → O),
      physicalAccuracy z (Entrance.copies Sites T Q₁ r x) (f ∘ readQudits g a r B)
        (Entrance.expected u x f) μ ε) :
    QuditFile M C u s k r g a l p μ ε := by
  have ha := hardware_order T Sites Q₁ r A
  have hb := hardware_order T Sites Q₁ r B
  refine ⟨hl, hp [], hp.count_eq, hz.inputs.trans (ports_size _ _ _),
    hz.outputs.trans (ports_size _ _ _), ⟨I, z, hz.layout ha hb⟩, ?_⟩
  intro L _ X Y v e d hv
  obtain ⟨i, o, j, m, hi, ho, he⟩ := hz.exchange ha hb hv
  obtain ⟨hn, ht, hc⟩ := he.billing hc
  refine ⟨hn, ht, he.size.2, he.clock.symm.trans hz.ticks.symm, hc, i, o, hi, ho, ?_⟩
  intro x O _ _ f
  apply physicalAccuracy_transport he _ (hr x O f)
  intro w
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

end

/-!
## The raw physical printer for complete elementary hardware
-/

theorem raw_of_complete [Nonempty T] (W : Alphabet T)
    (hn : Nontrivial T) (hw : Script.Complete W) :
    ∃ (g : Adapter Q₁ (words Q₁ T)) (a : Adapter T (words T Q₁)) (μ : ℝ), 0 < μ ∧
    ∀ (K : Alphabet T) [Finite K.Symbol], PolySource K →
    ∃ (M : Printer K W) (C : Entrance.Budget) (c : ℕ),
    ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B), u.Timed →
    ∀ (k : ℕ) (ε : ℝ), Precision k ε →
      let r := rounds c k u.events.length
      ∃ l p, QuditFile M C u u.space k r g a l p μ ε := by
  have hd : Nontrivial (fieldPorts 17).Carrier := inferInstanceAs (Nontrivial (ZMod 17))
  obtain ⟨g⟩ := indicator_adapter (fieldPorts 17) T hn
  obtain ⟨a⟩ := indicator_adapter T (fieldPorts 17) hd
  obtain ⟨Y⟩ := JointBackend.exists_of_complete (inferInstance : Nonempty T)
    hw (InputMap.bounded (g.bounded (polynomial_bounded 17))) Count
  refine ⟨g, a, Y.threshold, Y.positive, ?_⟩
  intro K _ hk
  let : Finite (a.gates K).Symbol := inferInstanceAs (Finite K.Symbol)
  obtain ⟨w, d, _, ⟨R⟩⟩ := installed_poly_bank (hk.gates a)
  let c := offset w d
  obtain ⟨M, hm⟩ := raw_machine a g R sourceBook sourceLoader sourceDecoder Y.compiler c
  let C := Entrance.charges (work w d) d Storage Period Count
    (Fintype.card T * (Fintype.card Q₁ * Y.width)) Y.ticks Y.slots
  refine ⟨M, adjusted c C, c, ?_⟩
  intro J A B _ _ u ht k ε he
  obtain ⟨I, z, p, hl, hs, hz⟩ := raw_deployment a g R Y u ht k
  have hc := hz.cost.budget (reserve_pos _ _ _)
  refine ⟨_, p, issue_qudit (hm (query u k)) hl hs
    (bill hc he.positive he.efficient) ?_⟩
  intro x O _ _ f
  obtain ⟨ho, hd⟩ := hz.robust x O f
  exact physical_of_reserve he ho hd

end

/-!
## Compiling the complete physical schedule for arbitrary finite local dimensions
-/

section

variable {T : Ports} {K W : Alphabet T} {w d k : ℕ}

theorem theorem14_qudit_polytime [Nonempty T] (W : Alphabet T)
    (hw : W.UniversalFamily) :
    ∃ (g : Adapter Q₁ (words Q₁ T)) (a : Adapter T (words T Q₁)) (μ : ℝ), 0 < μ ∧
    ∀ (K : Alphabet T) [Finite K.Symbol], PolySource K →
    ∃ (M : Printer K W) (C : Entrance.Budget) (c : ℕ),
    ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B), u.Timed →
    ∀ (k : ℕ) (ε : ℝ), Precision k ε →
      let r := rounds c k u.events.length
      ∃ l p, QuditFile M C u u.space k r g a l p μ ε :=
  raw_of_complete W hw.dimension hw.complete

end

/-!
## Theorem 14 for the printed hardware program over a finite qudit alphabet
-/

section

local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity

variable {T : Ports} {K W : Alphabet T} {w d k : ℕ}

/-- The gate set, the input alphabet and all the precision data are
fixed before the circuit is given. The physical inputs are unconverted
copies of the source symbols. Their conversion is billed in the table. -/
theorem theorem14_qudit_file (W : Target.SetUp T) (hw : W.Valid) :
    ∃ (g : Adapter Q₁ (words Q₁ T)) (a : Adapter T (words T Q₁)) (μ : ℝ), 0 < μ ∧
    ∀ K : Target.SetUp T, K.Valid → K.letters.Finite → FinitePrecision.PolySet K.letters →
    ∃ (M : Printer (Target.source K) (Target.alphabet W)) (C : Entrance.Budget) (c : ℕ),
    ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B), u.Timed →
    ∀ ε : ℝ, 0 < ε →
      let k := Program.request ε
      let r := rounds c k u.events.length
      (k : ℝ) ≤ 20 * Entrance.logSize u.events.length ε ∧
      ∃ l p, QuditFile M C u (Fintype.card A) k r g a l p μ ε := by
  let : Nonempty T := ⟨W.blank⟩
  obtain ⟨g, a, μ, hμ, hs⟩ := theorem14_qudit_polytime _ (Alphabet.universal_target hw)
  refine ⟨g, a, μ, hμ, fun K hk hf hp => ?_⟩
  let := source_finite hf
  obtain ⟨M, C, c, ht⟩ := hs _ (source_poly hk hp)
  refine ⟨M, C, c, ?_⟩
  intro J A B u hu ε he
  obtain ⟨hA, hB⟩ := Target.source_ports hk u
  have hp := Precision.request he
  have hv := ht J A B u hu _ ε hp
  rw [(Target.source_width u).1] at hv
  exact ⟨hp.log u.events_pos, hv⟩

end

end

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
