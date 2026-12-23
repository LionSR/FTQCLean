/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Raw.Threshold

/-!
# Classical programs for input and output

The programs that repeat the raw input and decode the measured digits, and Theorem 14 as a
specification of printed circuits.
-/

open scoped Kronecker
open Matrix Finset

/-!
## Classical terminal programs over arbitrary finite symbol alphabets
-/

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

def letterCode (T : Ports) := symbol (Fintype.equivFin T)

def wordInput (T : Ports) (a : E → Bits) := both (input a) (lists (letterCode T))

theorem wordInput_injective (M : Printer G K) (U : Ports) :
    Function.Injective (wordInput U M.read) :=
  both_inj M.request_unique (lists_inj (symbol_inj _))

def Processor.applies (P : Processor) (a : E → Bits) (p : Request E) (x y : List T) :=
  Nonempty (TM2OutputsInTime P.program.bundle (wordInput T a (p, x))
    (some (lists (letterCode T) y)) (P.cost.eval (input a p).length))

theorem Processor.deterministic {P : Processor} {a : E → Bits} {p : Request E} {x y z : List T}
    (h : P.applies (T := T) a p x y) (g : P.applies (T := T) a p x z) : y = z := by
  obtain ⟨hy⟩ := h
  obtain ⟨hz⟩ := g
  have he := terminal_unique (y := haltList P.program.bundle (lists (letterCode T) y))
    (z := haltList P.program.bundle (lists (letterCode T) z)) hy.toEvalsTo hz.toEvalsTo rfl rfl
  exact lists_inj (symbol_inj _) (congrArg (fun d : P.program.bundle.Cfg => d.stk Lane.main) he)

def wordCapacity (T : Ports) (a : E → Bits) (c : ℕ) (p : Request E) :=
  (input a p).length * Fintype.card T * 13 ^ levels c p * 17

theorem word_capacity (T : Ports) (a : E → Bits) (c : ℕ) :
    Bound (FinitePrecision.BitTime.length (input a)) (wordCapacity T a c) :=
  (((Bound.same _).mul (Bound.const _ (Fintype.card T))).mul
    (fixed_exp 13 (height_bound a c))).mul (Bound.const _ 17)

theorem word_processor (T : Ports) (a : E → Bits) (c : ℕ)
    {f : Request E × List T → List T} (h : Fast (wordInput T a) (lists (letterCode T)) f) :
    ∃ P : Processor, ∀ p (s : List T), s.length ≤ wordCapacity T a c p →
      P.applies (T := T) a p s (f (p, s)) := by
  have hd := (Bound.affine (FinitePrecision.BitTime.length (input a)) 2 1).add
    (((word_capacity T a c).mul (Bound.const _ (stride (letterCode T)))).succ)
  obtain ⟨q, hq⟩ := hd
  obtain ⟨_, M, _, ⟨r, hr⟩, hf⟩ := h
  refine ⟨⟨M, r.comp q + 1⟩, ?_⟩
  intro p s hs
  have hk : (wordInput T a (p, s)).length ≤ q.eval (input a p).length := by
    rw [wordInput, both, pair_length]
    apply le_trans _ (hq p)
    exact Nat.add_le_add_left ((list_bound _ _).trans
      (Nat.succ_le_succ (Nat.mul_le_mul_right _ hs))) _
  unfold Processor.applies
  dsimp only
  rw [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_comp]
  exact ((hf (p, s) []).mono ((hr _).trans (monotone_eval r hk))).finish

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

noncomputable section

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

variable {I J O : Type} {A B : Ports} {r : ℕ} {ε μ : ℝ}

namespace Thirteen

attribute [local instance] prime
attribute [local instance] rawSites
attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single

open Turing CircuitCode PhysicalClock FinitePrecision.BitTime

variable {T : Ports} {K W : Alphabet T} {w d k : ℕ}

/-!
## Ordered lists of raw qudits at both boundaries
-/

def rawWord (x : LevelReduction.Wire A T) := symbols (natural_order A) x

theorem rawOrder (T : Ports) (r : ℕ) (A : Ports) :
    Numbering (A := ports T r A) (hardwareOrder T Sites Q₁ r A) :=
  hardware_order T Sites Q₁ r A

def pinWord (r : ℕ) (x : LevelReduction.Wire (ports T r A) T) :=
  symbols (rawOrder T r A) x

def copyLetters (r : ℕ) (x : List T) : List T :=
  broadcast (Fintype.card Q₁) ((broadcast (Fintype.card Sites))^[r]
    (broadcast (Fintype.card T) x))

def decodeLetters (g : Adapter Q₁ (words Q₁ T)) (a : Adapter T (words T Q₁))
    (zero : T) (r : ℕ) (x : List T) : List T :=
  groups T a.report (0 : ZMod 17) ((groups Sites sourceDecoder.vote (0 : ZMod 17))^[r]
    (groups Q₁ g.report zero x))

theorem copy_letters (r : ℕ) (x : LevelReduction.Wire A T) :
    copyLetters (T := T) r (rawWord x) =
      pinWord (A := A) (T := T) r (Entrance.copies Sites T Q₁ r x) := by
  let a := Entrance.duplicate (S := T) (Q := T) x
  let n := (natural_order A).blocks T
  have e : broadcast (Fintype.card T) (rawWord x) = symbols n a :=
    broadcast_word T (natural_order A) x
  have h := (congrArg ((broadcast (Fintype.card Sites))^[r]) e).trans
    (repeated_word Sites r n a)
  exact (congrArg (broadcast (Fintype.card Q₁)) h).trans
    (broadcast_word Q₁ (n.region Sites r) (Entrance.repetition Sites r a))

theorem decode_letters [Nonempty T] (g : Adapter Q₁ (words Q₁ T))
    (a : Adapter T (words T Q₁)) (zero : T) (r : ℕ)
    (x : LevelReduction.Wire (ports T r B) T) :
    decodeLetters g a zero r (pinWord (A := B) r x) = rawWord (readQudits g a r B x) := by
  let : Nonempty Q₁ := ⟨(0 : ZMod 17)⟩
  let h := (natural_order B).blocks T
  have e := digit_word g zero (h.region Sites r) x
  have f := ballot_word sourceDecoder (0 : ZMod 17) r h (g.read x)
  have he := digit_word a (0 : ZMod 17) (natural_order B)
    (sourceDecoder.ballot r (grid B T) (g.read x))
  change groups T a.report (0 : ZMod 17) ((groups Sites sourceDecoder.vote
    (0 : ZMod 17))^[r] (groups Q₁ g.report zero
      (symbols ((h.region Sites r).blocks Q₁) x))) = _
  rw [e, f]
  exact he

/-!
## Polynomial-time grouping and broadcasting with the original circuit request
-/

section

variable {E : Type} (b : E → Bits) (c : ℕ)

theorem word_height (T : Ports) :
    Bound (FinitePrecision.BitTime.length (wordInput T b))
      (fun p => 2 ^ levels c p.1) := by
  have h : Fast (wordInput T b) (input b) Prod.fst := Fast.fst
  exact h.size.trans ((height_bound b c).pull Prod.fst)

theorem copying_fast (T : Ports) :
    Fast (wordInput T b) (lists (letterCode T))
      (fun p => copyLetters (T := T) (levels c p.1) p.2) := by
  have hl : Fast (wordInput T b) (lists (letterCode T)) Prod.snd := Fast.snd
  have hh := (height_fast b c).comp (Fast.fst (b := lists (letterCode T)))
  have hf := (broadcast_fast _ (Fintype.card T)).comp hl
  have hr := broadcast_levels_fast (Fintype.card Sites) Fintype.card_pos hf hh
    (word_height b c T)
  exact (broadcast_fast _ (Fintype.card Q₁)).comp hr

theorem decoding_fast [Nonempty T] (g : Adapter Q₁ (words Q₁ T))
    (a : Adapter T (words T Q₁)) (zero : T) :
    Fast (wordInput T b) (lists (letterCode T))
      (fun p => decodeLetters g a zero (levels c p.1) p.2) := by
  let : Nonempty Q₁ := ⟨(0 : ZMod 17)⟩
  let e := Fintype.equivFin Q₁
  have hl : Fast (wordInput T b) (lists (letterCode T)) Prod.snd := Fast.snd
  have h := (height_fast b c).comp (Fast.fst (b := lists (letterCode T)))
  have hf := (groups_fast Q₁ (symbol_tests (Fintype.equivFin T))
    (symbol e) g.report zero).comp hl
  have hr := ballot_fast sourceDecoder (0 : ZMod 17) e hf h
  exact (groups_fast T (symbol_tests e) (letterCode T) a.report (0 : ZMod 17)).comp hr

end

/-!
## The two terminal programs run in time bounded by the job description alone
-/

section

variable [Nonempty T] (K : Alphabet T) (b : K.Symbol → Bits) (c : ℕ)

theorem raw_fits (u : Net K J A B) (k : ℕ) (x : LevelReduction.Wire A T) :
    (rawWord x).length ≤ wordCapacity T b c (query u k) := by
  rw [rawWord, symbols_length, wordCapacity, query_length]
  have hc : 0 < Fintype.card T := Fintype.card_pos
  apply le_trans _ (Nat.le_mul_of_pos_right _ (by decide : 0 < 17))
  apply le_trans _ (Nat.le_mul_of_pos_right _ (show 0 < (13 : ℕ) ^ _ by positivity))
  apply le_trans _ (Nat.le_mul_of_pos_right _ hc)
  omega

omit [Nonempty T] in
theorem pins_fit (u : Net K J A B) (k : ℕ)
    (x : LevelReduction.Wire (ports T (rounds c k u.events.length) B) T) :
    (pinWord (A := B) _ x).length ≤ wordCapacity T b c (query u k) := by
  have hx : (pinWord (A := B) _ x).length = Fintype.card (ports T
      (rounds c k u.events.length) B) :=
    symbols_length (rawOrder T _ B) x
  rw [hx, ports_size, wordCapacity, levels_query, query_length]
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  omega

theorem qudit_endpoints (g : Adapter Q₁ (words Q₁ T)) (a : Adapter T (words T Q₁)) :
    ∃ L R : Processor, ∀ {J : Type} {A B : Ports} (u : Net K J A B) (k : ℕ),
      let r := rounds c k u.events.length
      (∀ x : LevelReduction.Wire A T, L.applies (T := T) b (query u k) (rawWord x)
        (pinWord (A := A) (T := T) r (Entrance.copies Sites T Q₁ r x))) ∧
      (∀ y : LevelReduction.Wire (ports T r B) T,
        R.applies (T := T) b (query u k) (pinWord (A := B) r y)
          (rawWord (readQudits g a r B y))) := by
  obtain ⟨z⟩ := ‹Nonempty T›
  obtain ⟨L, hl⟩ := word_processor T b c (copying_fast b c T)
  obtain ⟨R, hr⟩ := word_processor T b c (decoding_fast b c g a z)
  refine ⟨L, R, fun u k => ⟨fun x => ?_, fun y => ?_⟩⟩
  · have h := hl _ _ (raw_fits K b c u k x)
    rw [levels_query, copy_letters] at h
    exact h
  have h := hr _ _ (pins_fit K b c u k y)
  rw [levels_query, decode_letters] at h
  exact h

end

section

variable {M : Printer K W} {C : Entrance.Budget} {u : Net K J A B}
    {a : Adapter T (words T Q₁)} {g : Adapter Q₁ (words Q₁ T)}
    {s : ℕ} {l : List (Token W.Symbol)} {p : CircuitCode.Wiring W}
    {L R : Processor}

/-!
## One physical wiring table and actual classical input and measurement runs
-/

structure QuditIssued (M : Printer K W) (L R : Processor) (C : Entrance.Budget)
    (u : Net K J A B) (s k r : ℕ) (g : Adapter Q₁ (words Q₁ T))
    (a : Adapter T (words T Q₁)) (l : List (Token W.Symbol))
    (p : CircuitCode.Wiring W) (μ ε : ℝ) : Prop where
  file : QuditFile M C u s k r g a l p μ ε
  start : ∀ x : LevelReduction.Wire A T,
    L.applies (T := T) M.read (query u k) (rawWord x)
      (pinWord (A := A) (T := T) r (Entrance.copies Sites T Q₁ r x))
  finish : ∀ y : LevelReduction.Wire (ports T r B) T,
    R.applies (T := T) M.read (query u k) (pinWord (A := B) r y)
      (rawWord (readQudits g a r B y))

structure QuditInstalled [DecidableEq I] {X Y : Ports}
    {x : X → ℕ} {y : Y → ℕ} (M : Printer K W) (L R : Processor) (C : Entrance.Budget)
    (u : Net K J A B) (s k : ℕ) (p : CircuitCode.Wiring W) (v : Rows W I X Y)
    (h : FitsTable p.table v x y) (μ ε : ℝ) : Prop where
  once : v.net.events.Nodup
  timed : v.net.Timed
  gates : v.net.events.length = p.size
  ticks : v.net.ticks = p.ticks
  cost : C.Holds u v.net s ε
  start : ∀ z : LevelReduction.Wire A T, ∃ t : LevelReduction.Wire X T,
    L.applies (T := T) M.read (query u k) (rawWord z) (symbols h.first t)
  finish : ∃ f : LevelReduction.Wire Y T → LevelReduction.Wire B T, ∀ b,
    R.applies (T := T) M.read (query u k) (symbols h.last b) (rawWord (f b))
  accurate : ∀ (z : LevelReduction.Wire A T) (t : LevelReduction.Wire X T),
    L.applies (T := T) M.read (query u k) (rawWord z) (symbols h.first t) →
    ∀ f : LevelReduction.Wire Y T → LevelReduction.Wire B T,
    (∀ b, R.applies (T := T) M.read (query u k) (symbols h.last b) (rawWord (f b))) →
    ∀ (O : Type) [Fintype O] [DecidableEq O] (j : LevelReduction.Wire B T → O),
      physicalAccuracy v t (j ∘ f) (Entrance.expected u z j) μ ε

/-!
## Classical runs on any renumbering of the printed physical table
-/

theorem QuditIssued.installed [DecidableEq I] {X Y : Ports}
    {x : X → ℕ} {y : Y → ℕ} {v : Rows W I X Y}
    (h : QuditIssued M L R C u s k r g a l p μ ε)
    (ht : FitsTable p.table v x y) :
    QuditInstalled M L R C u s k p v ht μ ε := by
  obtain ⟨hn, hu, hg, hc, hb, i, o, hi, ho, ha⟩ := h.file.every I X Y v x y ht
  have left (b : LevelReduction.Wire (ports T r A) T) :
      pinWord (A := A) r b = symbols ht.first (move T i b) :=
    symbols_move (rawOrder T r A) ht.first i hi b
  have right (b : LevelReduction.Wire Y T) :
      symbols ht.last b = pinWord (A := B) r ((move T o).symm b) := by
    have hh := symbols_move (rawOrder T r B) ht.last o ho ((move T o).symm b)
    rw [Equiv.apply_symm_apply] at hh
    exact hh.symm
  let init (b : LevelReduction.Wire A T) := move T i (Entrance.copies Sites T Q₁ r b)
  let pick := readQudits g a r B ∘ (move T o).symm
  have hl (b : LevelReduction.Wire A T) :
      L.applies (T := T) M.read (query u k) (rawWord b) (symbols ht.first (init b)) := by
    exact (congrArg (L.applies (T := T) M.read (query u k) (rawWord b))
      (left (Entrance.copies Sites T Q₁ r b))).mp (h.start b)
  have hr (b : LevelReduction.Wire Y T) :
      R.applies (T := T) M.read (query u k) (symbols ht.last b) (rawWord (pick b)) := by
    rw [right]
    exact h.finish _
  refine ⟨hn, hu, hg, hc, hb, fun b => ⟨_, hl b⟩, ⟨pick, hr⟩, ?_⟩
  intro b t ht' f hf O _ _ j
  have hi : t = init b := symbols_inj ht.first (Processor.deterministic ht' (hl b))
  have ho : f = pick := funext fun y =>
    symbols_inj (natural_order B) (Processor.deterministic (hf y) (hr y))
  rw [hi, ho]
  exact ha b O j

end

/-!
## A printer, a repetition machine and a readout machine for the same circuit
-/

theorem theorem14_qudit_machines [Nonempty T] (W : Alphabet T)
    (hw : W.UniversalFamily) :
    ∃ (g : Adapter Q₁ (words Q₁ T)) (a : Adapter T (words T Q₁)) (μ : ℝ), 0 < μ ∧
    ∀ (K : Alphabet T) [Finite K.Symbol], PolySource K →
    ∃ (M : Printer K W) (L R : Processor) (C : Entrance.Budget) (c : ℕ),
    ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B), u.Timed →
    ∀ (k : ℕ) (ε : ℝ), Precision k ε →
      let r := rounds c k u.events.length
      ∃ l p, QuditIssued M L R C u u.space k r g a l p μ ε := by
  obtain ⟨g, a, μ, hμ, hs⟩ := theorem14_qudit_polytime W hw
  refine ⟨g, a, μ, hμ, ?_⟩
  intro K _ hk
  obtain ⟨M, C, c, hv⟩ := hs K hk
  obtain ⟨L, R, he⟩ := qudit_endpoints K M.read c g a
  refine ⟨M, L, R, C, c, ?_⟩
  intro J A B _ _ u ht k ε hp
  obtain ⟨l, p, hl⟩ := hv J A B u ht k ε hp
  exact ⟨l, p, hl, (he u k).1, (he u k).2⟩

/-- All classical run times are polynomial in the same source
request. The terminal machines are chosen before the source net.
For every layout see `QuditIssued.installed`. -/
theorem theorem14_qudit_universal (W : Target.SetUp T) (hw : W.Valid) :
    ∃ (g : Adapter Q₁ (words Q₁ T)) (a : Adapter T (words T Q₁)) (μ : ℝ), 0 < μ ∧
    ∀ K : Target.SetUp T, K.Valid → K.letters.Finite → FinitePrecision.PolySet K.letters →
    ∃ (M : Printer (Target.source K) (Target.alphabet W))
      (L R : Processor) (C : Entrance.Budget) (c : ℕ),
    ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B), u.Timed →
    ∀ ε : ℝ, 0 < ε →
      let k := Program.request ε
      let r := rounds c k u.events.length
      (k : ℝ) ≤ 20 * Entrance.logSize u.events.length ε ∧
      ∃ l p, QuditIssued M L R C u (Fintype.card A) k r g a l p μ ε := by
  let : Nonempty T := ⟨W.blank⟩
  obtain ⟨g, a, μ, hμ, hs⟩ := theorem14_qudit_machines _ (Alphabet.universal_target hw)
  refine ⟨g, a, μ, hμ, fun K hk hf hp => ?_⟩
  let := source_finite hf
  obtain ⟨M, L, R, C, c, ht⟩ := hs _ (source_poly hk hp)
  refine ⟨M, L, R, C, c, ?_⟩
  intro J A B u hu ε he
  obtain ⟨hA, hB⟩ := Target.source_ports hk u
  have hp := Precision.request he
  have hv := ht J A B u hu _ ε hp
  rw [(Target.source_width u).1] at hv
  exact ⟨hp.log u.events_pos, hv⟩

/-!
## Cost and distribution of the executed hardware with its actual terminal programs
-/

section

variable {M : Printer K W} {C : Entrance.Budget} {u : Net K J A B}
    {a : Adapter T (words T Q₁)} {g : Adapter Q₁ (words Q₁ T)}
    {s : ℕ} {l : List (Token W.Symbol)} {p : CircuitCode.Wiring W}
    {L R : Processor}

theorem QuditIssued.resources (h : QuditIssued M L R C u s k r g a l p μ ε) :
    (p.inputs : ℝ) ≤ s * C.space.cost u.events.length ε ∧
    (p.outputs : ℝ) ≤ s * C.space.cost u.events.length ε ∧
    (CircuitCode.count l : ℝ) ≤ u.events.length * C.size.cost u.events.length ε ∧
    (p.ticks : ℝ) ≤ u.ticks * C.time.cost u.events.length ε := by
  obtain ⟨I, z, hz⟩ := h.file.realized
  have hc := (h.installed hz).cost.space
  refine ⟨?_, ?_, h.file.bounds⟩
  · have hi : p.inputs = Fintype.card (ports T r A) := hz.inputs
    rw [hi]
    exact (Nat.cast_le.mpr (Entrance.input_space z.net)).trans hc
  have ho : p.outputs = Fintype.card (ports T r B) := by
    simpa only [CircuitCode.Wiring.table, List.length_ofFn] using hz.outputs
  rw [ho]
  exact (Nat.cast_le.mpr z.net.output_space).trans hc

variable [DecidableEq I] {X Y : Ports} {x : X → ℕ} {y : Y → ℕ}
    {v : Rows W I X Y} {ht : FitsTable p.table v x y}

theorem QuditInstalled.run (h : QuditInstalled M L R C u s k p v ht μ ε) :
    ∃ (input : LevelReduction.Wire A T → LevelReduction.Wire X T)
      (read : LevelReduction.Wire Y T → LevelReduction.Wire B T),
      (∀ z, L.applies (T := T) M.read (query u k) (rawWord z) (symbols ht.first (input z))) ∧
      (∀ t, R.applies (T := T) M.read (query u k) (symbols ht.last t) (rawWord (read t))) ∧
      ∀ z, physicalAccuracy v (input z) read (Entrance.expected u z id) μ ε := by
  choose i hi using h.start
  obtain ⟨o, ho⟩ := h.finish
  exact ⟨i, o, hi, ho, fun z => h.accurate z _ (hi z) o ho _ id⟩

theorem QuditInstalled.pin_unique (h : QuditInstalled M L R C u s k p v ht μ ε)
    (z : LevelReduction.Wire A T) :
    ∃! q : LevelReduction.Wire X T,
      L.applies (T := T) M.read (query u k) (rawWord z) (symbols ht.first q) := by
  obtain ⟨q, hq⟩ := h.start z
  exact ⟨q, hq, fun _ hw => symbols_inj ht.first (Processor.deterministic hw hq)⟩

theorem QuditInstalled.word_unique (h : QuditInstalled M L R C u s k p v ht μ ε)
    (z : LevelReduction.Wire Y T) :
    ∃! q : LevelReduction.Wire B T,
      R.applies (T := T) M.read (query u k) (symbols ht.last z) (rawWord q) := by
  obtain ⟨o, ho⟩ := h.finish
  exact ⟨o z, ho z,
    fun _ hw => symbols_inj (natural_order B) (Processor.deterministic hw (ho z))⟩

end

/-!
## Theorem 14 as an executable specification on ordered qudit words
-/

/-- The measured universal threshold with the three classical programs.
The hardware file is realizable. Every conforming layout, every run of
the terminal programs and every finite postprocessing of the measured
word are covered by the same budget and variation estimate. -/
theorem theorem14_qudit_executable (W : Target.SetUp T) (hw : W.Valid) :
    ∃ μ : ℝ, 0 < μ ∧
    ∀ K : Target.SetUp T, K.Valid → K.letters.Finite → FinitePrecision.PolySet K.letters →
    ∃ (M : Printer (Target.source K) (Target.alphabet W))
      (L R : Processor) (C : Entrance.Budget),
    ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B), u.Timed →
    ∀ ε : ℝ, 0 < ε →
      let k := Program.request ε
      let n := Fintype.card A
      let v := u.events.length
      (k : ℝ) ≤ 20 * Entrance.logSize v ε ∧
      ∃ (l : List (Token (Target.alphabet W).Symbol))
        (p : CircuitCode.Wiring (Target.alphabet W)),
        M.Halts (query u k) l ∧ l.foldl CircuitCode.Wiring.next [] = [p] ∧
        CircuitCode.count l = p.size ∧
        (p.inputs : ℝ) ≤ n * C.space.cost v ε ∧ (p.outputs : ℝ) ≤ n * C.space.cost v ε ∧
        (p.size : ℝ) ≤ v * C.size.cost v ε ∧ (p.ticks : ℝ) ≤ u.ticks * C.time.cost v ε ∧
        (∃ (I X Y : Ports) (z : Rows (Target.alphabet W) I X Y) (x : X → ℕ) (y : Y → ℕ),
          FitsTable p.table z x y) ∧
        ∀ (I : Type) [DecidableEq I] (X Y : Ports) (z : Rows (Target.alphabet W) I X Y)
          (x : X → ℕ) (y : Y → ℕ) (h : FitsTable p.table z x y),
          QuditInstalled M L R C u n k p z h μ ε := by
  obtain ⟨g, a, μ, hμ, hs⟩ := theorem14_qudit_universal W hw
  refine ⟨μ, hμ, fun K hk hf hp => ?_⟩
  obtain ⟨M, L, R, C, c, ht⟩ := hs K hk hf hp
  refine ⟨M, L, R, C, ?_⟩
  intro J A B u hu ε he
  obtain ⟨hk, l, p, hl⟩ := ht J A B u hu ε he
  obtain ⟨hi, ho, hs, hd⟩ := hl.resources
  rw [hl.file.volume] at hs
  obtain ⟨I, z, hz⟩ := hl.file.realized
  refine ⟨hk, l, p, hl.file.printed, hl.file.parsed, hl.file.volume, hi, ho, hs, hd,
    ⟨I, _, _, z, _, _, hz⟩, ?_⟩
  intro I _ X Y z x y h
  exact hl.installed h

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
