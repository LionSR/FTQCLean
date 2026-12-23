/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Realizations
import FTQCLean.FT.AharonovBenOr.Printer.File.Compiler

/-!
# Preparation and readout programs of a printed circuit

The programs that broadcast the raw input and decode the measured output, with bounds in terms of
the original circuit.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

/-!
## The repeated classical input in the exact order used by the hardware
-/

section

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

def broadcast (s : ℕ) (l : List E) := l.flatMap fun x => List.replicate s x

theorem broadcast_length (s : ℕ) (l : List E) : (broadcast s l).length = l.length * s := by
  induction l with
  | nil => simp [broadcast]
  | cons x l ih =>
    rw [broadcast, List.flatMap_cons, List.length_append, List.length_replicate, ← broadcast,
      ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem broadcast_at {l : List E} {i j s : ℕ} {a : E} (h : l[i]? = some a)
    (hj : j < s) : (broadcast s l)[i * s + j]? = some a := by
  induction l generalizing i with
  | nil => simp at h
  | cons x l ih =>
    rw [broadcast, List.flatMap_cons]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      rw [Nat.zero_mul, Nat.zero_add,
        List.getElem?_append_left (by rwa [List.length_replicate]),
        List.getElem?_eq_getElem (by rwa [List.length_replicate]),
        List.getElem_replicate, h]
    | succ i =>
      rw [List.getElem?_cons_succ] at h
      rw [Nat.succ_mul, List.getElem?_append_right (by rw [List.length_replicate]; omega),
        List.length_replicate, show i * s + s + j - s = i * s + j by omega]
      exact ih h

variable {x : A → ℕ}

theorem broadcast_word (S : Ports) (hx : Numbering (A := A) x) (a : A → E) :
    broadcast (Fintype.card S) (symbols hx a) =
      symbols (hx.blocks S) (fun i => a i.1) := by
  apply symbols_eq (hx.blocks S)
  · rw [broadcast_length, symbols_length, grid_card]
  intro i
  exact broadcast_at (symbols_at hx a i.1) ((natural_order S).lt i.2)

theorem repeated_word (S : Ports) (r : ℕ) (hx : Numbering (A := A) x) (a : Wire A Q) :
    (broadcast (Fintype.card S))^[r] (symbols hx a) =
      symbols (hx.region S r) (Entrance.repetition S r a) := by
  induction r generalizing A with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply, broadcast_word, Entrance.repetition]
    exact ih _ _

end

section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

/-!
## Bounds at every intermediate state of the classical input and output passes
-/

theorem symbol_passes {a : I → Bits} {b : E → Bits} [Finite E]
    {l : I → List E} {j : I → ℕ} {f : List E → List E} (m : ℕ) (hm : 0 < m)
    (hl : Fast a (lists b) l) (hj : Fast a unary j) (hf : Fast (lists b) (lists b) f)
    (he : ∀ s, (f s).length ≤ s.length * m)
    (hp : Bound (FinitePrecision.BitTime.length a) fun x => m ^ j x) :
    Fast a (lists b) fun x => f^[j x] (l x) := by
  let := Fintype.ofFinite E
  have hk (s : List E) (n : ℕ) : (f^[n] s).length ≤ s.length * m ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ, ← Nat.mul_assoc]
      exact (he _).trans (Nat.mul_le_mul_right _ ih)
  have hr := ((hl.size.mul hp).mul (Bound.const _ (stride b))).succ
  refine Fast.iterate (s := fun x i => f^[i] (l x)) hj hl hf
    (fun _ _ _ => (Function.iterate_succ_apply' ..).symm) hr ?_
  intro x i hi
  apply (list_bound b _).trans
  exact Nat.succ_le_succ (Nat.mul_le_mul_right _
    ((hk _ _).trans (Nat.mul_le_mul (count_le _ _) (Nat.pow_le_pow_right hm hi))))

theorem broadcast_fast (a : E → Bits) (s : ℕ) :
    Fast (lists a) (lists a) (broadcast s) := by
  have hv (n : ℕ) : Fast a (lists a) (fun x => List.replicate n x) := by
    induction n with
    | zero => exact Fast.const []
    | succ n ih =>
      apply (Fast₂.cons.comp (Fast.identity _) ih).of_eq
      exact fun _ => List.replicate_succ.symm
  have hh : Fast₂ (lists a) a (lists a) (fun _ x => List.replicate s x) :=
    (hv s).comp Fast.snd
  exact (Fast.identity _).flatMap hh

theorem broadcast_levels_fast {a : I → Bits} {b : E → Bits} [Finite E]
    {l : I → List E} {j : I → ℕ} (s : ℕ) (hs : 0 < s)
    (hl : Fast a (lists b) l) (hj : Fast a unary j)
    (hp : Bound (FinitePrecision.BitTime.length a) fun x => 2 ^ j x) :
    Fast a (lists b) fun x => (broadcast s)^[j x] (l x) :=
  symbol_passes s hs hl hj (broadcast_fast b s)
    (fun x => (broadcast_length _ x).le) (fixed_exp s hp)

/-!
## Computing the classical schedule from the same machine input
-/

def levels (c : ℕ) (p : Request E) := rounds c p.1.1 (count p.2)

theorem levels_query (c : ℕ) (u : Net G J A B) (k : ℕ) :
    levels c (query u k) = rounds c k u.events.length := by
  rw [levels, query, count_encode]

theorem height_fast (a : E → Bits) (c : ℕ) :
    Fast (input a) unary (levels c) :=
  rounds_fast c (Fast.fst.comp Fast.fst) ((count_fast _).comp Fast.snd)

theorem height_bound (a : E → Bits) (c : ℕ) :
    Bound (FinitePrecision.BitTime.length (input a)) (fun p => 2 ^ levels c p) :=
  rounds_bound c (Fast.fst.comp Fast.fst) ((count_fast _).comp Fast.snd)

def payload (a : E → Bits) := both (input a) (lists flag)

theorem payload_bound (a : E → Bits) (c : ℕ) :
    Bound (FinitePrecision.BitTime.length (payload a)) (fun p => 2 ^ levels c p.1) := by
  have h : Fast (payload a) (input a) Prod.fst := Fast.fst
  exact h.size.trans ((height_bound a c).pull Prod.fst)

theorem payload_length (a : E → Bits) (p : Request E) (s : Bits) :
    (payload a (p, s)).length = 2 * (input a p).length + 4 * s.length + 2 := by
  have h (l : Bits) : (lists flag l).length = 4 * l.length + 1 := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [lists_cons, ih, List.length_cons, show (flag x).length = 1 from rfl]
      omega
  rw [payload, both, pair_length]
  dsimp only
  rw [h]
  omega

theorem flag_injective : Function.Injective flag := fun _ _ h => (List.cons.inj h).1

theorem payload_injective (M : Printer G K) : Function.Injective (payload M.read) :=
  both_inj M.request_unique (lists_inj flag_injective)

/-!
## Both classical machines are polynomial in the original circuit request
-/

def terminalCapacity (a : E → Bits) (c : ℕ) (p : Request E) :=
  (input a p).length * (13 ^ levels c p * 5)

theorem capacity_bound (a : E → Bits) (c : ℕ) :
    Bound (FinitePrecision.BitTime.length (input a)) (terminalCapacity a c) :=
  (Bound.same _).mul ((fixed_exp 13 (height_bound a c)).mul (Bound.const _ 5))

structure Processor where
  program : FinitePrecision.BitTime.Block
  cost : Polynomial ℕ

def Processor.Runs (P : Processor) (a : E → Bits) (p : Request E) (x y : Bits) :=
  Nonempty (TM2OutputsInTime P.program.bundle (payload a (p, x))
    (some (lists flag y)) (P.cost.eval (input a p).length))

theorem Processor.unique {P : Processor} {a : E → Bits} {p : Request E} {x y z : Bits}
    (h : P.Runs a p x y) (g : P.Runs a p x z) : y = z := by
  obtain ⟨hy⟩ := h
  obtain ⟨hz⟩ := g
  have he := terminal_unique (y := haltList P.program.bundle (lists flag y))
    (z := haltList P.program.bundle (lists flag z)) hy.toEvalsTo hz.toEvalsTo rfl rfl
  exact lists_inj flag_injective (congrArg (fun d : P.program.bundle.Cfg => d.stk Lane.main) he)

theorem processor (a : E → Bits) (c : ℕ) {f : Request E × Bits → Bits}
    (h : Fast (payload a) (lists flag) f) :
    ∃ P : Processor, ∀ p (s : Bits), s.length ≤ terminalCapacity a c p →
      P.Runs a p s (f (p, s)) := by
  have hd := (Bound.affine (FinitePrecision.BitTime.length (input a)) 2 0).add
    ((Bound.const _ 4).mul (capacity_bound a c))
  obtain ⟨q, hq⟩ := hd.add (Bound.const _ 2)
  obtain ⟨_, M, _, ⟨r, hr⟩, hf⟩ := h
  refine ⟨⟨M, r.comp q + 1⟩, ?_⟩
  intro p s hs
  have hk : (payload a (p, s)).length ≤ q.eval (input a p).length := by
    rw [payload_length]
    apply le_trans _ (hq p)
    exact Nat.add_le_add_right
      (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left 4 hs)) 2
  unfold Processor.Runs
  dsimp only
  rw [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_comp]
  exact ((hf (p, s) []).mono ((hr _).trans (monotone_eval r hk))).finish

/-!
## The recursive ballot and both digit maps are finite classical operations
-/

theorem ballot_word (R : Reader G S m) [Nonempty S] (zero : Q) (r : ℕ)
    {x : A → ℕ} (hx : Numbering (A := A) x) (a : Wire (region S r A) Q) :
    (groups S R.vote zero)^[r] (symbols (hx.region S r) a) =
      symbols hx (R.ballot r A a) := by
  induction r generalizing A with
  | zero => rfl
  | succ r ih =>
    change (groups S R.vote zero)^[r + 1] (symbols ((hx.blocks S).region S r) a) = _
    rw [Function.iterate_succ_apply', ih (hx.blocks S) a, groups_word S]
    rfl

theorem digit_word (a : Adapter Q (words S T)) [Nonempty S] (zero : T)
    {x : A → ℕ} (hx : Numbering (A := A) x) (v : Wire (grid A S) T) :
    groups S a.report zero (symbols (hx.blocks S) v) = symbols hx (a.read v) :=
  groups_word S a.report zero hx v

theorem ballot_fast (R : Reader G S m) [Nonempty S] (zero : Q)
    {a : I → Bits} {l : I → List Q} {j : I → ℕ}
    (e : Q ≃ Fin n) (hl : Fast a (lists (symbol e)) l) (hj : Fast a unary j) :
    Fast a (lists (symbol e)) fun x => (groups S R.vote zero)^[j x] (l x) := by
  have hv := groups_fast S (symbol_tests e) (symbol e) R.vote zero
  refine symbol_passes 1 Nat.zero_lt_one hl hj hv ?_ ?_
  · intro s
    rw [groups_length, Nat.mul_one]
    exact Nat.div_le_self _ _
  simpa only [one_pow] using Bound.const (FinitePrecision.BitTime.length a) 1

end

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

noncomputable section

variable {I J : Type}

open PhysicalClock

namespace Thirteen

attribute [local instance] prime jrjoint2321Inst1 jrjoint34one jrjoint34five
attribute [local irreducible] SignedClock.limit

open CircuitCode Turing FinitePrecision.BitTime

local notation "U" => LevelReduction.one
local notation "Sites" => positionsOf (Fin 13)
local notation "Q₁" => fieldPorts 17

/-!
## Word-level interfaces for the preparation and measurement hardware
-/

def logicalWord {A : Ports} (x : LevelReduction.Wire A bit) : Bits :=
  symbols (natural_order A) x

theorem ordered_hardware (r : ℕ) (A : Ports) :
    Numbering (A := bundle r A) (orderBits r A) :=
  hardware_order U Sites five r A

def hardwareWord {A : Ports} (r : ℕ) (x : LevelReduction.Wire (bundle r A) bit) : Bits :=
  symbols (ordered_hardware r A) x

def prepareWord (r : ℕ) (x : Bits) : Bits :=
  broadcast (Fintype.card five) ((broadcast (Fintype.card Sites))^[r]
    (broadcast (Fintype.card U) x))

def recoverWord (r : ℕ) (x : Bits) : Bits :=
  groups U liftBit.report (0 : ZMod 17) ((groups Sites sourceDecoder.vote (0 : ZMod 17))^[r]
    (groups five panel.report false x))

theorem prepare_word {A : Ports} (r : ℕ) (x : LevelReduction.Wire A bit) :
    prepareWord r (logicalWord x) = hardwareWord r (supply r x) := by
  let a := Entrance.duplicate (S := U) (Q := bit) x
  let n := (natural_order A).blocks U
  have e : broadcast (Fintype.card U) (logicalWord x) = symbols n a :=
    broadcast_word U (natural_order A) x
  have h := (congrArg ((broadcast (Fintype.card Sites))^[r]) e).trans
    (repeated_word Sites r n a)
  exact (congrArg (broadcast (Fintype.card five)) h).trans
    (broadcast_word five (n.region Sites r) (Entrance.repetition Sites r a))

theorem recover_word {B : Ports} (r : ℕ) (x : LevelReduction.Wire (bundle r B) bit) :
    recoverWord r (hardwareWord r x) = logicalWord (tallyBits r B x) := by
  let h := (natural_order B).blocks U
  have e := digit_word panel false (h.region Sites r) x
  have f := ballot_word sourceDecoder (0 : ZMod 17) r h (panel.read x)
  have g := digit_word liftBit (0 : ZMod 17) (natural_order B)
    (sourceDecoder.ballot r (grid B U) (panel.read x))
  change groups U liftBit.report (0 : ZMod 17) ((groups Sites sourceDecoder.vote
    (0 : ZMod 17))^[r] (groups five panel.report false
      (symbols ((h.region Sites r).blocks five) x))) = _
  rw [e, f]
  exact g

/-!
## Polynomial-time initialization and final decoding of the complete machine
-/

section

variable {E : Type} (c : ℕ) (a : E → Bits)

def before (p : Request E × Bits) := prepareWord (levels c p.1) p.2

def after (p : Request E × Bits) := recoverWord (levels c p.1) p.2

theorem before_fast : Fast (payload a) (lists flag) (before (E := E) c) := by
  have hl : Fast (payload a) (lists flag) Prod.snd := Fast.snd
  have h := (height_fast a c).comp (Fast.fst (b := lists flag))
  have hf := (broadcast_fast flag (Fintype.card U)).comp hl
  have hr := broadcast_levels_fast (Fintype.card Sites) Fintype.card_pos hf h
    (payload_bound a c)
  exact (broadcast_fast flag (Fintype.card five)).comp hr

theorem after_fast : Fast (payload a) (lists flag) (after (E := E) c) := by
  let e := Fintype.equivFin Q₁
  have hl : Fast (payload a) (lists flag) Prod.snd := Fast.snd
  have h := (height_fast a c).comp (Fast.fst (b := lists flag))
  have hf := (groups_fast five flag_tests (symbol e) panel.report false).comp hl
  have hr := ballot_fast sourceDecoder (0 : ZMod 17) e hf h
  exact (groups_fast U (symbol_tests e) flag liftBit.report (0 : ZMod 17)).comp hr

variable {K : Alphabet bit} {A B : Ports}

theorem before_exact (u : Net K J A B) (k : ℕ) (x : LevelReduction.Wire A bit) :
    let r := rounds c k u.events.length
    before c (query u k, logicalWord x) = hardwareWord r (supply r x) := by
  dsimp only [before]
  rw [levels_query, prepare_word]

theorem after_exact (u : Net K J A B) (k : ℕ)
    (x : LevelReduction.Wire (bundle (rounds c k u.events.length) B) bit) :
    after c (query u k, hardwareWord _ x) =
      logicalWord (tallyBits (rounds c k u.events.length) B x) := by
  dsimp only [after]
  rw [levels_query, recover_word]

end

/-!
## Both boundary words fit within the closed polynomial running time
-/

section

variable {K : Alphabet bit} {A B : Ports} (c : ℕ) (a : K.Symbol → Bits)
    (u : Net K J A B) (k : ℕ)

theorem logical_inj (A : Ports) : Function.Injective (@logicalWord A) :=
  symbols_inj (natural_order A)

theorem hardware_inj (r : ℕ) (A : Ports) : Function.Injective (@hardwareWord A r) :=
  symbols_inj (ordered_hardware r A)

theorem logical_length (x : LevelReduction.Wire A bit) :
    (logicalWord x).length = Fintype.card A :=
  symbols_length (natural_order A) x

theorem hardware_length {r : ℕ} (x : LevelReduction.Wire (bundle r A) bit) :
    (hardwareWord r x).length = Fintype.card A * (13 ^ r * 5) :=
  (symbols_length (ordered_hardware r A) x).trans (bundle_card _ _)

theorem input_fits (x : LevelReduction.Wire A bit) :
    (logicalWord x).length ≤ terminalCapacity a c (query u k) := by
  have hp : 0 < 13 ^ levels c (query u k) * 5 := by positivity
  rw [logical_length, terminalCapacity]
  apply le_trans _ (Nat.le_mul_of_pos_right _ hp)
  rw [query_length]
  omega

theorem measurement_fits
    (x : LevelReduction.Wire (bundle (rounds c k u.events.length) B) bit) :
    (hardwareWord _ x).length ≤ terminalCapacity a c (query u k) := by
  rw [hardware_length, terminalCapacity, levels_query]
  apply Nat.mul_le_mul_right
  rw [query_length]
  omega

theorem classical_endpoints (K : Alphabet bit) (a : K.Symbol → Bits) (c : ℕ) :
    ∃ L R : Processor, ∀ {J : Type} {A B : Ports} (u : Net K J A B) (k : ℕ),
      let r := rounds c k u.events.length
      (∀ x : LevelReduction.Wire A bit,
        L.Runs a (query u k) (logicalWord x) (hardwareWord r (supply r x))) ∧
      (∀ y : LevelReduction.Wire (bundle r B) bit,
        R.Runs a (query u k) (hardwareWord r y) (logicalWord (tallyBits r B y))) := by
  obtain ⟨L, hl⟩ := processor a c (before_fast c a)
  obtain ⟨R, hr⟩ := processor a c (after_fast c a)
  refine ⟨L, R, fun {_ _ _} v i => ⟨fun x => ?_, fun y => ?_⟩⟩
  · have h := hl (query v i) _ (input_fits c a v i x)
    rw [before_exact] at h
    exact h
  have h := hr (query v i) _ (measurement_fits c a v i y)
  rw [after_exact] at h
  exact h

end

/-!
## Operational meaning of a protected job with three classical machines
-/

section

/-- The printer emits the schedule. The initializer and measurement
processor operate on the pins of precisely that schedule. Accuracy holds
for every result of those machines, including every measurement word
outside the classical code. -/
structure Execution {K W : Alphabet bit} (M : Printer K W) (L R : Processor)
    (C : Entrance.Budget) {A B : Ports} (u : Net K J A B) (n k r : ℕ) {D : Ports}
    (z : Rows W D (bundle r A) (bundle r B)) (q ε : ℝ) : Prop where
  printed : M.Fabricates u k z (orderBits r A) (orderBits r B)
  once : z.net.events.Nodup
  timed : z.net.Timed
  cost : C.Holds u z.net n ε
  start : ∀ x : LevelReduction.Wire A bit,
    L.Runs M.read (query u k) (logicalWord x) (hardwareWord r (supply r x))
  finish : ∀ y : LevelReduction.Wire (bundle r B) bit,
    R.Runs M.read (query u k) (hardwareWord r y) (logicalWord (tallyBits r B y))
  accurate : ∀ (x : LevelReduction.Wire A bit) (w : LevelReduction.Wire (bundle r A) bit),
    L.Runs M.read (query u k) (logicalWord x) (hardwareWord r w) →
    ∀ g : LevelReduction.Wire (bundle r B) bit → LevelReduction.Wire B bit,
    (∀ y, R.Runs M.read (query u k) (hardwareWord r y) (logicalWord (g y))) →
    ∀ (O : Type) [Fintype O] [DecidableEq O] (f : LevelReduction.Wire B bit → O),
      physicalAccuracy z w (f ∘ g) (Entrance.expected u x f) q ε

variable {K W : Alphabet bit} {A B : Ports} {u : Net K J A B}
    {M : Printer K W} {C : Entrance.Budget} {L R : Processor}
    {n k r : ℕ} {D : Ports} {z : Rows W D (bundle r A) (bundle r B)} {q ε : ℝ}

theorem ProtectedFile.execute (h : ProtectedFile M C u n k r z q ε)
    (hl : ∀ x : LevelReduction.Wire A bit,
      L.Runs M.read (query u k) (logicalWord x) (hardwareWord r (supply r x)))
    (hr : ∀ y : LevelReduction.Wire (bundle r B) bit,
      R.Runs M.read (query u k) (hardwareWord r y) (logicalWord (tallyBits r B y))) :
    Execution M L R C u n k r z q ε := by
  refine ⟨h.printed, h.once, h.timed, h.cost, hl, hr, ?_⟩
  intro x w hw g hg O _ _ f
  have he : w = supply r x := hardware_inj r A (Processor.unique hw (hl x))
  have hd : g = tallyBits r B :=
    funext fun y => logical_inj B (Processor.unique (hg y) (hr y))
  rw [he, hd]
  exact h.robust x O f

theorem Execution.protectedFile (h : Execution M L R C u n k r z q ε) :
    ProtectedFile M C u n k r z q ε :=
  ⟨h.printed, h.once, h.timed, h.cost,
    fun x => h.accurate x _ (h.start x) _ h.finish⟩

theorem Execution.distribution (h : Execution M L R C u n k r z q ε)
    (x : LevelReduction.Wire A bit) :
    physicalAccuracy z (supply r x) (tallyBits r B) (Entrance.expected u x id) q ε :=
  h.protectedFile.robust x _ id

end

/-!
## From the final machine tape back to the exact clock and predecessor records
-/

section

variable {K W : Alphabet bit} {A B : Ports} {u : Net K J A B}
    {M : Printer K W} {C : Entrance.Budget} {L R : Processor}
    {n k r : ℕ} {D : Ports} {z : Rows W D (bundle r A) (bundle r B)} {q ε : ℝ}

theorem Execution.schedule (h : Execution M L R C u n k r z q ε) :
    ∃ (l : List (Token W.Symbol)) (p : Wiring W),
      M.Halts (query u k) l ∧ l.foldl Wiring.next [] = [p] ∧
      p.size = z.net.events.length ∧ p.ticks = z.net.ticks ∧
      p.inputs = Fintype.card A * (13 ^ r * 5) ∧
      p.outputs = Fintype.card B * (13 ^ r * 5) ∧
      Indexed z.net (orderBits r A) (orderBits r B) p := by
  obtain ⟨l, hl, hs⟩ := h.printed
  obtain ⟨p, hp, hz⟩ := hs.parse h.once
  obtain ⟨f, hf, _⟩ := hz.realize
  have he := hf.length_eq
  rw [List.length_map, List.length_range] at he
  exact ⟨l, p, hl, hp [], he.symm, hz.ticks, hz.inputs.trans (bundle_card r A),
    hz.outputs.trans (bundle_card r B), hz⟩

theorem Execution.graph (h : Execution M L R C u n k r z q ε)
    {l : List (Token W.Symbol)} {p : Wiring W}
    (hl : M.Halts (query u k) l) (hp : l.foldl Wiring.next [] = [p]) :
    Indexed z.net (orderBits r A) (orderBits r B) p := by
  obtain ⟨t, v, ht, hv, _, _, _, _, he⟩ := h.schedule
  rw [hl.canonical ht, hv] at hp
  rwa [← (List.cons.inj hp).1]

theorem Execution.same (h : Execution M L R C u n k r z q ε)
    {A' B' : Ports} {v : Rows W I A' B'} {x : A' → ℕ} {y : B' → ℕ}
    (g : M.Fabricates u k v x y) (hv : v.net.events.Nodup) :
    SameGraph z.net (orderBits r A) (orderBits r B) v.net x y z.net.events.length :=
  h.printed.same g h.once hv

end

/-!
## Correctness for externally assigned pins
-/

theorem physicalAccuracy_transport {Q A B X Y : Ports} {W : Alphabet Q}
    [DecidableEq J] [DecidableEq I] {u : Rows W J A B} {v : Rows W I X Y}
    {i : A ≃ X} {o : B ≃ Y} {f : J → ℕ} {g : I → ℕ} {n : ℕ} {q ε : ℝ}
    {O : Type} [Fintype O] [DecidableEq O] {ideal : O → ℝ}
    {x : LevelReduction.Wire A Q} {a : LevelReduction.Wire B Q → O}
    {b : LevelReduction.Wire Y Q → O}
    (h : Exchange u v i o f g n) (he : ∀ y, a y = b (move Q o y))
    (hp : physicalAccuracy u x a ideal q ε) :
    physicalAccuracy v (move Q i x) b ideal q ε := by
  constructor
  · intro Ω _ P hr d
    obtain ⟨R, c, hc, eq⟩ := h.stochastic x a b he P hr d
    rw [← eq]
    exact hp.1 Ω R hc c
  intro η h₀ h₁ d hd
  obtain ⟨c, hc, eq⟩ := h.coherent x a b he d hd
  rw [← eq]
  exact hp.2 η h₀ h₁ c hc

/-- Every requested input and every measured word has an actual result.
The accuracy clause ranges over all results of those computations. -/
structure Installed {K W : Alphabet bit} (M : Printer K W) (L R : Processor)
    (C : Entrance.Budget) {A B : Ports} (u : Net K J A B) (n k : ℕ) (p : Wiring W)
    [DecidableEq I] {X Y : Ports} (v : Rows W I X Y) {a : X → ℕ} {b : Y → ℕ}
    (l : FitsTable p.table v a b) (q ε : ℝ) : Prop where
  once : v.net.events.Nodup
  timed : v.net.Timed
  gates : v.net.events.length = p.size
  ticks : v.net.ticks = p.ticks
  cost : C.Holds u v.net n ε
  start : ∀ x : LevelReduction.Wire A bit, ∃ w : LevelReduction.Wire X bit,
    L.Runs M.read (query u k) (logicalWord x) (symbols l.first w)
  finish : ∃ g : LevelReduction.Wire Y bit → LevelReduction.Wire B bit,
    ∀ y, R.Runs M.read (query u k) (symbols l.last y) (logicalWord (g y))
  accurate : ∀ (x : LevelReduction.Wire A bit) (w : LevelReduction.Wire X bit),
    L.Runs M.read (query u k) (logicalWord x) (symbols l.first w) →
    ∀ g : LevelReduction.Wire Y bit → LevelReduction.Wire B bit,
    (∀ y, R.Runs M.read (query u k) (symbols l.last y) (logicalWord (g y))) →
    ∀ (O : Type) [Fintype O] [DecidableEq O] (f : LevelReduction.Wire B bit → O),
      physicalAccuracy v w (f ∘ g) (Entrance.expected u x f) q ε

/-!
## End-to-end uniformity of synthesis, protection, preparation and readout
-/

theorem executable_entries (W : Alphabet bit) (hw : Script.Complete W) :
    ∃ q : ℝ, 0 < q ∧
    ∀ (K : Alphabet bit) [Finite K.Symbol], PolySource K →
    ∃ (M : Printer K W) (L R : Processor) (C : Entrance.Budget) (c : ℕ),
    ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
    u.Timed → ∀ (k : ℕ) (ε : ℝ), Precision k ε →
      let r := rounds c k u.events.length
      ∃ (I : Ports) (z : Rows W I (bundle r A) (bundle r B)),
        Execution M L R C u u.space k r z q ε := by
  obtain ⟨q, hq, hv⟩ := polytime_entries W hw
  refine ⟨q, hq, ?_⟩
  intro K _ hk
  obtain ⟨M, C, c, h⟩ := hv K hk
  obtain ⟨L, R, hh⟩ := classical_endpoints K M.read c
  refine ⟨M, L, R, C, c, ?_⟩
  intro J A B _ _ u ht k ε hp
  obtain ⟨I, z, hz⟩ := h J A B u ht k ε hp
  exact ⟨I, z, hz.execute (hh u k).1 (hh u k).2⟩

theorem executable_mixed (W : Alphabet bit) (hw : Script.Complete W) :
    ∃ q : ℝ, 0 < q ∧
    ∀ (K : Alphabet bit) [Finite K.Symbol], Source K →
    ∃ (M : Printer K W) (L R : Processor) (C : Entrance.Budget) (c : ℕ),
    ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
    u.Timed → ∀ (k : ℕ) (ε : ℝ), Precision k ε →
      let r := rounds c k u.events.length
      ∃ (I : Ports) (z : Rows W I (bundle r A) (bundle r B)),
        Execution M L R C u u.space k r z q ε := by
  obtain ⟨q, hq, h⟩ := executable_entries W hw
  exact ⟨q, hq, fun K _ hk => h K hk.poly⟩

theorem executable_poly_universal (W : Alphabet bit) (hw : Script.Complete W) :
    ∃ q : ℝ, 0 < q ∧
    ∀ K : Target.SetUp bit, K.Valid → K.letters.Finite →
    FinitePrecision.PolySet K.letters →
    ∃ (M : Printer (Target.source K) W) (L R : Processor)
      (C : Entrance.Budget) (c : ℕ),
    ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B),
    u.Timed → ∀ (k : ℕ) (ε : ℝ), Precision k ε →
      let r := rounds c k u.events.length
      ∃ (I : Ports) (z : Rows W I (bundle r A) (bundle r B)),
        Execution M L R C u (Fintype.card A) k r z q ε := by
  obtain ⟨q, hq, hv⟩ := executable_entries W hw
  refine ⟨q, hq, fun K hk hf ha => ?_⟩
  let := source_finite hf
  obtain ⟨M, L, R, C, c, h⟩ := hv _ (source_poly hk ha)
  refine ⟨M, L, R, C, c, fun J A B u ht k ε hp => ?_⟩
  obtain ⟨hA, hB⟩ := Target.source_ports hk u
  obtain ⟨I, z, hz⟩ := h J A B u ht k ε hp
  rw [(Target.source_width u).1] at hz
  exact ⟨I, z, hz⟩

theorem executable_universal (W : Alphabet bit) (hw : Script.Complete W) :
    ∃ q : ℝ, 0 < q ∧
    ∀ K : Target.SetUp bit, K.Valid → K.letters.Finite →
    FinitePrecision.AlgebraicSet K.letters →
    ∃ (M : Printer (Target.source K) W) (L R : Processor)
      (C : Entrance.Budget) (c : ℕ),
    ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B),
    u.Timed → ∀ (k : ℕ) (ε : ℝ), Precision k ε →
      let r := rounds c k u.events.length
      ∃ (I : Ports) (z : Rows W I (bundle r A) (bundle r B)),
        Execution M L R C u (Fintype.card A) k r z q ε := by
  obtain ⟨q, hq, h⟩ := executable_poly_universal W hw
  exact ⟨q, hq, fun K hk hf ha => h K hk hf ha.poly⟩

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
