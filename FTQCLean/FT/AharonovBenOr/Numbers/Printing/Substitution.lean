/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Computable.Compiler

/-!
# Printing a substituted circuit

Substitution of printed scripts in one pass over the instruction list, and the printing of mixed
operations and dilations.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision FinitePrecision.BitTime
open Turing

variable {Q A B C D : Ports} {G H : Alphabet Q} {I J E F : Type}
    {m n w t d : ℕ}

section

open Program

/-!
## From the numeric compiler to a printer for all algebraic unitaries
-/

section

variable {X : Type} [Fintype X] [DecidableEq X] {L : Layout Q X}
    {S : Set (Matrix.unitaryGroup X ℂ)}

def Unitaries (G : Alphabet Q) (L : Layout Q X) :=
  ∀ U : Matrix.unitaryGroup X ℂ, Algebraic U.val →
    Generates G L L (KrausFamily.single U.val).map

theorem print_unitaries [Nonempty X] (B : Builder G L S w) (hw : 0 < w)
    (hs : AlgebraicSet S) : Unitaries G L :=
  fun U hu => print_poly_unitaries B hw hs.poly U hu.polynomial

end

/-!
## Printing unitary dilations with their initial and final operations
-/

section

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {L : Layout Q X} {M : Layout Q (Y × Z)} {N : Layout Q Y}

theorem Unitaries.dilate (h : Unitaries G M) (P : Program G L M) (R : Program G M N)
    {A : Matrix (Y × Z) X ℂ} (ha : Aᴴ * A = 1)
    (hp : P.channel.map = (KrausFamily.single A).map)
    (hr : R.channel.map = (KrausFamily.traceRight Y Z).map)
    (T : KrausFamily X Y) (ht : T.IsTP) (ea : Algebraic A)
    (et : AlgebraicKraus T) (j : T.Index ↪ Z) : Generates G L N T.map := by
  obtain ⟨U, hu, he⟩ := algebraic_environment P R ha hp hr T ht ea et j
  rw [← he]
  exact Generates.frame P R (h U hu)

omit [Fintype X] [DecidableEq X] in
theorem Unitaries.shrink (h : Unitaries G M) (P : Program G N M) (R : Program G M N)
    {A : Matrix (Y × Z) Y ℂ} (ha : Aᴴ * A = 1)
    (hp : P.channel.map = (KrausFamily.single A).map)
    (hr : R.channel.map = (KrausFamily.traceRight Y Z).map)
    (ea : Algebraic A) (z : Z) : Unitaries G N := by
  intro V hv
  exact h.dilate P R ha hp hr (KrausFamily.single V.val)
    (KrausFamily.isUnitary_single V.property).isTP ea (fun _ => hv)
    ⟨fun _ => z, fun _ _ _ => @Subsingleton.elim Unit _ _ _⟩

end

end

/-!
## Uniform clocks from bounded algebraic source menus
-/

section

open Script Program

def Source (G : Alphabet Q) :=
  ∀ g, 0 < arity (G.input g) (G.output g) ∧ AlgebraicKraus (G.gate g)

def Realizes (H : Alphabet Q) :=
  (∀ A : Ports, Nonempty A → ∃ w, Pulse H A w) ∧
  ∀ {A B : Ports} (T : Device Q A B), T.IsTP → AlgebraicKraus T →
    Generates H (bus Q A) (bus Q B) T.map

def Choice (G H : Alphabet Q) (g : G.Symbol) (w d : ℕ) :=
  ∃ u : ℕ → Script H (G.input g) (G.output g), Printed u ∧
    (Pulse H (G.input g) w ∨ Pulse H (G.output g) w) ∧
    ∀ k, (u k).Charge w (clock w d k) ∧
      Diamond ((u k).ideal.map - (G.gate g).map) (FinitePrecision.radius k)

theorem Choice.mono {g : G.Symbol} {w' d' : ℕ}
    (h : Choice G H g w d) (hw : w ≤ w') (hd : d ≤ d') : Choice G H g w' d' := by
  obtain ⟨u, hu, hp, he⟩ := h
  exact ⟨u, hu, hp.imp (·.mono hw) (·.mono hw), fun k =>
    ⟨(he k).1.mono hw (clock_mono hw hd _), (he k).2⟩⟩

theorem choice_of_generation {g : G.Symbol}
    (hn : 0 < arity (G.input g) (G.output g))
    (hh : ∀ A : Ports, Nonempty A → ∃ w, Pulse H A w)
    (gen : Generates H (bus Q (G.input g)) (bus Q (G.output g)) (G.gate g).map) :
    ∃ w d, Choice G H g w d := by
  obtain ⟨w, d, P, _, hp, he⟩ := gen
  have hold : ∃ z, Pulse H (G.input g) z ∨ Pulse H (G.output g) z := by
    rcases lt_max_iff.mp hn with h | h
    · obtain ⟨z, hz⟩ := hh _ (Fintype.card_pos_iff.mp h)
      exact ⟨z, .inl hz⟩
    obtain ⟨z, hz⟩ := hh _ (Fintype.card_pos_iff.mp h)
    exact ⟨z, .inr hz⟩
  obtain ⟨z, hz⟩ := hold
  refine ⟨w + z, d, fun k => (P k).net, hp,
    hz.imp (·.mono (by omega)) (·.mono (by omega)), fun k => ?_⟩
  have h := (he k).1.mono (Nat.le_add_right w z) (clock_mono (Nat.le_add_right w z) le_rfl k)
  exact ⟨⟨(P k).timed, h.space, h.time, h.size⟩, (he k).2⟩

theorem choices (hg : Source G) (hh : Realizes H) (g : G.Symbol) :
    ∃ w d, Choice G H g w d :=
  choice_of_generation (hg g).1 hh.1 (hh.2 _ (G.complete g) (hg g).2)

end

/-!
## A single time-indexed substitution library on the physical occurrences
-/

section

open Script

structure Bank (G H : Alphabet Q) (w d : ℕ) where
  impl : ∀ k, Implementation G H (slots w (clock w d k))
  fits : ∀ k, (impl k).Fits (clock w d k) w
  close : ∀ k, (impl k).Approximates (FinitePrecision.radius k)
  printed : ∀ g, Printed (fun k => ((impl k).body g).forget)

theorem synchronize {g : G.Symbol} (h : Choice G H g w d) :
    ∃ u : ℕ → Script H (G.input g) (G.output g), Printed u ∧
      ∀ k, (u k).Charge w (slots w (clock w d k)) ∧ (u k).ticks = clock w d k ∧
        Diamond ((u k).ideal.map - (G.gate g).map) (FinitePrecision.radius k) := by
  obtain ⟨v, hv, hp, he⟩ := h
  obtain ⟨r⟩ := wait_exists hp
  refine ⟨r.pad d v, r.padded _ hv, fun k => ?_⟩
  obtain ⟨hc, ht, ha⟩ := r.pad_spec (he k).1
  exact ⟨hc, ht, by rw [ha]; exact (he k).2⟩

theorem bank_of_choices [Finite G.Symbol] (hg : ∀ g, 0 < arity (G.input g) (G.output g))
    (hh : ∀ g, ∃ w d, Choice G H g w d) :
    ∃ w d, 0 < w ∧ Nonempty (Bank G H w d) := by
  obtain ⟨w, d, hc⟩ := uniform_nat (p := Choice G H) hh
    (fun _ _ _ _ _ h hw hd => h.mono hw hd)
  have prep (g : G.Symbol) := synchronize ((hc g).mono (Nat.le_succ _) le_rfl)
  choose u hu ht using prep
  let L (k : ℕ) : Implementation G H (slots (w + 1) (clock (w + 1) d k)) :=
    ⟨fun g => (u g k).place (ht g k).1.size⟩
  refine ⟨w + 1, d, Nat.succ_pos _, ⟨⟨L, fun k => ?_, ?_, ?_⟩⟩⟩
  · exact ⟨fun g => (u g k).place_once _, fun g => ((u g k).place_timed _).mpr (ht g k).1.timed,
      fun g => ((u g k).place_ticks _).trans (ht g k).2.1,
      fun g => ((u g k).place_space _).trans_le
        ((ht g k).1.space.trans (Nat.le_mul_of_pos_left _ (hg g)))⟩
  · intro k g
    simp only [L, place_ideal]
    exact (ht g k).2.2
  intro g
  simp only [L, place_forget]
  exact hu g

theorem build_bank [Finite G.Symbol] (hg : Source G) (hh : Realizes H) :
    ∃ w d, 0 < w ∧ Nonempty (Bank G H w d) :=
  bank_of_choices (fun g => (hg g).1) (choices hg hh)

end

/-!
## Printing the substituted circuit by a single pass over its postfix description
-/

def symbol (e : E ≃ Fin n) (i : E) := index n (e i)

theorem symbol_inj (e : E ≃ Fin n) : Function.Injective (symbol e) :=
  fun _ _ h => e.injective (Fin.ext (unary_inj h))

theorem select {a : F → Bits} [Inhabited F] (e : E ≃ Fin n) {f : E → ℕ → F}
    (h : ∀ i, Fast unary a (f i)) : Fast₂ (symbol e) unary a f := by
  have he : Fast (symbol e) (index n) e :=
    (Fast.identity (index n)).change_input (g := e) (fun _ => rfl)
  have ht : Fast unary (array n a) (fun k j => f (e.symm j) k) :=
    Fast.array fun j => h _
  apply Fast₂.mk
  apply ((Fast₂.apply _ _).comp (ht.comp Fast.snd) (he.comp Fast.fst)).of_eq
  intro p
  simp

def substitute (v : E → ℕ → List (Token F)) (k : ℕ) (l : List (Token E)) : List (Token F) :=
  l.flatMap (Sum.elim (fun i => v i k) (fun r => [.inr r]))

theorem substitute_fast {a : E → Bits} {b : F → Bits}
    {v : E → ℕ → List (Token F)} (h : Fast₂ a unary (file b) v) :
    Fast₂ unary (file a) (file b) (substitute v) := by
  have hr : Fast₂ routeCode unary (file b) (fun r _ => [.inr r]) :=
    Fast₂.cons.comp ((Fast.inr routeCode).comp Fast.fst) (Fast.const [])
  have he := Fast₂.cases h hr
  apply Fast₂.mk
  exact Fast.snd.flatMap (he.comp Fast.snd (Fast.fst.comp Fast.fst))

namespace Bank

variable (R : Bank G H w d)

def body (g : G.Symbol) (k : ℕ) := encode ((R.impl k).body g)

theorem body_fast (e : G.Symbol ≃ Fin n) (b : H.Symbol → Bits) :
    Fast₂ (symbol e) unary (file b) R.body := by
  apply select
  intro i
  apply ((R.printed i).code b).of_eq
  exact fun _ => encode_forget _

theorem expand (u : Net G J A B) (k : ℕ) :
    substitute R.body k (encode u) = encode ((R.impl k).expand u) := by
  induction u with
  | gate j g =>
    simp only [Implementation.expand, encode, encode_index, substitute, List.flatMap_cons,
      Sum.elim_inl, List.flatMap_nil, List.append_nil, body]
  | thenDo u v hu hv | both u v hu hv =>
    simp only [substitute] at hu hv
    simp only [Implementation.expand, encode, substitute, List.flatMap_append, hu, hv,
      List.flatMap_cons, serial, parallel, Sum.elim_inr, List.flatMap_nil, List.append_nil]
  | wires u i o hu =>
    simp only [substitute] at hu
    simp only [Implementation.expand, encode, substitute, List.flatMap_append, hu,
      List.flatMap_cons, routing, Sum.elim_inr, List.flatMap_nil, List.append_nil]

end Bank

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

/-!
## Printing a mixed operation into a Definition 19 target

The work ports are fixed for the chosen Kraus presentation.
The padding argument also covers empty input and output registers.
-/

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

open FinitePrecision
open CircuitCode

variable {Q : Ports} {X Y : Type}

namespace Target

variable (T : SetUp Q)

local notation "T₁" => alphabet T
local notation "Cell" => Layout.atom Q
local notation "Vacuum" => Layout.nil Q
local notation "Active" => Script.bus Q T.arity

variable (L : Layout Q X) (M : Layout Q Y) [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y]

theorem print_poly_channel (h : T.Valid) (ha : PolySet T.letters)
    (K : KrausFamily X Y) (hk : K.IsTP) (he : Program.PolyKraus K) :
    Generates T₁ L M K.map := by
  classical
  let W := environment T K.Index
  let : Nonempty X := ⟨origin T L⟩
  let : Nonempty W.ports.Carrier := ⟨Sum.inr (none : Option K.Index)⟩
  let := occupied L W
  let := occupied M (L.pair W)
  let C := side M.ports (side L.ports (Ports.of (Option K.Index)))
  let : Nonempty C.Carrier := ⟨Sum.inr (Sum.inr (none : Option K.Index))⟩
  let : Nonempty (Y × (X × (Wire T.arity Q × (Option K.Index → Q)))) :=
    ⟨origin T (M.pair (L.pair W))⟩
  obtain ⟨B⟩ := builder T (M.pair (L.pair W)) C h
    (expose M.ports L.ports T.arity (Option K.Index))
  have ht : PolySet (letters T (M.pair (L.pair W)) C) := ha.placed.relabeling _
  have hs := print_poly_unitaries B (layerCost_pos _ _ _) ht
  obtain ⟨j⟩ := environment_code T h L K.Index
  have hb : (basisInclusion (inset T L M W))ᴴ * basisInclusion (inset T L M W) = 1 :=
    basisInclusion_isIsometry _
  exact hs.dilate (enter T L M W) (returnWork T M (L.pair W)) hb
    ((enter_exact T L M W).line.channel hb) (return_channel T M (L.pair W)) K hk
    (Program.algebraic_inclusion _).polynomial he j

theorem print_channel (h : T.Valid) (ha : AlgebraicSet T.letters)
    (K : KrausFamily X Y) (hk : K.IsTP) (he : Program.AlgebraicKraus K) :
    Generates T₁ L M K.map :=
  print_poly_channel T L M h ha.poly K hk he.poly

end Target

end

end FTQCLean.AharonovBenOr.LevelReduction

/-!
## Printing a mixed operation into the installed field-17 library
-/

namespace FTQCLean.AharonovBenOr.PolynomialMachine

noncomputable section

open LevelReduction ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame
open FinitePrecision CircuitCode

variable {p : ℕ} [Fact p.Prime] {I J X Y Z : Type}

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p
local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wₚ" => registers p

attribute [local instance] prime17

local notation "Q₁" => ZMod 17
local notation "G₁₇" => polynomialAlphabet 17
local notation "F₁" => fieldPorts 17

variable (L : Layout (fieldPorts 17) X) (M : Layout (fieldPorts 17) Y)

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

theorem print_poly_unitary [Occupied L] : PolyUnitaries G₁₇ L := by
  let := two_words L
  obtain ⟨w, B, hw, _⟩ := effective_builder L
  have h := print_poly_unitaries B hw (algebraic_gates X).poly
  let j := Function.Embedding.sectL X (origin (cell 17))
  exact h.shrink (allocate L (cell 17)) (release L (cell 17))
    (basisInclusion_isIsometry j) (allocate_channel L (cell 17)) (trace_channel L (cell 17))
    (Program.algebraic_inclusion _).polynomial (0 : Q₁)

theorem print_poly_channel (K : KrausFamily X Y) (hk : K.IsTP)
    (ha : Program.PolyKraus K) : Generates G₁₇ L M K.map := by
  classical
  let : Nonempty X := ⟨origin L⟩
  let E := registers 17 (Option K.Index)
  let hm := rightOccupied L E
  let hn := rightOccupied M (L.pair E)
  obtain ⟨j⟩ := environment_code L K.Index
  have hb : (basisInclusion (inset L M E))ᴴ * basisInclusion (inset L M E) = 1 :=
    basisInclusion_isIsometry _
  exact (print_poly_unitary (M.pair (L.pair E))).dilate (enter L M E) (returnWork M (L.pair E))
    hb ((enter_exact L M E).line.channel hb) (return_channel M (L.pair E)) K hk
    (Program.algebraic_inclusion _).polynomial ha j

theorem print_unitary [Occupied L] : Unitaries G₁₇ L :=
  fun U h => print_poly_unitary L U h.polynomial

theorem print_channel (K : KrausFamily X Y) (hk : K.IsTP)
    (ha : Program.AlgebraicKraus K) : Generates G₁₇ L M K.map :=
  print_poly_channel L M K hk ha.poly

end

end FTQCLean.AharonovBenOr.PolynomialMachine
