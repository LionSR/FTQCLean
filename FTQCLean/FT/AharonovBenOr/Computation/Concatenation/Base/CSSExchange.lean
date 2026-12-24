/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.Base.CSSLetters
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.Base.PrimeExchange

/-!
# The gates of the CSS alphabet and the universal letters express each other

Every gate of the alphabet `𝒢₁` is exactly a circuit of three ticks over the letters of `cssSetUp`,
and every instruction of the target hardware, the wait included, is exactly a circuit of three ticks
over `𝒢₁`. Both statements are equalities of channels. For the gates of the polynomial library and
the letters made from them this is the exchange at `p = 2`; what remains is the phase rotation.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q : Ports}

/-- A larger alphabet expresses at least the same gates. -/
theorem Alphabet.Expresses.mono {H H' G : Alphabet Q} {t : ℕ} (h : H.Expresses G t)
    (hc : H'.Contains H) : H'.Expresses G t := by
  intro g
  obtain ⟨v, hv, ht, hi⟩ := h g
  obtain ⟨v', hv', _, ht', _, hi'⟩ := hc.script v hv
  exact ⟨v', hv', ht'.trans ht, hi'.trans hi⟩

/-- An alphabet with one more gate contains the alphabet. -/
theorem Alphabet.adjoin_contains (G : Alphabet Q) {C : Ports} (S : Act Q C C) (hS : Sᴴ * S = 1) :
    (G.adjoin S hS).Contains G :=
  fun g => Alphabet.contains_self (G.adjoin S hS) (some g)

/-- An exact program stays exact over an alphabet with one more gate. -/
theorem Program.Exact.adjoin {G : Alphabet Q} {C : Ports} {S : Act Q C C} {hS : Sᴴ * S = 1}
    {X Y : Type} {L : Layout Q X} {M : Layout Q Y} {P : Program G L M} {V : Matrix Y X ℂ}
    (h : P.Exact V) : (P.adjoin (S := S) (hS := hS)).Exact V :=
  fun _ ht => h _ (Program.adjoin_act ht)

namespace Target

/-- More letters give a larger target alphabet. -/
theorem contains_of_subset {T : SetUp Q} {S : Set (Matrix.unitaryGroup (Wire T.arity Q) ℂ)}
    (h : T.letters ⊆ S) : (alphabet { T with letters := S }).Contains (alphabet T) := by
  let G := alphabet { T with letters := S }
  rintro (u | _ | _ | _)
  · exact Alphabet.contains_self G (.apply ⟨u.val, h u.property⟩)
  · exact Alphabet.contains_self G .wait
  · exact Alphabet.contains_self G .fresh
  exact Alphabet.contains_self G .discard

/-- The clocked target hardware of a finite set of letters has finitely many instructions. -/
theorem finite_symbol {T : SetUp Q} (h : T.letters.Finite) :
    Finite (alphabet T).clocked.Symbol := by
  have : Finite T.letters := h
  let f : Option (T.letters ⊕ Fin 3) → (alphabet T).clocked.Symbol
    | none => none
    | some (.inl u) => some (.apply u)
    | some (.inr 0) => some .wait
    | some (.inr 1) => some .fresh
    | some (.inr 2) => some .discard
  refine Finite.of_surjective f ?_
  rintro (_ | u | _ | _ | _)
  · exact ⟨none, rfl⟩
  · exact ⟨some (.inl u), rfl⟩
  · exact ⟨some (.inr 0), rfl⟩
  · exact ⟨some (.inr 1), rfl⟩
  exact ⟨some (.inr 2), rfl⟩

end Target

namespace ComputationCode.CSSBase

open Target TwoBlockSumBoundary.PolynomialFrame PrimeGates CSSMachine
open PolynomialMachine (Occupied)

local notation "Q₂" => fieldPorts 2
local notation "W" => cssSetUp

/-- The clocked target hardware whose letters are `letters`. -/
abbrev cssHardware : Alphabet (fieldPorts 2) := (alphabet cssSetUp).clocked

/-! ### Gates as circuits over the letters -/

/-- The target alphabet contains the target alphabet of the polynomial library at `p = 2`. -/
theorem contains_prime : (alphabet W).Contains (alphabet (PolynomialBase.primeSetUp 2)) :=
  contains_of_subset (T := PolynomialBase.primeSetUp 2) Set.subset_union_left

/-- The phase rotation, with four borrowed blanks. -/
theorem quarter_over_letters : ∃ v : Script (alphabet W) one one,
    v.Timed ∧ v.ticks = 3 ∧ v.ideal.map = (KrausFamily.single quarterGate).map := by
  have : Nonempty (Script.bus Q₂ one).ports := ⟨()⟩
  have : Nonempty (Script.bus Q₂ (PolynomialBase.Core.spare false)).ports := ⟨(0 : Fin 4)⟩
  let e : Spot := Fintype.equivOfCardEq (by decide)
  let u : (W).letters := ⟨turned e, .inr (.inl ⟨e, rfl⟩)⟩
  let P := Target.borrow W u (Wiring.divide (Q := Q₂) e)
  have hP : P.Line quarterGate := Target.borrow_line W u _ rfl
  exact ⟨P.net, P.timed, Target.borrow_time W _ _, hP.ideal quarter_gram⟩

/-- Every gate of `𝒢₁` is a circuit of three ticks over the letters. -/
theorem letters_express : (alphabet W).Expresses cssAlphabet 3
  | none => quarter_over_letters
  | some g => PolynomialBase.letters_express.mono contains_prime g

/-! ### Letters as circuits over the gates -/

/-- The phase rotation at one of five sites, in one tick. -/
theorem turned_exact (e : Spot) :
    ∃ P : Program cssAlphabet (Script.bus Q₂ five) (Script.bus Q₂ five),
      P.time = 1 ∧ P.Exact (turned e).val := by
  have : Occupied (Script.bus Q₂ (PolynomialBase.Core.spare false)) := ⟨⟨(0 : Fin 4)⟩⟩
  let w := Wiring.divide (Q := Q₂) e
  let P : Program cssAlphabet (Script.bus Q₂ one) (Script.bus Q₂ one) :=
    Program.vertex (G := cssAlphabet) none (Equiv.refl _) (Equiv.refl _)
  have hP : P.Exact quarterGate := Program.vertex_exact (G := cssAlphabet) none _ _ quarterGate rfl
  let rest : Program cssAlphabet _ _ :=
    (PolynomialMachine.hold (Script.bus Q₂ (PolynomialBase.Core.spare false))).adjoin
  have ht : rest.time = 1 :=
    (Net.adjoin_ticks _).trans (PolynomialMachine.hold_time _)
  exact ⟨(P.par rest ht.symm).route w w, Program.par_time P rest ht.symm,
    (hP.par (PolynomialMachine.hold_exact _).adjoin ht.symm).route w w⟩

/-- Both the phase rotation at one of five sites and its inverse take three ticks. -/
theorem turns_over_gates {u : Matrix.unitaryGroup (Wire five Q₂) ℂ} (hu : u ∈ turns) :
    ∃ v : Script cssAlphabet five five,
      v.Timed ∧ v.ticks = 3 ∧ v.ideal.map = (KrausFamily.single u.val).map := by
  have : Occupied (Script.bus Q₂ five) := ⟨⟨(0 : Fin 5)⟩⟩
  suffices h : ∃ P : Program cssAlphabet (Script.bus Q₂ five) (Script.bus Q₂ five),
      P.time = 3 ∧ P.Exact u.val by
    obtain ⟨P, ht, hP⟩ := h
    exact ⟨P.net, P.timed, ht, hP.line.ideal (Matrix.mem_unitaryGroup_iff'.mp u.property)⟩
  rcases hu with ⟨e, rfl⟩ | ⟨e, rfl⟩
  · obtain ⟨P, ht, hP⟩ := turned_exact e
    let all : Program cssAlphabet _ _ := (PolynomialMachine.hold (Script.bus Q₂ five)).adjoin
    have ha : all.time = 1 := (Net.adjoin_ticks _).trans (PolynomialMachine.hold_time _)
    have he : all.Exact 1 := (PolynomialMachine.hold_exact (Script.bus Q₂ five)).adjoin
    have hR := (hP.seq he).seq he
    rw [Matrix.one_mul, Matrix.one_mul] at hR
    exact ⟨_, by rw [Program.seq_time, Program.seq_time, ht, ha], hR⟩
  obtain ⟨P, ht, hP⟩ := turned_exact e
  refine ⟨(P.seq P).seq P, by rw [Program.seq_time, Program.seq_time, ht], ?_⟩
  change ((P.seq P).seq P).Exact ((turned e)⁻¹).val
  rw [turned_inverse]
  exact (hP.seq hP).seq hP

/-- Every instruction of the clocked target hardware is a circuit of three ticks over `𝒢₁`. -/
theorem gates_express : cssAlphabet.Expresses cssHardware 3 := by
  have h : cssAlphabet.Expresses (alphabet (PolynomialBase.primeSetUp 2)).clocked 3 :=
    PolynomialBase.gates_express.mono (Alphabet.adjoin_contains _ _ _)
  rintro (_ | ⟨u, hu | hu⟩ | _ | _ | _)
  · exact h none
  · exact h (some (.apply ⟨u, hu⟩))
  · exact turns_over_gates hu
  · exact h (some .wait)
  · exact h (some .fresh)
  exact h (some .discard)

/-! ### Implementations -/

instance : Finite cssAlphabet.Symbol :=
  inferInstanceAs (Finite (Option (polynomialAlphabet 2).Symbol))

instance : Finite cssHardware.Symbol := finite_symbol letters_finite

/-- The gates of `𝒢₁`, implemented over the clocked target hardware. -/
theorem exists_physical : ∃ (s w : ℕ) (L : Implementation cssAlphabet cssHardware s),
    L.Exact ∧ L.Fits 3 w := by
  refine Implementation.exists_exact 3 (fun g => ?_) letters_express.clocked
  have h₁ : 0 < Fintype.card one := Nat.one_pos
  rcases g with _ | ⟨_ | _, _⟩ | _ | _ | _ | _
  · exact lt_max_of_lt_left h₁
  · exact lt_max_of_lt_left h₁
  · exact lt_max_of_lt_left (show 0 < Fintype.card two by decide)
  · exact lt_max_of_lt_left h₁
  · exact lt_max_of_lt_left (show 0 < Fintype.card three by decide)
  · exact lt_max_of_lt_right h₁
  exact lt_max_of_lt_left h₁

/-- The instructions of the clocked target hardware, implemented over `𝒢₁`. -/
theorem exists_logical : ∃ (s w : ℕ) (M : Implementation cssHardware cssAlphabet s),
    M.Exact ∧ M.Fits 3 w := by
  refine Implementation.exists_exact 3 (fun g => ?_) gates_express
  have h₁ : 0 < Fintype.card one := Nat.one_pos
  rcases g with _ | _ | _ | _ | _
  · exact lt_max_of_lt_left h₁
  · exact lt_max_of_lt_left (show 0 < Fintype.card five by decide)
  · exact lt_max_of_lt_left h₁
  · exact lt_max_of_lt_right h₁
  exact lt_max_of_lt_left h₁

/-- The common number of slots of the gates of `𝒢₁` over the target hardware. -/
def physicalSlots : ℕ := exists_physical.choose

/-- The common width factor of the gates of `𝒢₁` over the target hardware. -/
def physicalWidth : ℕ := exists_physical.choose_spec.choose

/-- The gates of `𝒢₁` as circuits over the target hardware. -/
def cssPhysical : Implementation cssAlphabet cssHardware physicalSlots :=
  exists_physical.choose_spec.choose_spec.choose

theorem cssPhysical_exact : cssPhysical.Exact :=
  exists_physical.choose_spec.choose_spec.choose_spec.1

theorem cssPhysical_fits : cssPhysical.Fits 3 physicalWidth :=
  exists_physical.choose_spec.choose_spec.choose_spec.2

/-- The common number of slots of the letters over `𝒢₁`. -/
def logicalSlots : ℕ := exists_logical.choose

/-- The common width factor of the letters over `𝒢₁`. -/
def logicalWidth : ℕ := exists_logical.choose_spec.choose

/-- The instructions of the target hardware as circuits over `𝒢₁`. -/
def cssLogical : Implementation cssHardware cssAlphabet logicalSlots :=
  exists_logical.choose_spec.choose_spec.choose

theorem cssLogical_exact : cssLogical.Exact :=
  exists_logical.choose_spec.choose_spec.choose_spec.1

theorem cssLogical_fits : cssLogical.Fits 3 logicalWidth :=
  exists_logical.choose_spec.choose_spec.choose_spec.2

/-! ### Single gates of the target hardware -/

/-- Prepare one site in the blank letter. -/
def fresh : Script cssHardware start one := Net.gate (G := cssHardware) () (some .fresh)

theorem fresh_timed : fresh.Timed := trivial

/-- The channel of `fresh` prepares the basis state of the blank letter `0`. -/
theorem fresh_ideal (M : Act (fieldPorts 2) start start) :
    fresh.ideal.map M = loadWord (A := one) (fun _ => cssSetUp.blank) * M *
      (loadWord (A := one) (fun _ => cssSetUp.blank))ᴴ :=
  KrausFamily.map_single _ _

/-- The single gate of a letter. -/
def play (g : cssSetUp.letters) : Script cssHardware cssSetUp.arity cssSetUp.arity :=
  Net.gate (G := cssHardware) () (some (.apply g))

theorem play_timed (g : cssSetUp.letters) : (play g).Timed := trivial

/-- The channel of a letter is conjugation by its unitary. -/
theorem play_ideal (g : cssSetUp.letters) (M : Act (fieldPorts 2) cssSetUp.arity cssSetUp.arity) :
    (play g).ideal.map M = g.val.val * M * (g.val.val)ᴴ :=
  KrausFamily.map_single _ _

end ComputationCode.CSSBase

end

end FTQCLean.AharonovBenOr.LevelReduction
