/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.ClassicalPrograms

/-!
# Theorem 14 for printed circuits

Theorem 14 with polynomial-time classical control on the file emitted by the compiler, also for
polynomial-time scalar entries.
-/

open scoped Kronecker
open Matrix Finset

/-!
## Countability of effective entry values follows from machine determinism
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing

variable {α β γ : Type} {a : α → Bits} {b : β → Bits} {c : γ → Bits}
    {d k l m n t : ℕ} {x y z : ℂ}

open GateNames

theorem digitCode_inj : Function.Injective digitCode :=
  both_inj (both_inj binary_inj binary_inj) (both_inj binary_inj binary_inj)

theorem PolyNumber.certificate (h : PolyNumber z) :
    ∃ M : ProgramCode, ∀ k : ℕ,
      ∃ v : Digit, M.Output (unary k) (digitCode v) ∧ Accurate k v z 3 := by
  obtain ⟨v, hv, he⟩ := h
  obtain ⟨M, _, hp⟩ := hv.budget (Bound.same _)
  exact ⟨program M, fun k => ⟨v k, program_outputs M (hp k), he k⟩⟩

theorem unique_number {M : ProgramCode}
    (hx : ∀ k, ∃ v, M.Output (unary k) (digitCode v) ∧ Accurate k v x 3)
    (hy : ∀ k, ∃ v, M.Output (unary k) (digitCode v) ∧ Accurate k v y 3) : x = y := by
  by_contra h
  have ht : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (6 / ‖x - y‖) (show (1 : ℝ) < 2 by norm_num)
  have hl : 6 * radius k < ‖x - y‖ := by
    rw [radius, ← div_eq_mul_inv, div_lt_iff₀ (by positivity), mul_comm]
    exact (div_lt_iff₀ ht).mp hk
  obtain ⟨v, hv, h₁⟩ := hx k
  obtain ⟨u, hu, h₂⟩ := hy k
  obtain rfl := digitCode_inj (hv.unique hu)
  have hr := norm_sub_le_norm_sub_add_norm_sub x (dyad k v) y
  rw [norm_sub_rev x (dyad k v)] at hr
  unfold Accurate at h₁ h₂
  linarith

theorem countable_numbers : Countable {z : ℂ // PolyNumber z} := by
  choose M h using fun z : {z : ℂ // PolyNumber z} => z.property.certificate
  have hi : Function.Injective M := by
    intro x y he
    have hx := h x
    rw [he] at hx
    exact Subtype.ext (unique_number hx (h y))
  exact hi.countable

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime

/-!
## Theorem 7 from bit algorithms for fixed source and target entries
-/

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision FinitePrecision.BitTime
open Turing

variable {Q A B C D : Ports} {G H : Alphabet Q} {I J E F : Type}
    {m n w t d : ℕ}

open Script Program Target

theorem poly_alphabet {W : SetUp Q} (h : PolySet W.letters) :
    Countable (alphabet W).Symbol :=
  countable_instructions (countable_entries countable_numbers h)

theorem theorem7_polytime [Finite G.Symbol] (hg : PolySource G)
    {W : SetUp Q} (hw : W.Valid) (hp : PolySet W.letters) :
    Efficient G (alphabet W) := by
  let := poly_alphabet hp
  have gen {A B : Ports} (K : Device Q A B) (hk : K.IsTP) (h : PolyKraus K) :
      Generates (alphabet W) (bus Q A) (bus Q B) K.map :=
    print_poly_channel W _ _ hw hp K hk h
  obtain ⟨_, _, h, ⟨R⟩⟩ := bank_poly hg (complete W hw) gen
  exact R.efficient h

theorem theorem7_universal_polytime {K W : SetUp Q}
    (hk : K.Valid) (hf : K.letters.Finite) (ha : PolySet K.letters)
    (hw : W.Valid) (hb : PolySet W.letters) :
    Efficient (source K) (alphabet W) := by
  let := source_finite hf
  exact theorem7_polytime (source_poly hk ha) hw hb

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

namespace FTQCLean.AharonovBenOr.GateNames

noncomputable section

open Turing StateTransition FinitePrecision.BitTime

variable {α β L J : Type} {n m k : ℕ}

/-!
## A three-qubit source whose output parameter can be computed in polynomial time
-/

section

open LevelReduction FinitePrecision

theorem root_poly {x : ℝ} (h : PolyNumber (x : ℂ)) (hx : 0 ≤ x) :
    PolyNumber (Real.sqrt x : ℂ) := by
  apply PolyNumber.of_pow (n := 2) (by decide)
  rw [← Complex.ofReal_pow, Real.sq_sqrt hx]
  exact h

theorem rotation_poly {x : ℝ} (h : PolyNumber (bias x : ℂ)) :
    PolyEntries (rotation x).val := by
  have hh := root_poly h (bias_bounds x).1
  have h' : PolyNumber ((1 - bias x : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one]
    exact PolyNumber.one.sub h
  have hl := root_poly h' (sub_nonneg.mpr (bias_bounds x).2)
  have atom (i : States) (z : ℂ) (hz : PolyNumber z) (j : States) :
      PolyNumber ((Pi.single i z : States → ℂ) j) := by
    rw [Pi.single_apply]
    split
    · exact hz
    exact PolyNumber.zero
  have hs (i : States) : PolyNumber (seed i) := atom high _ PolyNumber.one i
  have hd (i : States) : PolyNumber ((seed - coin x) i) :=
    (hs i).sub ((atom high _ hl i).add (atom low _ hh i))
  have hc : PolyNumber (star (seed - coin x) ⬝ᵥ seed) :=
    PolyNumber.sum _ fun i => (hd i).starred.mul (hs i)
  intro i j
  exact ((Algebraic.one States).polynomial i j).sub
    (hc.inv.mul ((hd i).mul (hd j).starred))

theorem coin_poly {x : ℝ} (h : PolyNumber (bias x : ℂ)) :
    PolySet (withCoin x).letters := by
  rintro g (rfl | rfl | hg)
  · exact rotation_poly h
  · exact fun i j => (rotation_poly h j i).starred
  exact CSSGates.algebraic_presentation.poly _ hg

theorem coin_not_algebraic {x : ℝ} (h : ¬IsAlgebraic ℤ (bias x : ℂ)) :
    ¬AlgebraicSet (withCoin x).letters := by
  intro ha
  have hv : IsAlgebraic ℤ ((rotation x).val low high) :=
    ha (rotation x) (.inl rfl) low high
  have hk := hv.pow 2
  rw [amplitude, ← Complex.ofReal_pow, Real.sq_sqrt (bias_bounds x).1] at hk
  exact h hk

end

/-!
## A genuinely transcendental finite universal source, and its compiler
-/

section

open LevelReduction FinitePrecision CircuitCode

def parameterL := Real.log (liouvilleNumber 2)

theorem bias_formula :
    (bias parameterL : ℂ) = (1 + (liouvilleNumber 2 : ℂ))⁻¹ := by
  have ht : 0 < liouvilleNumber 2 := by
    rw [← LiouvilleNumber.partialSum_add_remainder (show (1 : ℝ) < 2 by norm_num) 0]
    apply add_pos _ (LiouvilleNumber.remainder_pos (by norm_num) _)
    norm_num [LiouvilleNumber.partialSum]
  rw [bias, parameterL, Real.exp_log ht, Complex.ofReal_inv, Complex.ofReal_add,
    Complex.ofReal_one]

theorem bias_poly : PolyNumber (bias parameterL : ℂ) := by
  rw [bias_formula]
  exact (PolyNumber.one.add liouville_poly).inv

theorem bias_transcendental : ¬IsAlgebraic ℤ (bias parameterL : ℂ) := by
  rw [bias_formula]
  intro h
  have he := h.inv.sub isAlgebraic_one
  rw [inv_inv, add_sub_cancel_left] at he
  exact liouville_transcendental he

abbrev exampleSource := withCoin parameterL

theorem measured_transcendental :
    Transcendental ℤ (Entrance.expected (toss parameterL) high id low) := by
  rw [toss_probability]
  exact fun h => bias_transcendental (cast_algebraic.mpr h)

theorem example_compiled : exampleSource.Valid ∧ exampleSource.letters.Finite ∧
    PolySet exampleSource.letters ∧ ¬AlgebraicSet exampleSource.letters ∧
    Efficient (Target.source exampleSource) (Target.alphabet CSSGates.presentation) :=
  ⟨withCoin_valid _, withCoin_finite _, coin_poly bias_poly,
    coin_not_algebraic bias_transcendental,
    theorem7_universal_polytime (withCoin_valid _) (withCoin_finite _) (coin_poly bias_poly)
      CSSGates.presentation_valid CSSGates.algebraic_presentation.poly⟩

end

end

end FTQCLean.AharonovBenOr.GateNames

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
## Theorem 14 from polynomial-time scalar entries to executed physical bits
-/

/-- The hardware is fixed before the source. The only numerical requirement
on the finite source is polynomial-time approximation of its scalar entries.
The classical control programs use no real oracles. -/
theorem theorem14_polytime_entries (W : Target.SetUp bit) (hw : W.Valid) :
    ∃ q : ℝ, 0 < q ∧
    ∀ K : Target.SetUp bit, K.Valid → K.letters.Finite →
    FinitePrecision.PolySet K.letters →
    ∃ (M : Printer (Target.source K) (Target.alphabet W)) (L R : Processor)
      (C : Entrance.Budget) (c : ℕ),
    ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B),
    u.Timed → ∀ ε : ℝ, 0 < ε →
      let k := Program.request ε
      let r := rounds c k u.events.length
      (k : ℝ) ≤ 20 * Entrance.logSize u.events.length ε ∧
      ∃ (I : Ports) (z : Rows (Target.alphabet W) I (bundle r A) (bundle r B)),
        Execution M L R C u (Fintype.card A) k r z q ε := by
  obtain ⟨q, hq, hv⟩ := executable_poly_universal _ (Target.complete W hw)
  refine ⟨q, hq, fun K hk hf ha => ?_⟩
  obtain ⟨M, L, R, C, c, h⟩ := hv K hk hf ha
  refine ⟨M, L, R, C, c, fun J A B u ht ε he => ?_⟩
  have hp := Precision.request he
  exact ⟨hp.log u.events_pos, h J A B u ht _ _ hp⟩

/-- Native hardware and a unary request for a number of binary digits. -/
theorem theorem14_css_polytime_entries :
    ∃ q : ℝ, 0 < q ∧
    ∀ K : Target.SetUp bit, K.Valid → K.letters.Finite →
    FinitePrecision.PolySet K.letters →
    ∃ (M : Printer (Target.source K) CSSGates.alphabet) (L R : Processor)
      (C : Entrance.Budget) (c : ℕ),
    ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B),
    u.Timed → ∀ k : ℕ,
      let r := rounds c k u.events.length
      ∃ (I : Ports) (z : Rows CSSGates.alphabet I (bundle r A) (bundle r B)),
        Execution M L R C u (Fintype.card A) k r z q (FinitePrecision.radius k) := by
  obtain ⟨q, hq, hv⟩ := executable_poly_universal _ CSSGates.complete
  refine ⟨q, hq, fun K hk hf ha => ?_⟩
  obtain ⟨M, L, R, C, c, h⟩ := hv K hk hf ha
  exact ⟨M, L, R, C, c, fun J A B u ht k => h J A B u ht k _ (Precision.dyadic k)⟩

/-!
## Theorem 14 with explicit polynomial-time classical control
-/

/-- Given the fixed gate presentations, the three machines are chosen
before the circuit, the error request, the classical input and all faults.
The readout machine is correct even on out-of-code measurement words. -/
theorem theorem14_executable (W : Target.SetUp bit) (hw : W.Valid) :
    ∃ q : ℝ, 0 < q ∧
    ∀ K : Target.SetUp bit, K.Valid → K.letters.Finite →
    FinitePrecision.AlgebraicSet K.letters →
    ∃ (M : Printer (Target.source K) (Target.alphabet W)) (L R : Processor)
      (C : Entrance.Budget) (c : ℕ),
    ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B),
    u.Timed → ∀ ε : ℝ, 0 < ε →
      let k := Program.request ε
      let r := rounds c k u.events.length
      (k : ℝ) ≤ 20 * Entrance.logSize u.events.length ε ∧
      ∃ (I : Ports) (z : Rows (Target.alphabet W) I (bundle r A) (bundle r B)),
        Execution M L R C u (Fintype.card A) k r z q ε := by
  obtain ⟨q, hq, hv⟩ := executable_universal _ (Target.complete W hw)
  refine ⟨q, hq, fun K hk hf ha => ?_⟩
  obtain ⟨M, L, R, C, c, h⟩ := hv K hk hf ha
  refine ⟨M, L, R, C, c, fun J A B u ht ε he => ?_⟩
  have hp := Precision.request he
  exact ⟨hp.log u.events_pos, h J A B u ht _ _ hp⟩

/-- Native hardware and a unary request for a number of binary digits. -/
theorem theorem14_css_executable :
    ∃ q : ℝ, 0 < q ∧
    ∀ K : Target.SetUp bit, K.Valid → K.letters.Finite →
    FinitePrecision.AlgebraicSet K.letters →
    ∃ (M : Printer (Target.source K) CSSGates.alphabet) (L R : Processor)
      (C : Entrance.Budget) (c : ℕ),
    ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B),
    u.Timed → ∀ k : ℕ,
      let r := rounds c k u.events.length
      ∃ (I : Ports) (z : Rows CSSGates.alphabet I (bundle r A) (bundle r B)),
        Execution M L R C u (Fintype.card A) k r z q (FinitePrecision.radius k) := by
  obtain ⟨q, hq, hv⟩ := executable_universal _ CSSGates.complete
  refine ⟨q, hq, fun K hk hf ha => ?_⟩
  obtain ⟨M, L, R, C, c, h⟩ := hv K hk hf ha
  exact ⟨M, L, R, C, c, fun J A B u ht k => h J A B u ht k _ (Precision.dyadic k)⟩

/-!
## The execution guarantee descends to the decoded physical table
-/

section

variable {K W : Alphabet bit} {A B : Ports} {u : Net K J A B}
    {M : Printer K W} {C : Entrance.Budget} {L R : Processor}
    {n k r : ℕ} {D : Ports} {z : Rows W D (bundle r A) (bundle r B)} {q ε : ℝ}
    {X Y : Ports} {v : Rows W I X Y} {a : X → ℕ} {b : Y → ℕ} {p : Wiring W}

theorem Execution.installed [DecidableEq I] (h : Execution M L R C u n k r z q ε)
    (hp : Indexed z.net (orderBits r A) (orderBits r B) p)
    (l : FitsTable p.table v a b) :
    Installed M L R C u n k p v l q ε := by
  let : Nonempty bit := ⟨false⟩
  obtain ⟨i, o, f, g, hi, ho, he⟩ :=
    hp.exchange (ordered_hardware r A) (ordered_hardware r B) l
  obtain ⟨hn, ht, hc⟩ := he.billing h.cost
  have left (x : LevelReduction.Wire (bundle r A) bit) :
      hardwareWord r x = symbols l.first (move bit i x) :=
    symbols_move (ordered_hardware r A) l.first i hi x
  have right (y : LevelReduction.Wire (bundle r B) bit) :
      hardwareWord r y = symbols l.last (move bit o y) :=
    symbols_move (ordered_hardware r B) l.last o ho y
  have back (y : LevelReduction.Wire Y bit) :
      symbols l.last y = hardwareWord r ((move bit o).symm y) := by
    rw [right, Equiv.apply_symm_apply]
  refine ⟨hn, ht, he.size.2, he.clock.symm.trans hp.ticks.symm, hc, ?_, ?_, ?_⟩
  · intro x
    exact ⟨_, left (supply r x) ▸ h.start x⟩
  · refine ⟨tallyBits r B ∘ (move bit o).symm, fun y => ?_⟩
    exact (congrArg
      (fun s => R.Runs M.read (query u k) s (logicalWord (tallyBits r B ((move bit o).symm y))))
      (back y).symm).mp (h.finish _)
  intro x w hw b hb O _ _ a
  have hw' : L.Runs M.read (query u k) (logicalWord x)
      (hardwareWord r ((move bit i).symm w)) := by
    rw [left, Equiv.apply_symm_apply]
    exact hw
  have hb' (y : LevelReduction.Wire (bundle r B) bit) :
      R.Runs M.read (query u k) (hardwareWord r y) (logicalWord (b (move bit o y))) := by
    rw [right]
    exact hb _
  have good := h.accurate x _ hw' (b ∘ move bit o) hb' O a
  have res := physicalAccuracy_transport (b := a ∘ b) he (fun _ => rfl) good
  rwa [Equiv.apply_symm_apply] at res

theorem Installed.distribution [DecidableEq I] {l : FitsTable p.table v a b}
    (h : Installed M L R C u n k p v l q ε) (x : LevelReduction.Wire A bit) :
    ∃ (w : LevelReduction.Wire X bit) (g : LevelReduction.Wire Y bit → LevelReduction.Wire B bit),
      L.Runs M.read (query u k) (logicalWord x) (symbols l.first w) ∧
      (∀ y, R.Runs M.read (query u k) (symbols l.last y) (logicalWord (g y))) ∧
      physicalAccuracy v w g (Entrance.expected u x id) q ε := by
  obtain ⟨w, hw⟩ := h.start x
  obtain ⟨g, hg⟩ := h.finish
  exact ⟨w, g, hw, hg, h.accurate x w hw g hg _ id⟩

end

/-!
## A total hardware program with universal realization semantics

The quantifier over realizations is accompanied by a witness for the
very same finite table. Neither the circuit syntax nor the labels of
that witness constrain another realization.
-/

section

structure Issued {K W : Alphabet bit} (M : Printer K W) (L R : Processor)
    (C : Entrance.Budget) {A B : Ports} (u : Net K J A B) (n k r : ℕ)
    (l : List (Token W.Symbol)) (p : Wiring W) (q ε : ℝ) : Prop where
  printed : M.Halts (query u k) l
  parsed : l.foldl Wiring.next [] = [p]
  inputs : p.inputs = Fintype.card A * (13 ^ r * 5)
  outputs : p.outputs = Fintype.card B * (13 ^ r * 5)
  realized : ∃ (D : Ports) (z : Rows W D (bundle r A) (bundle r B)),
    FitsTable p.table z (orderBits r A) (orderBits r B)
  every : ∀ (I : Type) [DecidableEq I] (X Y : Ports) (v : Rows W I X Y)
    (a : X → ℕ) (b : Y → ℕ) (h : FitsTable p.table v a b),
    Installed M L R C u n k p v h q ε

variable {K W : Alphabet bit} {A B : Ports} {u : Net K J A B}
    {M : Printer K W} {C : Entrance.Budget} {L R : Processor}
    {n k r : ℕ} {D : Ports} {z : Rows W D (bundle r A) (bundle r B)} {q ε : ℝ}
    {X Y : Ports} {v : Rows W I X Y} {a : X → ℕ} {b : Y → ℕ} {p : Wiring W}

theorem Execution.issue (h : Execution M L R C u n k r z q ε) :
    ∃ l p, Issued M L R C u n k r l p q ε := by
  obtain ⟨l, p, hl, hp, _, _, ha, hb, hz⟩ := h.schedule
  refine ⟨l, p, hl, hp, ha, hb, ⟨D, z, ?_⟩, fun _ _ _ _ _ _ _ v => h.installed hz v⟩
  exact hz.layout (ordered_hardware r A) (ordered_hardware r B)

theorem Issued.deterministic {l l' : List (Token W.Symbol)} {p' : Wiring W}
    (h : Issued M L R C u n k r l p q ε) (hl : M.Halts (query u k) l')
    (hp : l'.foldl Wiring.next [] = [p']) :
    l' = l ∧ p' = p := by
  have he := hl.canonical h.printed
  rw [he, h.parsed] at hp
  exact ⟨he, (List.cons.inj hp).1.symm⟩

theorem Issued.bounds {l : List (Token W.Symbol)}
    (h : Issued M L R C u n k r l p q ε) :
    (p.size : ℝ) ≤ u.events.length * C.size.cost u.events.length ε ∧
    (p.ticks : ℝ) ≤ u.ticks * C.time.cost u.events.length ε := by
  obtain ⟨D, z, hz⟩ := h.realized
  have s := h.every D _ _ z _ _ hz
  rw [← s.gates, ← s.ticks]
  exact ⟨s.cost.size, s.cost.time⟩

end

/-!
## Theorem 14 on the file emitted by the compiler
-/

/-- The fixed target implements the connected polynomial-code primitives.
Only the actual finite output of the printer is used to identify the
circuit that the classical processors and noise bound concern. -/
theorem theorem14_file (W : Alphabet bit) (hw : Script.Complete W) :
    ∃ q : ℝ, 0 < q ∧
    ∀ K : Target.SetUp bit, K.Valid → K.letters.Finite →
    FinitePrecision.PolySet K.letters →
    ∃ (M : Printer (Target.source K) W) (L R : Processor)
      (C : Entrance.Budget) (c : ℕ),
    ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B),
    u.Timed → ∀ ε : ℝ, 0 < ε →
      let k := Program.request ε
      let r := rounds c k u.events.length
      (k : ℝ) ≤ 20 * Entrance.logSize u.events.length ε ∧
      ∃ l p, Issued M L R C u (Fintype.card A) k r l p q ε := by
  obtain ⟨q, hq, hv⟩ := executable_poly_universal W hw
  refine ⟨q, hq, fun K hk hf ha => ?_⟩
  obtain ⟨M, L, R, C, c, h⟩ := hv K hk hf ha
  refine ⟨M, L, R, C, c, fun J A B u ht ε he => ?_⟩
  have hp := Precision.request he
  obtain ⟨D, z, hz⟩ := h J A B u ht _ _ hp
  exact ⟨hp.log u.events_pos, hz.issue⟩

theorem theorem14_universal_file (W : Target.SetUp bit) (hw : W.Valid) :
    ∃ q : ℝ, 0 < q ∧
    ∀ K : Target.SetUp bit, K.Valid → K.letters.Finite →
    FinitePrecision.PolySet K.letters →
    ∃ (M : Printer (Target.source K) (Target.alphabet W)) (L R : Processor)
      (C : Entrance.Budget) (c : ℕ),
    ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B),
    u.Timed → ∀ ε : ℝ, 0 < ε →
      let k := Program.request ε
      let r := rounds c k u.events.length
      (k : ℝ) ≤ 20 * Entrance.logSize u.events.length ε ∧
      ∃ l p, Issued M L R C u (Fintype.card A) k r l p q ε :=
  theorem14_file _ (Target.complete W hw)

theorem theorem14_css_file :
    ∃ q : ℝ, 0 < q ∧
    ∀ K : Target.SetUp bit, K.Valid → K.letters.Finite →
    FinitePrecision.PolySet K.letters →
    ∃ (M : Printer (Target.source K) CSSGates.alphabet) (L R : Processor)
      (C : Entrance.Budget) (c : ℕ),
    ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B),
    u.Timed → ∀ k : ℕ,
      let r := rounds c k u.events.length
      ∃ l p, Issued M L R C u (Fintype.card A) k r l p q (FinitePrecision.radius k) := by
  obtain ⟨q, hq, hv⟩ := theorem14_css_polytime_entries
  refine ⟨q, hq, fun K hk hf ha => ?_⟩
  obtain ⟨M, L, R, C, c, h⟩ := hv K hk hf ha
  refine ⟨M, L, R, C, c, fun J A B u ht k => ?_⟩
  obtain ⟨D, z, hz⟩ := h J A B u ht k
  exact hz.issue

/-!
## Auditing the compiler output without a circuit tree
-/

section

variable {K W : Alphabet bit} {A B : Ports} {u : Net K J A B}
    {M : Printer K W} {C : Entrance.Budget} {L R : Processor}
    {n k r : ℕ} {D : Ports} {z : Rows W D (bundle r A) (bundle r B)} {q ε : ℝ}
    {X Y : Ports} {v : Rows W I X Y} {a : X → ℕ} {b : Y → ℕ} {p : Wiring W}

theorem Issued.measures {l : List (Token W.Symbol)}
    (h : Issued M L R C u n k r l p q ε) :
    p.table.nodes.card = p.size ∧ p.table.duration = p.ticks ∧
    (p.table.workspace : ℝ) ≤ n * C.space.cost u.events.length ε ∧
    (p.table.duration : ℝ) ≤ u.ticks * C.time.cost u.events.length ε ∧
    (p.table.nodes.card : ℝ) ≤ u.events.length * C.size.cost u.events.length ε := by
  obtain ⟨D, z, hz⟩ := h.realized
  have s := h.every D _ _ z _ _ hz
  rw [hz.locations, hz.duration, hz.workspace]
  exact ⟨s.gates, s.ticks, s.cost.space, s.cost.time, s.cost.size⟩

theorem Issued.no_duplicates {l : List (Token W.Symbol)}
    (h : Issued M L R C u n k r l p q ε)
    (layout : FitsTable p.table v a b) :
    v.net.events.Nodup ∧ v.net.space = p.table.workspace ∧
      v.net.ticks = p.table.duration ∧ v.net.events.length = p.table.nodes.card := by
  classical
  exact ⟨(h.every I X Y v a b layout).once, layout.workspace.symm,
    layout.duration.symm, layout.locations.symm⟩

end

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
