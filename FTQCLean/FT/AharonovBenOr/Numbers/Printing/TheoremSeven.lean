/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Printing.Substitution
import Mathlib.Algebra.AlgebraicCard

/-!
# Theorem 7 for algebraic gate sets

One Turing machine prints the translated circuit within the time and size bounds of Theorem 7, for
mixed and unitary sources.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision FinitePrecision.BitTime
open Turing

variable {Q A B C D : Ports} {G H : Alphabet Q} {I J E F : Type}
    {m n w t d : ℕ}

/-!
## The printer obtains the needed precision from the gate count

At v occurrences and k target bits the local work precision is
k plus the bit length of v. Unary counting and binary conversion
are both included in the running time.
-/

def count (l : List (Token E)) :=
  (l.flatMap (Sum.elim (fun _ => [true]) (fun _ => []))).length

theorem count_append (u v : List (Token E)) : count (u ++ v) = count u + count v := by
  rw [count, List.flatMap_append, List.length_append]
  rfl

theorem count_routing (r : Route) : count ([.inr r] : List (Token E)) = 0 := rfl

theorem count_encode (u : Net G J A B) : count (encode u) = u.events.length := by
  induction u with
  | gate => rfl
  | thenDo u v hu hv | both u v hu hv =>
    simp only [encode, Net.events, count_append, hu, hv, List.length_append, serial,
      parallel, count_routing, Nat.add_zero]
  | wires u i o hu =>
    simp only [encode, Net.events, count_append, hu, routing, count_routing, Nat.add_zero]

theorem count_fast (a : E → Bits) : Fast (file a) unary count := by
  have h : Fast (tokenCode a) (lists flag)
      (Sum.elim (fun _ => [true]) (fun _ => [])) :=
    (Fast.const [true]).sum (Fast.const [])
  exact (Fast.list_length flag).comp
    ((Fast.identity _).flatMap (h.comp Fast.snd))

theorem binary_fast : Fast unary binary id := by
  have h := Fast.identity unary
  have hr := ((Bound.const _ 4).mul h.unary_bound).succ
  refine Fast.iterate (s := fun _ i => i) h (Fast.const 0) Fast.binary_succ
    (fun _ _ _ => rfl) hr ?_
  intro k i hi
  rw [binary_length]
  exact Nat.succ_le_succ (Nat.mul_le_mul_left _
    ((Nat.size_le.mpr Nat.lt_two_pow_self).trans hi))

def bitCount (k v : ℕ) := k + v.size

theorem count_bound (k v : ℕ) :
    (v : ℝ) * FinitePrecision.radius (bitCount k v) ≤ FinitePrecision.radius k := by
  rw [bitCount, radius_add, mul_left_comm]
  apply mul_le_of_le_one_right (radius_pos _).le
  rw [FinitePrecision.radius, ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast (Nat.lt_size_self v).le

def job (a : E → Bits) := both unary (file a)

theorem bits_fast (a : E → Bits) :
    Fast (job a) unary fun p => bitCount p.1 (count p.2) :=
  Fast₂.add.comp Fast.fst
    (Fast.binary_size.comp (binary_fast.comp ((count_fast a).comp Fast.snd)))

section

open Entrance

/-!
## One Turing machine prints the numbered translation of an arbitrary timed input
-/

def duration (w d k v : ℕ) := clock w d (bitCount k v)

structure Simulation (u : Net G J A B) [Fintype I] (v : Net H I A B) (w d k : ℕ) : Prop where
  numbered : v.Numbered
  timed : v.Timed
  time : v.ticks = u.ticks * duration w d k u.events.length
  size : v.events.length ≤ u.events.length * Script.slots w (duration w d k u.events.length)
  space : v.space ≤ u.space * w
  close : Diamond (v.ideal.map - u.ideal.map) (FinitePrecision.radius k)

theorem Simulation.distribution [Fintype I] {u : Net G J A B} {v : Net H I A B}
    {k : ℕ} (h : Simulation u v w d k) (x : Wire A Q)
    {O : Type} [Fintype O] [DecidableEq O] (f : Wire B Q → O) :
    variation (expected v x f) (expected u x f) ≤ FinitePrecision.radius k :=
  variation_le (source_error u v h.close (radius_pos _).le x f)

namespace Bank

variable (R : Bank G H w d)

def translate (p : ℕ × List (Token G.Symbol)) : List (Token H.Symbol) :=
  substitute R.body (bitCount p.1 (count p.2)) p.2

theorem fast (e : G.Symbol ≃ Fin n) (b : H.Symbol → Bits) :
    Fast (job (symbol e)) (file b) R.translate :=
  (substitute_fast (R.body_fast e b)).comp (bits_fast _) Fast.snd

theorem printed_simulation (u : Net G J A B) (ht : u.Timed) (k : ℕ) :
    ∃ (I : Ports) (v : Net H I A B), Simulation u v w d k ∧
      R.translate (k, encode u) = encode v := by
  let i := bitCount k u.events.length
  let L := R.impl i
  let y := canonical u
  have hf := R.fits i
  obtain ⟨hv, ht', he, hs, hc⟩ :=
    hf.compile y (canonical_numbered u).once ((canonical_timed u).mpr ht)
  refine ⟨Ports.of (L.expand y).Live, L.compile y,
    ⟨hv, ht', ?_, ?_, ?_, ?_⟩, ?_⟩
  · rwa [show y = canonical u from rfl, canonical_ticks] at he
  · rwa [show y = canonical u from rfl, canonical_length] at hc
  · rwa [show y = canonical u from rfl, canonical_space] at hs
  · have h := hf.translate (R.close i) (radius_pos _).le y
    rw [show y = canonical u from rfl, canonical_ideal, canonical_length] at h
    rw [← Net.packed_ideal (L.expand (canonical u))] at h
    exact h.mono (count_bound k _)
  have hy : encode y = encode u := by
    rw [← encode_forget, canonical_forget, encode_forget]
  rw [translate, count_encode, ← hy, R.expand]
  exact (encode_index (L.expand y) (L.expand y).enumerate).symm

end Bank

/-!
## Classical and physical bounds refer to the very same printed circuit
-/

theorem job_inj {a : E → Bits} (h : Function.Injective a) : Function.Injective (job a) :=
  both_inj unary_inj (file_inj h)

def CompilesCircuits (G H : Alphabet Q) (a : G.Symbol → Bits) (b : H.Symbol → Bits)
    (w d : ℕ) :=
  ∃ (M : BitTime.Block) (p : Polynomial ℕ),
    ∀ {A B : Ports} {J : Type} (u : Net G J A B), u.Timed → ∀ k : ℕ,
      ∃ (I : Ports) (v : Net H I A B), Simulation u v w d k ∧
        Nonempty (TM2OutputsInTime M.bundle (job a (k, encode u))
          (some (file b (encode v))) (p.eval (job a (k, encode u)).length))

theorem Bank.compiles (R : Bank G H w d) (e : G.Symbol ≃ Fin n) (b : H.Symbol → Bits) :
    CompilesCircuits G H (symbol e) b w d := by
  obtain ⟨M, p, hp⟩ := (R.fast e b).budget (Bound.same _)
  refine ⟨M, p, fun u ht k => ?_⟩
  obtain ⟨I, v, hv, he⟩ := R.printed_simulation u ht k
  exact ⟨I, v, hv, by rw [← he]; exact hp (k, encode u)⟩

theorem compiler [Finite G.Symbol] (hg : Source G) (hh : Realizes H) :
    ∃ w d : ℕ, 0 < w ∧ ∀ {n : ℕ} (e : G.Symbol ≃ Fin n) (b : H.Symbol → Bits),
      CompilesCircuits G H (symbol e) b w d := by
  obtain ⟨w, d, hw, ⟨R⟩⟩ := build_bank hg hh
  exact ⟨w, d, hw, fun e b => R.compiles e b⟩

end

/-!
## Physical clock and size are polylogarithmic in volume divided by error
-/

section

open Entrance Program

variable {v : ℕ} {ε : ℝ}

theorem digit_bound (hv : 0 < v) : (v.size : ℝ) ≤ 2 * Real.log v + 1 := by
  have h := Nat.lt_size.mp (show v.size - 1 < v.size by
    have := Nat.size_pos.mpr hv
    omega)
  have h' : (2 : ℝ) ^ (v.size - 1) ≤ v := by exact_mod_cast h
  have he := Real.log_le_log (by positivity) h'
  rw [Real.log_pow, Nat.cast_sub (Nat.size_pos.mpr hv), Nat.cast_one] at he
  have hh : 1 ≤ (v.size : ℝ) := by exact_mod_cast Nat.size_pos.mpr hv
  nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr Real.log_two_gt_d9.le)]

theorem precision_bound (hv : 0 < v) (hp : 0 < ε) :
    (↑(bitCount (request ε) v + 1) : ℝ) ≤ 20 * logSize v ε := by
  let e := min ε (1 / 2)
  have he : 0 < e := lt_min hp (by norm_num)
  have he₂ : e ≤ 1 / 2 := min_le_right _ _
  have hv' : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hlu : Real.log 2 ≤ Real.log (v / e) :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ he).mpr (by linarith))
  have hlv : Real.log v ≤ Real.log (v / e) :=
    Real.log_le_log (by positivity) ((le_div_iff₀ he).mpr
      (mul_le_of_le_one_right (by positivity) (by linarith)))
  have he' : Real.log (2 / e) ≤ Real.log 2 + Real.log (v / e) := by
    rw [← Real.log_mul (by norm_num) (by positivity), ← mul_div_assoc]
    exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) he.le)
  have hb : (Program.bits ε : ℝ) ≤ Real.log (2 / e) + 2 := by
    apply (Nat.cast_le.mpr (bits_le he (min_le_left _ _))).trans
    rw [Program.bits, Nat.cast_add, Nat.cast_one]
    have hle := Real.log_nonneg ((le_div_iff₀ he).mpr (show 1 * e ≤ 2 by linarith))
    linarith [Nat.ceil_lt_add_one hle]
  change (↑(2 * Program.bits ε + v.size + 1 : ℕ) : ℝ) ≤ 20 * Real.log (v / e)
  push_cast
  linarith [digit_bound hv, Real.log_two_gt_d9]

theorem duration_bound (w d : ℕ) (hv : 0 < v) (hp : 0 < ε) :
    (duration w d (request ε) v : ℝ) ≤ (w : ℝ) * (20 * logSize v ε) ^ d := by
  rw [duration, clock, Nat.cast_mul, Nat.cast_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (precision_bound hv hp) d) (by positivity)

end

/-!
## A countable naming space even for infinite algebraic hardware
-/

section

open Target

theorem countable_entries {P : ℂ → Prop} (hc : Countable {x // P x})
    {N : Type} [Fintype N] [DecidableEq N]
    {S : Set (Matrix.unitaryGroup N ℂ)} (hs : ∀ U ∈ S, ∀ i j, P (U.val i j)) : Countable S := by
  let Z := {x : ℂ // P x}
  let : Countable Z := hc
  let f (g : S) (i j : N) : Z := ⟨g.val.val i j, hs g.val g.property i j⟩
  obtain ⟨a, ha⟩ := Countable.exists_injective_nat (N → N → Z)
  refine ⟨a ∘ f, ha.comp ?_⟩
  intro u v h
  apply Subtype.ext
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  exact congrArg Subtype.val (congrFun (congrFun h i) j)

theorem countable_instructions {T : SetUp Q} (ha : Countable T.letters) :
    Countable (alphabet T).Symbol := by
  change Countable (Instruction T)
  let := ha
  let f : Instruction T → T.letters ⊕ Fin 3
    | .apply u => .inl u
    | .wait => .inr 0
    | .fresh => .inr 1
    | .discard => .inr 2
  obtain ⟨a, h⟩ := Countable.exists_injective_nat (T.letters ⊕ Fin 3)
  refine ⟨a ∘ f, h.comp ?_⟩
  intro u v he
  cases u <;> cases v <;> simp_all [f]

theorem countable_matrices {N : Type} [Fintype N] [DecidableEq N]
    {S : Set (Matrix.unitaryGroup N ℂ)} (hs : AlgebraicSet S) : Countable S :=
  countable_entries (P := IsAlgebraic ℤ) (_root_.Algebraic.countable ℤ ℂ) hs

theorem countable_target {T : SetUp Q} (ha : AlgebraicSet T.letters) :
    Countable (alphabet T).Symbol :=
  countable_instructions (countable_matrices ha)

theorem labels [Countable E] : ∃ a : E → Bits, Function.Injective a := by
  obtain ⟨i, hi⟩ := Countable.exists_injective_nat E
  exact ⟨binary ∘ i, binary_inj.comp hi⟩

end

/-!
## The three conclusions of Theorem 7 for finite algebraic source descriptions

The output contains every physical operation including spectator
waits. A single bit machine works across sizes, wirings and requested
accuracies for each fixed pair of alphabets.
-/

section

open Program Entrance

structure Approximation (u : Net G J A B) [Fintype I] (v : Net H I A B)
    (w d : ℕ) (ε : ℝ) : Prop where
  numbered : v.Numbered
  timed : v.Timed
  space : v.space ≤ u.space * w
  time : (v.ticks : ℝ) ≤ u.ticks * ((w : ℝ) * (20 * logSize u.events.length ε) ^ d)
  size : (v.events.length : ℝ) ≤
    u.events.length * ((1 + w : ℝ) * (w * (20 * logSize u.events.length ε) ^ d))
  close : Diamond (v.ideal.map - u.ideal.map) ε
  output : ∀ (x : Wire A Q) {O : Type} [Fintype O] [DecidableEq O] (f : Wire B Q → O),
    variation (expected v x f) (expected u x f) ≤ ε

theorem Simulation.approximation [Fintype I] {u : Net G J A B} {v : Net H I A B}
    {ε : ℝ} (h : Simulation u v w d (request ε)) (hp : 0 < ε) :
    Approximation u v w d ε := by
  have he : FinitePrecision.radius (request ε) ≤ ε := by
    linarith [request_bound hp, radius_pos (request ε)]
  have ht := duration_bound w d u.events_pos hp
  refine ⟨h.numbered, h.timed, h.space, ?_, ?_, h.close.mono he,
    fun x {_} [_] [_] f => (h.distribution x f).trans he⟩
  · rw [h.time, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  apply (Nat.cast_le.mpr h.size).trans
  rw [Nat.cast_mul, Script.slots, Nat.cast_add, Nat.cast_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_comm _ (w : ℝ), ← one_add_mul]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

def Efficient (G H : Alphabet Q) :=
  ∃ (a : G.Symbol → Bits) (b : H.Symbol → Bits) (w d : ℕ)
    (M : BitTime.Block) (p : Polynomial ℕ),
    Function.Injective (job a) ∧ Function.Injective (file b) ∧ 0 < w ∧
    ∀ {A B : Ports} {J : Type} (u : Net G J A B), u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (I : Ports) (v : Net H I A B), Approximation u v w d ε ∧
        Nonempty (TM2OutputsInTime M.bundle (job a (request ε, encode u))
          (some (file b (encode v))) (p.eval (2 * request ε + 1 + (file a (encode u)).length)))

theorem Bank.efficient [Finite G.Symbol] [Countable H.Symbol]
    (R : Bank G H w d) (hw : 0 < w) : Efficient G H := by
  let := Fintype.ofFinite G.Symbol
  obtain ⟨b, hb⟩ := labels (E := H.Symbol)
  let e := Fintype.equivFin G.Symbol
  obtain ⟨M, p, h⟩ := R.compiles e b
  refine ⟨symbol e, b, w, d, M, p, job_inj (symbol_inj _), file_inj hb, hw,
    fun u ht ε hp => ?_⟩
  obtain ⟨I, v, hv, hm⟩ := h u ht (request ε)
  refine ⟨I, v, hv.approximation hp, ?_⟩
  simpa only [job, both, pair_length, unary_length] using hm

theorem efficient [Finite G.Symbol] [Countable H.Symbol]
    (hg : Source G) (hh : Realizes H) : Efficient G H := by
  obtain ⟨_, _, hw, ⟨R⟩⟩ := build_bank hg hh
  exact R.efficient hw

end

/-!
## Theorem 7 on algebraic gates with a full timed circuit printer

Mixed source operations have finite algebraic Kraus presentations.
The alphabet names are fixed independently of the input description.
-/

section

open Script Target

theorem realizes_of_complete (hc : Complete H)
    (hp : ∀ {A B : Ports} (K : Device Q A B), K.IsTP → Program.AlgebraicKraus K →
      Generates H (bus Q A) (bus Q B) K.map) : Realizes H := by
  refine ⟨fun A ha => ?_, hp⟩
  obtain ⟨w, _, h⟩ := hc A A
  have h' := h.rest (lt_max_of_lt_left (Fintype.card_pos_iff.mpr ha))
  exact ⟨w, h'.elim id id⟩

theorem realizes_target {T : SetUp Q} (h : T.Valid) (ha : AlgebraicSet T.letters) :
    Realizes (alphabet T) := by
  apply realizes_of_complete (complete T h)
  intro A B K hk he
  exact print_channel T (bus Q A) (bus Q B) h ha K hk he

theorem theorem7_algebraic [Finite G.Symbol] (hg : Source G)
    {T : SetUp Q} (h : T.Valid) (ha : AlgebraicSet T.letters) :
    Efficient G (alphabet T) := by
  let := countable_target ha
  exact efficient hg (realizes_target h ha)

open PolynomialMachine TwoBlockSumBoundary.PolynomialFrame

attribute [local instance] PolynomialMachine.prime17

theorem realizes_field : Realizes (polynomialAlphabet 17) := by
  apply realizes_of_complete machine_complete
  intro A B K hk he
  exact PolynomialMachine.print_channel _ _ K hk he

theorem theorem7_installed {K : Alphabet (fieldPorts 17)} [Finite K.Symbol]
    (hk : Source K) : Efficient K (polynomialAlphabet 17) :=
  efficient hk realizes_field

end

/-!
## Matching the library period in the noisy reduction

The requested local precision has one fewer bit than the unitary
request since each cell includes the channel conversion factor.
-/

section

open Entrance Program

def localBits (v : ℕ) (ε : ℝ) := request (tolerance v ε) - 1

def work (w d : ℕ) := w * 2 ^ d

theorem work_le (w d : ℕ) : w ≤ work w d := Nat.le_mul_of_pos_right _ (by positivity)

theorem bits_eq (v : ℕ) (ε : ℝ) : localBits v ε + 1 = 2 * digits v ε := by
  have := digits_pos v ε
  change 2 * digits v ε - 1 + 1 = _
  omega

theorem bits_bound {v : ℕ} {ε : ℝ} (hv : 0 < v) (hp : 0 < ε) :
    ((localBits v (min ε 1) : ℕ) : ℝ) ≤ 14 * logSize v ε := by
  have h := congrArg (fun i : ℕ => (i : ℝ)) (bits_eq v (min ε 1))
  push_cast at h
  linarith [digits_scale hv hp]

theorem local_error (v : ℕ) {ε : ℝ} (hp : 0 < ε) :
    (v : ℝ) * FinitePrecision.radius (localBits v ε) ≤ ε := by
  apply le_trans _ (tolerance_error v hp)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h := request_bound (tolerance_pos v hp)
  change 2 * FinitePrecision.radius (2 * digits v ε) ≤ _ at h
  rw [← bits_eq, radius_step] at h
  linarith

theorem local_clock (w d v : ℕ) (ε : ℝ) :
    clock w d (localBits v ε) = period (work w d) d v ε := by
  rw [clock, bits_eq, Nat.mul_pow, ← Nat.mul_assoc]
  rfl

theorem local_size (w d v : ℕ) (ε : ℝ) :
    Script.slots w (clock w d (localBits v ε)) ≤ factor (work w d) d v ε := by
  rw [local_clock]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (work_le _ _)) _

end

/-!
## The printer produces the actual translation used before level reduction
-/

section

open Entrance

namespace Bank

variable (R : Bank G H w d)

def run (p : ℕ × List (Token G.Symbol)) := substitute R.body p.1 p.2

theorem run_fast (e : G.Symbol ≃ Fin n) (b : H.Symbol → Bits) :
    Fast (job (symbol e)) (file b) R.run :=
  substitute_fast (R.body_fast e b)

theorem entrance (u : Net G J A B) (ht : u.Timed) {ε : ℝ} (hp : 0 < ε) :
    ∃ (I : Ports) (v : Net H I A B), Translation u v (work w d) d ε ∧
      R.run (localBits u.events.length ε, encode u) = encode v := by
  let i := localBits u.events.length ε
  let L := R.impl i
  let y := canonical u
  have hf := R.fits i
  obtain ⟨hv, ht', he, hs, hc⟩ :=
    hf.compile y (canonical_numbered u).once ((canonical_timed u).mpr ht)
  refine ⟨Ports.of (L.expand y).Live, L.compile y,
    ⟨hv, ht', ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [← local_clock]
    rwa [show y = canonical u from rfl, canonical_ticks] at he
  · rw [show y = canonical u from rfl, canonical_length] at hc
    exact hc.trans (Nat.mul_le_mul_left _ (local_size _ _ _ _))
  · rw [show y = canonical u from rfl, canonical_space] at hs
    exact hs.trans (Nat.mul_le_mul_left _ (work_le _ _))
  · have h := hf.translate (R.close i) (radius_pos _).le y
    rw [show y = canonical u from rfl, canonical_ideal, canonical_length] at h
    rw [← Net.packed_ideal (L.expand (canonical u))] at h
    exact h.mono (local_error _ hp)
  have hy : encode y = encode u := by
    rw [← encode_forget, canonical_forget, encode_forget]
  rw [run, ← hy, R.expand]
  exact (encode_index (L.expand y) (L.expand y).enumerate).symm

end Bank

end

/-!
## The mixed and unitary source alphabets from Definition 19
-/

section

open Target Program

theorem load_algebraic (x : Wire A Q) : Algebraic (loadWord (Q := Q) (A := A) x) := by
  intro i j
  rw [loadWord, Matrix.of_apply]
  split
  · exact isAlgebraic_one
  exact isAlgebraic_zero

theorem trace_algebraic (Q A : Ports) : AlgebraicKraus (traceWord Q A) := by
  intro i j k
  simp only [traceWord, Matrix.of_apply]
  split
  · exact isAlgebraic_one
  exact isAlgebraic_zero

theorem instruction_algebraic {T : SetUp Q} (ha : AlgebraicSet T.letters)
    (i : Instruction T) : AlgebraicKraus i.operation := by
  cases i with
  | apply u => exact fun _ => ha u.val u.property
  | wait => exact fun _ => Algebraic.one _
  | fresh => exact fun _ => load_algebraic (A := one) (Q := Q) (fun _ => T.blank)
  | discard => exact trace_algebraic _ _

theorem source_valid {T : SetUp Q} (h : T.Valid) (ha : AlgebraicSet T.letters) :
    Source (source T) := fun g =>
  ⟨(source_bounded h g).1, instruction_algebraic ha (sourceLetter T g)⟩

theorem complete_valid {T : SetUp Q} (h : T.Valid) (ha : AlgebraicSet T.letters) :
    Source (alphabet T) := by
  have ht := h.fan_in
  have hn : 0 < Fintype.card T.arity := Fintype.card_pos
  intro g
  refine ⟨?_, instruction_algebraic ha g⟩
  change 0 < arity (Instruction.input g) (Instruction.output g)
  cases g with
  | apply => exact lt_max_of_lt_left hn
  | wait | fresh | discard =>
    simp only [Instruction.input, Instruction.output]
    decide

theorem source_finite {T : SetUp Q} (h : T.letters.Finite) : Finite (source T).Symbol := by
  let := h.fintype
  exact inferInstanceAs (Finite (Option T.letters))

theorem theorem7_universal {K W : SetUp Q}
    (hk : K.Valid) (hf : K.letters.Finite) (ha : AlgebraicSet K.letters)
    (hw : W.Valid) (hb : AlgebraicSet W.letters) :
    Efficient (source K) (alphabet W) := by
  let := source_finite hf
  exact theorem7_algebraic (source_valid hk ha) hw hb

end

/-!
## Synchronizing a finite menu of polynomial-time Kraus maps
-/

section

open Script Program Target

def PolySource (G : Alphabet Q) :=
  ∀ g, 0 < arity (G.input g) (G.output g) ∧ PolyKraus (G.gate g)

theorem Source.poly (h : Source G) : PolySource G :=
  fun g => ⟨(h g).1, (h g).2.poly⟩

theorem source_poly {W : SetUp Q} (h : W.Valid) (hp : PolySet W.letters) :
    PolySource (source W) := by
  intro g
  refine ⟨(source_bounded h g).1, ?_⟩
  change PolyKraus (Instruction.operation (sourceLetter W g))
  cases g with
  | none => exact fun _ => (Algebraic.one _).polynomial
  | some u => exact fun _ => hp _ u.property

theorem bank_poly [Finite G.Symbol] (hg : PolySource G) (hc : Complete H)
    (gen : ∀ {A B : Ports} (K : Device Q A B), K.IsTP → PolyKraus K →
      Generates H (bus Q A) (bus Q B) K.map) :
    ∃ w d, 0 < w ∧ Nonempty (Bank G H w d) := by
  apply bank_of_choices (fun g => (hg g).1)
  intro g
  apply choice_of_generation (hg g).1 _ (gen _ (G.complete g) (hg g).2)
  intro A ha
  obtain ⟨w, _, h⟩ := hc A A
  have h' := h.rest (lt_max_of_lt_left (Fintype.card_pos_iff.mpr ha))
  exact ⟨w, h'.elim id id⟩

open PolynomialMachine TwoBlockSumBoundary.PolynomialFrame

attribute [local instance] PolynomialMachine.prime17

theorem installed_poly_bank {K : Alphabet (fieldPorts 17)} [Finite K.Symbol]
    (hk : PolySource K) :
    ∃ w d, 0 < w ∧ Nonempty (Bank K (polynomialAlphabet 17) w d) := by
  apply bank_poly hk machine_complete
  intro A B T ht hp
  exact PolynomialMachine.print_poly_channel _ _ T ht hp

theorem theorem7_installed_polytime {K : Alphabet (fieldPorts 17)} [Finite K.Symbol]
    (hk : PolySource K) : Efficient K (polynomialAlphabet 17) := by
  obtain ⟨_, _, hw, ⟨R⟩⟩ := installed_poly_bank hk
  exact R.efficient hw

end

section

open Program

variable {S T : Ports}

/-!
## The physical dimension adapter preserves the algebraic presentation

Invalid input digits use the same local reset matrices as the joint
fault argument. The proof covers every branch of the reset.
-/

theorem unpack_algebraic (a : Adapter Q T) (A : Ports) : AlgebraicKraus (a.unpack A) := by
  intro j x y
  rw [a.unpack_entry j]
  split
  · exact isAlgebraic_one
  exact isAlgebraic_zero

theorem Source.guard (h : Source G) (a : Adapter Q T) : Source (G.guard a) := by
  intro g
  refine ⟨(h g).1, fun i => ?_⟩
  change Algebraic ((a.pack _).op i.1 * ((G.gate g).op i.2.1 * (a.unpack _).op i.2.2))
  exact (algebraic_inclusion (a.inclusion (G.output g))).mul
    (((h g).2 _).mul (unpack_algebraic _ _ _))

theorem Source.gates [Nonempty S] (h : Source G) (a : Adapter Q (words S T)) :
    Source (a.gates G) := by
  intro g
  constructor
  · change 0 < arity (grid (G.input g) S) (grid (G.output g) S)
    rw [grid_arity]
    exact Nat.mul_pos (h g).1 Fintype.card_pos
  intro i x y
  exact ((h.guard a) g).2 i (collect (G.output g) S T x) (collect (G.input g) S T y)

/-!
## Lifting effective entries through reset and digit adapters
-/

theorem PolySource.guard (h : PolySource G) (a : Adapter Q T) : PolySource (G.guard a) := by
  intro g
  refine ⟨(h g).1, fun i => ?_⟩
  change PolyEntries ((a.pack _).op i.1 * ((G.gate g).op i.2.1 * (a.unpack _).op i.2.2))
  exact (algebraic_inclusion (a.inclusion (G.output g))).polynomial.mul
    (((h g).2 _).mul (unpack_algebraic _ _ _).polynomial)

theorem PolySource.gates [Nonempty S] (h : PolySource G) (a : Adapter Q (words S T)) :
    PolySource (a.gates G) := by
  intro g
  constructor
  · change 0 < arity (grid (G.input g) S) (grid (G.output g) S)
    rw [grid_arity]
    exact Nat.mul_pos (h g).1 Fintype.card_pos
  intro i x y
  exact ((h.guard a) g).2 i (collect (G.output g) S T x) (collect (G.input g) S T y)

end

/-!
## The exact installed polynomial alphabet admits algebraic descriptions
-/

section

open ReversibleArithmetic PolynomialMachine TwoBlockSumBoundary.PolynomialFrame

variable {p : ℕ} [Fact p.Prime]

theorem forward_algebraic {X : Type} [DecidableEq X] (e : Equiv.Perm X) :
    Algebraic (forwardMatrix e) := by
  intro i j
  rw [LevelReduction.forward_entry]
  split
  · exact isAlgebraic_one
  exact isAlgebraic_zero

theorem field_algebraic {b : Bool} (g : FieldGate p b) : Algebraic g.matrix := by
  cases g with
  | idle => exact Algebraic.one _
  | shift | scale | plus | minus | reflect | swap => exact forward_algebraic _
  | phase a => exact algebraic_diag (v := FieldGate.linear a) (fun _ => algebraic_character _)
  | coupled a =>
    exact algebraic_diag (v := FieldGate.quadratic a) (fun _ => algebraic_character _)

theorem extra_algebraic (g : Extra p) : Program.AlgebraicKraus g.operation := by
  cases g with
  | fourier a =>
    exact fun _ i j => algebraic_weighted a (oneBasis (fieldPorts p) i)
      (oneBasis (fieldPorts p) j)
  | toffoli => exact fun _ => forward_algebraic (productShift p)
  | blank => exact fun _ => load_algebraic (Q := fieldPorts p) (A := one) (fun _ => (0 : ZMod p))
  | discard => exact trace_algebraic _ _

theorem source_polynomial (p : ℕ) [Fact p.Prime] : Source (polynomialAlphabet p) := by
  intro g
  refine ⟨polynomial_used g, ?_⟩
  rcases g with ⟨_, g⟩ | g
  · exact fun _ => field_algebraic g
  exact extra_algebraic g

theorem theorem7_prime (hp : 3 < p) :
    Efficient (polynomialAlphabet p) (Target.alphabet (PrimeGates.presentation p)) :=
  theorem7_algebraic (source_polynomial p) (PrimeGates.valid hp)
    PrimeGates.algebraic_presentation

theorem theorem7_css {K : Alphabet CSSGates.bit} [Finite K.Symbol] (hk : Source K) :
    Efficient K (Target.alphabet CSSGates.presentation) :=
  theorem7_algebraic hk CSSGates.presentation_valid CSSGates.algebraic_presentation

end

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
