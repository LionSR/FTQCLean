/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Compiler

/-!
# A bit format for circuits

Printing and parsing of the wiring and gates of a circuit in polynomial time, with the charge for
synchronizing waits.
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
## A bit format for complete wiring and gate descriptions

Postfix tokens contain individual hardware symbols, serial composition,
parallel composition and explicit port permutations. Parallel nodes
record both changes between the chosen order and the concatenation
of the two branch orders. Internal fault tags are omitted.
-/

abbrev Route := ℕ × List ℕ × List ℕ

abbrev Token (E : Type) := E ⊕ Route

def routeCode := both unary (both (lists unary) (lists unary))

def tokenCode (a : E → Bits) := BitTime.union a routeCode

def file (a : E → Bits) := lists (tokenCode a)

def serial : Token E := .inr (0, [], [])

def position (A : Ports) (x : A) : ℕ := (Fintype.equivFin A x).val

def order (A : Ports) (f : A → ℕ) : List ℕ :=
  List.ofFn (fun i => f ((Fintype.equivFin A).symm i))

def portMap {A B : Ports} (e : A ≃ B) := order A fun x => position B (e x)

def portSum (A C : Ports) := order (side A C) fun x =>
  Sum.elim (position A) (fun y => Fintype.card A + position C y) x

def parallel (A B C D : Ports) : Token E := .inr (1, portSum A C, portSum B D)

def routing (i : C ≃ A) (o : D ≃ B) : Token E := .inr (2, portMap i, portMap o)

def encode : {A B : Ports} → Net G J A B → List (Token G.Symbol)
  | _, _, .gate _ g => [.inl g]
  | _, _, .thenDo u v => encode u ++ encode v ++ [serial]
  | _, _, .both (A := A) (B := B) (C := C) (D := D) u v =>
    encode u ++ encode v ++ [parallel A B C D]
  | _, _, .wires u i o => encode u ++ [routing i o]

theorem encode_index (u : Net G J A B) (f : J → I) : encode (u.index f) = encode u := by
  induction u <;> simp_all only [Net.index, encode]

theorem encode_forget (u : Net G J A B) : encode u.forget = encode u :=
  encode_index u _

theorem file_inj {a : E → Bits} (ha : Function.Injective a) : Function.Injective (file a) := by
  have hr : Function.Injective routeCode :=
    both_inj unary_inj (both_inj (lists_inj unary_inj) (lists_inj unary_inj))
  apply lists_inj
  intro x y he
  cases x <;> cases y <;> simp_all [tokenCode, BitTime.union, ha.eq_iff, hr.eq_iff]

/-!
## Reading a printed circuit back into a tree of ordered operations
-/

inductive Tree (E : Type)
  | gate (e : E)
  | thenDo (u v : Tree E)
  | both (u v : Tree E) (i o : List ℕ)
  | wires (u : Tree E) (i o : List ℕ)

def ordered : {A B : Ports} → Net G J A B → Tree G.Symbol
  | _, _, .gate _ g => .gate g
  | _, _, .thenDo u v => .thenDo (ordered u) (ordered v)
  | _, _, .both (A := A) (B := B) (C := C) (D := D) u v =>
    .both (ordered u) (ordered v) (portSum A C) (portSum B D)
  | _, _, .wires u i o => .wires (ordered u) (portMap i) (portMap o)

def push : List (Tree E) → Token E → List (Tree E)
  | s, .inl e => .gate e :: s
  | v :: u :: s, .inr (0, _, _) => .thenDo u v :: s
  | v :: u :: s, .inr (1, i, o) => .both u v i o :: s
  | u :: s, .inr (2, i, o) => .wires u i o :: s
  | _, _ => []

theorem parse (u : Net G J A B) (s : List (Tree G.Symbol)) :
    (encode u).foldl push s = ordered u :: s := by
  induction u generalizing s with
  | gate => rfl
  | thenDo u v hu hv | both u v hu hv =>
    rw [encode, List.foldl_append, List.foldl_append, hu, hv]
    rfl
  | wires u i o hu =>
    rw [encode, List.foldl_append, hu]
    rfl

theorem unique {A' B' : Ports} {u : Net G J A B} {v : Net G I A' B'}
    {a : G.Symbol → Bits} (ha : Function.Injective a) (h : file a (encode u) = file a (encode v)) :
    ordered u = ordered v := by
  have he := congrArg (fun t => List.foldl push [] t) (file_inj ha h)
  simpa only [parse, List.cons.injEq, and_true] using he

theorem portMap_inj {e f : A ≃ B} (h : portMap e = portMap f) : e = f := by
  have he := List.ofFn_injective h
  apply Equiv.ext
  intro i
  have hi := congrFun he (Fintype.equivFin A i)
  simp only [Equiv.symm_apply_apply] at hi
  exact (Fintype.equivFin B).injective (Fin.ext hi)

theorem portSum_length (A C : Ports) :
    (portSum A C).length = Fintype.card A + Fintype.card C := by
  rw [portSum, order, List.length_ofFn]
  exact Fintype.card_sum

/-!
## Printing concatenations, cell expansions and durations in polynomial time
-/

section

structure Printed (u : ℕ → Script G A B) : Prop where
  ticks : Fast unary unary fun k => (u k).ticks
  code : ∀ a, Fast unary (file a) fun k => encode (u k)

theorem Printed.fixed (u : Script G A B) : Printed (fun _ => u) :=
  ⟨Fast.const _, fun _ => Fast.const _⟩

theorem Printed.thenDo {u : ℕ → Script G A B} {v : ℕ → Script G B C}
    (hu : Printed u) (hv : Printed v) : Printed fun k => (u k).thenDo (v k) := by
  constructor
  · simp only [Net.ticks]
    exact Fast₂.add.comp hu.ticks hv.ticks
  intro a
  simp only [encode]
  exact Fast₂.append.comp (Fast₂.append.comp (hu.code a) (hv.code a)) (Fast.const _)

theorem fixed_expansion {w : ℕ → List (Fin m)} (h : Fast unary (word m) w)
    (a : E → Bits) (f : Fin m → List E) : Fast unary (lists a) fun k => (w k).flatMap f :=
  h.flatMap ((Fast.fixed f (lists a)).comp Fast.snd)

theorem fixed_sum {w : ℕ → List (Fin m)} (h : Fast unary (word m) w) (f : Fin m → ℕ) :
    Fast unary unary fun k => ((w k).map f).sum := by
  have ha := fixed_expansion h flag fun i => List.replicate (f i) true
  apply ((Fast.list_length _).comp ha).of_eq
  intro k
  induction w k with
  | nil => rfl
  | cons i s ih =>
    rw [List.flatMap_cons, List.length_append, List.length_replicate, ih, List.map_cons,
      List.sum_cons]

open Program

variable {L : Layout Q E} [Fintype E] [DecidableEq E]
    {S : Set (Matrix.unitaryGroup E ℂ)} (B : Builder G L S w)

theorem assemble_time (u : List (Fin B.m)) :
    (B.assemble u).time = B.empty.time + (u.map fun i => (B.cell i).time).sum := by
  induction u with
  | nil => simp [Builder.assemble]
  | cons i s ih =>
    rw [Builder.assemble, Program.seq_time, ih, List.map_cons, List.sum_cons]
    omega

theorem assemble_code (u : List (Fin B.m)) :
    encode (B.assemble u).net = encode B.empty.net ++
      u.reverse.flatMap (fun i => encode (B.cell i).net ++ [serial]) := by
  induction u with
  | nil => simp [Builder.assemble]
  | cons i s ih =>
    rw [Builder.assemble]
    change encode ((B.assemble s).net.thenDo (B.cell i).net) = _
    simp only [encode, ih, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.append_assoc]

theorem print_assemble {u : ℕ → List (Fin B.m)} (h : Fast unary (word B.m) u) :
    Printed fun k => (B.assemble (u k)).net := by
  constructor
  · apply (Fast₂.add.comp (Fast.const B.empty.time)
      (fixed_sum h (fun i => (B.cell i).time))).of_eq
    exact fun k => (assemble_time _ _).symm
  intro a
  have hr := (Fast.reverse _).comp h
  have hf := fixed_expansion hr (tokenCode a) (fun i => encode (B.cell i).net ++ [serial])
  apply (Fast₂.append.comp (Fast.const (encode B.empty.net)) hf).of_eq
  exact fun k => (assemble_code _ _).symm

end

/-!
## Uniform printed approximations and their physical charges
-/

section

open Program

def clock (w d k : ℕ) := w * (k + 1) ^ d

theorem clock_base (w d k : ℕ) : w ≤ clock w d k :=
  Nat.le_mul_of_pos_right _ (by positivity)

theorem clock_mono {w' d' : ℕ} (hw : w ≤ w') (hd : d ≤ d') (k : ℕ) :
    clock w d k ≤ clock w' d' k :=
  Nat.mul_le_mul hw (Nat.pow_le_pow_right (by omega) hd)

theorem clock_fast (w d : ℕ) : Fast unary unary (clock w d) :=
  Fast₂.mul.comp (Fast.const w) (Fast.succ.power_unary d)

theorem overhead (h : n ≤ m * (t + 1 + 1) ^ d) :
    w * (n + 1) ≤ clock (w * (m * 2 ^ d + 1)) d t := by
  rw [clock, Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw [Nat.succ_mul, Nat.mul_assoc, ← Nat.mul_pow]
  exact Nat.add_le_add (h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
    (show 0 < (t + 1) ^ d by positivity)

variable {X Y Z : Type} {L : Layout Q X} {M : Layout Q Y} {N : Layout Q Z}
    [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

def Generates (G : Alphabet Q) (L : Layout Q X) (M : Layout Q Y) (T : Process X Y) :=
  ∃ (w d : ℕ) (P : ℕ → Program G L M), 0 < w ∧ Printed (fun k => (P k).net) ∧
    ∀ k, (P k).Within w (clock w d k) ∧ Diamond ((P k).channel.map - T) (FinitePrecision.radius k)

omit [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem framed_bound (P : Program G L M) (R : Program G M N)
    {T : Program G M M} (h : T.Within w (clock w d t)) :
    ((P.seq T).seq R).Within (cost P R w) (clock (cost P R w) d t) := by
  have hh := ((P.own_charge.mono (show P.charge ≤ cost P R w by unfold cost; omega)
      (clock_base _ d t)).seq (h.mono (by unfold cost; omega) le_rfl)).seq
    (R.own_charge.mono (by unfold cost; omega) (clock_base _ d t))
  simpa only [cost, clock, Nat.add_mul] using hh

theorem Generates.frame (P : Program G L M) (R : Program G M N) {T : Process Y Y}
    (h : Generates G M M T) : Generates G L N (R.channel.map.comp (T.comp P.channel.map)) := by
  obtain ⟨w, d, v, hw, hv, he⟩ := h
  refine ⟨cost P R w, d, fun k => (P.seq (v k)).seq R, by unfold cost; omega,
    ((Printed.fixed P.net).thenDo hv).thenDo (Printed.fixed R.net), fun k => ?_⟩
  refine ⟨framed_bound P R (he k).1, ?_⟩
  rw [Program.channel_seq, Program.channel_seq]
  exact frame_error P R (he k).2 (FinitePrecision.radius_pos k).le

end

section

open Script

/-!
## Adding a one-tick physical wait at a live port boundary

The printer has a fixed prefix and suffix per wait. Input waits
handle operations whose outputs are entirely discarded.
-/

structure Wait (G : Alphabet Q) (A B : Ports) (w : ℕ) where
  step : Script G A B → Script G A B
  charge : ∀ {t} {u}, Charge u w t → Charge (step u) w (t + w)
  ticks : ∀ u, (step u).ticks = u.ticks + 1
  ideal : ∀ u, (step u).ideal.map = u.ideal.map
  before : List (Token G.Symbol)
  after : List (Token G.Symbol)
  print : ∀ u, encode (step u) = before ++ encode u ++ after

theorem wait_exists (h : Pulse G A w ∨ Pulse G B w) : Nonempty (Wait G A B w) := by
  rcases h with ⟨p, hp, ht, he⟩ | ⟨p, hp, ht, he⟩
  · refine ⟨⟨fun u => p.thenDo u, ?_, ?_, ?_, encode p, [serial], fun _ => rfl⟩⟩
    · intro t u h
      rw [Nat.add_comm]
      exact hp.thenDo h
    · intro u
      rw [Net.ticks, ht, Nat.add_comm]
    intro u
    rw [ideal_then, he, LinearMap.comp_id]
  refine ⟨⟨fun u => u.thenDo p, fun h => h.thenDo hp, ?_, ?_, [],
    encode p ++ [serial], ?_⟩⟩
  · intro u
    rw [Net.ticks, ht]
  · intro u
    rw [ideal_then, he, LinearMap.id_comp]
  intro u
  rw [encode, List.nil_append, List.append_assoc]

namespace Wait

variable (r : Wait G A B w)

theorem spec {u : Script G A B} (h : Charge u w t) (n : ℕ) :
    Charge (r.step^[n] u) w (t + n * w) ∧ (r.step^[n] u).ticks = u.ticks + n ∧
      (r.step^[n] u).ideal.map = u.ideal.map := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.succ_mul, ← Nat.add_assoc]
    exact ⟨r.charge ih.1, by rw [r.ticks, ih.2.1, Nat.add_assoc], (r.ideal _).trans ih.2.2⟩

end Wait

/-!
## Polynomial-time printing and exact charges for synchronization
-/

namespace Wait

variable (r : Wait G A B w) {u : ℕ → Script G A B}

theorem length_bound (a : G.Symbol → Bits) (u : Script G A B) (n : ℕ) :
    (file a (encode (r.step^[n] u))).length ≤
      (file a (encode u)).length + n * ((file a r.before).length + (file a r.after).length) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', r.print, Nat.succ_mul]
    apply (append_size (tokenCode a) _ _).trans
    have hh := append_size (tokenCode a) r.before (encode (r.step^[n] u))
    unfold file at ih ⊢
    omega

theorem printing (hu : Printed u) {n : ℕ → ℕ} (hn : Fast unary unary n) :
    Printed fun k => r.step^[n k] (u k) := by
  constructor
  · apply (Fast₂.add.comp hu.ticks hn).of_eq
    intro k
    induction n k with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', r.ticks, ← ih]
      rfl
  intro a
  let f (l : List (Token G.Symbol)) := r.before ++ l ++ r.after
  have hf : Fast (file a) (file a) f :=
    Fast₂.append.comp (Fast₂.append.comp (Fast.const _) (Fast.identity _)) (Fast.const _)
  let c := (file a r.before).length + (file a r.after).length
  exact Fast.iterate (s := fun k i => encode (r.step^[i] (u k))) hn (hu.code a) hf
    (fun _ _ _ => by rw [Function.iterate_succ_apply', r.print])
    ((hu.code a).size.add (hn.unary_bound.mul (Bound.const _ c)))
    (fun k i hi => (r.length_bound a (u k) i).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _))

def pad (r : Wait G A B w) (d : ℕ) (u : ℕ → Script G A B) (k : ℕ) :=
  r.step^[clock w d k - (u k).ticks] (u k)

theorem padded (d : ℕ) (hu : Printed u) : Printed (r.pad d u) :=
  r.printing hu (Fast₂.sub.comp (clock_fast _ _) hu.ticks)

theorem pad_spec {k : ℕ} (hu : Charge (u k) w (clock w d k)) :
    Charge (r.pad d u k) w (slots w (clock w d k)) ∧
      (r.pad d u k).ticks = clock w d k ∧ (r.pad d u k).ideal.map = (u k).ideal.map := by
  obtain ⟨hc, ht, he⟩ := r.spec hu (clock w d k - (u k).ticks)
  exact ⟨hc.mono le_rfl (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _),
    ht.trans (Nat.add_sub_of_le hu.time), he⟩

end Wait

end

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
