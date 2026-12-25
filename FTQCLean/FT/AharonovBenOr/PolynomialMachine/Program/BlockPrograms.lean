/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.PrivateDecisions

/-!
# Programs that combine live and fresh blocks

Fresh blocks attached to live data, delays, and the records seen by the private decision lanes.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialMachine

open Network ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y Z : Type}

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p
local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wₚ" => registers p

/-!
## Combining live blocks and fresh targets

Two logical column indices may share an arbitrary reference. Even
the disturbed term factors only across sites in the generators.
-/

section

def zipped (A : Matrix (I → X) J ℂ) (B : Matrix (I → Y) J ℂ) :
    Matrix (I → X × Y) J ℂ := Matrix.of fun u j =>
      A (fun i => (u i).1) j * B (fun i => (u i).2) j

variable [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]

theorem zip_apply (E : I → Matrix X X ℂ) (F : I → Matrix Y Y ℂ)
    (A : Matrix (I → X) J ℂ) (B : Matrix (I → Y) J ℂ) :
    zipped (Matrix.piKronecker E * A) (Matrix.piKronecker F * B) =
      Matrix.piKronecker (fun i => E i ⊗ₖ F i) * zipped A B := by
  ext u j
  rw [zipped, Matrix.of_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← Equiv.sum_comp (combineEquiv I X Y), Fintype.sum_prod_type]
  rw [mul_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Matrix.piKronecker_apply, Matrix.kroneckerMap_apply, Finset.prod_mul_distrib]
  change ((∏ i, F i (u i).2 (y i)) * B y j) * ((∏ i, E i (u i).1 (x i)) * A x j) =
    ((∏ i, E i (u i).1 (x i)) * ∏ i, F i (u i).2 (y i)) * (A x j * B y j)
  ring

variable [DecidableEq X] [DecidableEq Y] {s t : Finset I}
  {A U : Matrix (I → X) J ℂ} {B V : Matrix (I → Y) J ℂ}

theorem zip_window (ha : A ∈ Window s U) (hb : B ∈ Window t V) :
    zipped A B ∈ Window (s ∪ t) (zipped U V) := by
  let W := Window (s ∪ t) (zipped U V)
  refine Submodule.span_induction₂ (p := fun A B _ _ => zipped A B ∈ W)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha hb
  · rintro _ _ ⟨E, he, rfl⟩ ⟨F, hf, rfl⟩
    rw [zip_apply]
    refine Submodule.subset_span ⟨_, fun i hi => ?_, rfl⟩
    rw [he i (fun h => hi (mem_union_left _ h)), hf i (fun h => hi (mem_union_right _ h)),
      Matrix.one_kronecker_one]
  · intro A _
    convert W.zero_mem using 1
    ext
    simp [zipped]
  · intro B _
    convert W.zero_mem using 1
    ext
    simp [zipped]
  · intro A B C _ _ _ ha hb
    convert W.add_mem ha hb using 1
    ext
    simp [zipped, add_mul]
  · intro A B C _ _ _ hb hc
    convert W.add_mem hb hc using 1
    ext
    simp [zipped, mul_add]
  · intro c A B _ _ h
    convert W.smul_mem c h using 1
    ext
    simp [zipped]
    ring
  · intro c A B _ _ h
    convert W.smul_mem c h using 1
    ext
    simp [zipped]
    ring

omit [Fintype Y] [DecidableEq Y] in
theorem pull_window (ha : A ∈ Window s U) (u : Z → J) :
    A.submatrix id u ∈ Window s (U.submatrix id u) := by
  let W := Window s (U.submatrix id u)
  refine Submodule.span_induction (p := fun M _ => M.submatrix id u ∈ W) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨E, he, rfl⟩
    exact Submodule.subset_span ⟨E, he, rfl⟩
  · simp
  · intro B C _ _ hb hc
    exact W.add_mem hb hc
  · intro c B _ hb
    exact W.smul_mem _ hb

end

/-!
## Delays and shared time boundaries

The duration is an actual number of paid ticks. Each column has a
distinct occurrence at every tick, even while a target is prepared.
-/

section

variable (L : Layout (fieldPorts p) X) [Occupied L]
  (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]

def delayBank (n : ℕ) :
    Program.Batch (fun _ : I => extraWait (hold L) n) (n + 1) :=
  Program.Batch.assemble _ fun _ => by rw [wait_time, hold_time, Nat.add_comm]

def delay (n : ℕ) : Program G₁ (L.many I) (L.many I) := (delayBank L I n).program

theorem delay_time (n : ℕ) : (delay L I n).time = n + 1 := (delayBank L I n).time

variable {I} [Fintype X] [DecidableEq X] {n a : ℕ}

theorem delay_spread {A : Matrix (I → X) (I → X) ℂ}
    (h : (delay L I n).act a A) :
    ∃ s : Finset I, s.card ≤ a ∧ ∀ {t} (U T : Matrix (I → X) J ℂ),
      T ∈ Window t U → A * T ∈ Window (s ∪ t) U := by
  have h0 : ∀ _ : I, (1 : Matrix X X ℂ)ᴴ * 1 = 1 := by simp
  obtain ⟨s, hs, hu⟩ := window_batch (J := J) (delayBank L I n) (F := fun _ => 1)
    h0 (fun _ => (wait_exact _ (hold_exact L) n).line) h
  refine ⟨s, hs, fun {_} U T ht => ?_⟩
  simpa only [Matrix.piKronecker_one, Matrix.one_mul] using hu U T ht

def Source {L : Layout Σp X} (P : Program G₁ ∅ₚ (L.many I))
    (U : Matrix (I → X) Unit ℂ) (k : ℕ) : Prop :=
  ∀ ⦃n A⦄, n ≤ k → P.act n A → ∃ s : Finset I, s.card ≤ n ∧ A ∈ Window s U

theorem Source.pad {P : Program G₁ ∅ₚ (L.many I)} {U : Matrix (I → X) Unit ℂ} {k : ℕ}
    (hp : Source P U k) (n : ℕ) : Source (P.seq (delay L I n)) U k := by
  intro a A ha h
  obtain ⟨b, c, B, C, rfl, hb, hc, rfl⟩ := Program.seq_act h
  obtain ⟨s, hs, hm⟩ := hp (by omega) hb
  obtain ⟨t, ht, ht'⟩ := delay_spread (J := Unit) L hc
  exact ⟨t ∪ s, (card_union_le _ _).trans (by omega), ht' _ _ hm⟩

end

/-!
## Composing charged procedures on logical columns

A procedure may be applied to disturbed inputs. The new bad set
depends on the actual charged branch, before choosing any incoming
error or logical reference.
-/

section

variable [Fintype I] [DecidableEq I]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  {L : Layout (fieldPorts p) X} {M : Layout (fieldPorts p) Y}
  {N : Layout (fieldPorts p) Z} {k : ℕ}

def Moves {G : Alphabet Σp} (P : Program G (L.many I) (M.many I)) (k : ℕ)
    (U : Matrix (I → X) J ℂ) (V : Matrix (I → Y) J ℂ) : Prop :=
  ∀ ⦃n A⦄, n ≤ k → P.act n A → ∃ s : Finset I, s.card ≤ n ∧
    ∀ {t : Finset I} (T : Matrix (I → X) J ℂ), t.card + n ≤ k →
      T ∈ Window t U → A * T ∈ Window (s ∪ t) V

variable {G : Alphabet (fieldPorts p)} {P : Program G (L.many I) (M.many I)}
  {R : Program G (M.many I) (N.many I)}
  {U : Matrix (I → X) J ℂ} {V : Matrix (I → Y) J ℂ} {W : Matrix (I → Z) J ℂ}

theorem Moves.seq (h : Moves P k U V) (g : Moves R k V W) : Moves (P.seq R) k U W := by
  intro n A hn ha
  obtain ⟨a, b, B, C, rfl, hb, hc, rfl⟩ := Program.seq_act ha
  obtain ⟨s, hs, hs'⟩ := h (by omega) hb
  obtain ⟨t, ht, ht'⟩ := g (by omega) hc
  refine ⟨t ∪ s, (card_union_le _ _).trans (by omega), ?_⟩
  intro d T hd hm
  rw [Matrix.mul_assoc, Finset.union_assoc]
  exact ht' _ (by have := card_union_le s d; omega) (hs' _ (by omega) hm)

theorem Moves.line (h : Moves P k U V) {A} (ha : P.act 0 A) :
    ∃ c : ℂ, A * U = c • V := by
  obtain ⟨s, hs, hu⟩ := h (Nat.zero_le _) ha
  have he := hu U (t := ∅) (by simp) (window_unit _ _)
  rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hs), empty_union] at he
  exact empty_window he

theorem batch_moves {D : I → Program G L M} {n : ℕ} (b : Program.Batch D n)
    {F : I → Matrix Y X ℂ} (hf : ∀ i, (F i)ᴴ * F i = 1)
    (hd : ∀ i, (D i).Line (F i)) (U : Matrix (I → X) J ℂ) :
    Moves b.program k U (Matrix.piKronecker F * U) := by
  intro m R _ h
  obtain ⟨s, hs, hc⟩ := window_batch (J := J) b hf hd h
  exact ⟨_, hs, fun _ _ ht => hc _ _ ht⟩

theorem delay_moves [Nonempty I] [Occupied L] (n : ℕ) (U : Matrix (I → X) J ℂ) :
    Moves (delay L I n) k U U := by
  intro m A _ h
  obtain ⟨s, hs, hc⟩ := delay_spread (J := J) L h
  exact ⟨_, hs, fun _ _ ht => hc _ _ ht⟩

end

/-!
## Charging a fresh prepared block alongside live data

The original input is held throughout the preparation. Both branches
include the last tick before grouping corresponding columns.
-/

section

def besideFresh (U : Matrix (I → X) J ℂ) (V : Matrix (I → Y) Unit ℂ) :
    Matrix (I → X × Y) J ℂ := zipped U (V.submatrix id fun _ => ())

variable [Fintype I] [DecidableEq I] [Nonempty I]
  (L : Layout (fieldPorts p) X) [Occupied L]
  {M : Layout (fieldPorts p) Y} [Occupied M]

def attachFresh (P : Program G₁ ∅ₚ (M.many I)) :
    Program G₁ (L.many I) ((L.pair M).many I) :=
  ((delay L I P.time).par (P.seq (delay M I 0)) (by
    rw [delay_time, Program.seq_time, delay_time])).route
      (Wiring.addRight _) (Wiring.separate L M I)

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {P : Program (polynomialAlphabet p) (vacuum p) (M.many I)}
  {V : Matrix (I → Y) Unit ℂ} {k : ℕ}

theorem Source.live (hp : Source P V k) (U : Matrix (I → X) J ℂ) :
    Moves (attachFresh L P) k U (besideFresh U V) := by
  intro n A hn h
  obtain ⟨B, hb, rfl⟩ := Program.route_act h
  obtain ⟨a, b, C, D, rfl, hc, hd, rfl⟩ := Program.par_act hb
  obtain ⟨s, hs, hm⟩ := delay_spread (J := J) L hc
  obtain ⟨t, ht, ht'⟩ := hp.pad M 0 (by omega) hd
  refine ⟨s ∪ t, (card_union_le s t).trans (Nat.add_le_add hs ht), ?_⟩
  intro d T _ hT
  have he : ((C ⊗ₖ D).submatrix (Wiring.separate L M I).basis
      (Wiring.addRight (L.many I)).basis) * T = besideFresh (C * T) D := by
    ext x j
    rw [Matrix.mul_apply]
    change (∑ y, (C (fun i => (x i).1) y * D (fun i => (x i).2) ()) * T y j) =
      (C * T) (fun i => (x i).1) j * D (fun i => (x i).2) ()
    rw [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _
  rw [he, show s ∪ t ∪ d = s ∪ d ∪ t from union_right_comm _ _ _]
  exact zip_window (hm U T hT) (pull_window ht' (fun _ => ()))

end

/-!
## Connecting the charged program to the record criterion

The criterion is an algebraic statement on clean slices of a specified
input matrix. It has no noisy-circuit or global success premise.
-/

section

variable [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {k : ℕ}

omit [DecidableEq I] [Fintype X] in
theorem perm_tensor (e : I → Equiv.Perm X) :
    Matrix.piKronecker (fun i => forwardMatrix (e i)) =
      forwardMatrix (Equiv.piCongrRight e) := by
  ext x y
  rw [Matrix.piKronecker_apply, fwd]
  simp only [fwd]
  exact delta_product x (fun i => e i (y i))

theorem perm_pull (e : I → Equiv.Perm X) (T : Matrix (I → X) J ℂ)
    (x : I → X) (j : J) :
    (Matrix.piKronecker (fun i => forwardMatrix (e i)) * T) x j =
      T (fun i => (e i).symm (x i)) j := by
  rw [perm_tensor, pre_map]
  rfl

variable [Nonempty I] (L : Layout (fieldPorts p) X) [Occupied L]

def applyAll (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (e : Equiv.Perm X) :
    Program G₁ (L.many I) (L.many I) :=
  (Program.Batch.assemble (t := (reversible L e).time)
    (fun _ : I => reversible L e) (fun _ => rfl)).program

theorem apply_moves (e : Equiv.Perm X) (U : Matrix (I → X) J ℂ) :
    Moves (applyAll L I e) k U (Matrix.piKronecker (fun _ : I => forwardMatrix e) * U) :=
  batch_moves _ (fun _ => forward_gram e) (fun _ => reversible_line L e) U

variable (M : Layout (fieldPorts p) Y) [Occupied M] [Fintype Y] [DecidableEq Y]
  (f : Decision I X Y)

def Effective (k : ℕ) (U : Matrix (I → X × Y) J ℂ) (V : Matrix (I → X) J ℂ) : Prop :=
  ∀ (s : Finset I), s.card ≤ k → ∀ r, rows U r = 0 ∨
    (Reliable s f r ∧ decided f r * rows U r ∈ Window s V)

theorem feed_moves {U : Matrix (I → X × Y) J ℂ} {V : Matrix (I → X) J ℂ}
    (he : Effective f k U V) : Moves (feed L M f) k U V := by
  intro n A _ h
  obtain ⟨s, hs, ha⟩ := feed_spread L M f h
  refine ⟨s, hs, ?_⟩
  intro t T ht hm
  exact ha.transfer hm V (he (s ∪ t) ((card_union_le _ _).trans (by omega)))

def couple (e : Equiv.Perm (X × Y)) (U : Matrix (I → X × Y) J ℂ) :=
  Matrix.piKronecker (fun _ : I => forwardMatrix e) * U

def interact (P : Program G₁ ∅ₚ (M.many I)) (e : Equiv.Perm (X × Y)) :
    Program G₁ (L.many I) (L.many I) :=
  ((attachFresh L P).seq (applyAll (L.pair M) I e)).seq (feed L M f)

theorem interact_moves {P : Program G₁ ∅ₚ (M.many I)} {V : Matrix (I → Y) Unit ℂ}
    (hp : Source P V k) (e : Equiv.Perm (X × Y)) {U T : Matrix (I → X) J ℂ}
    (he : Effective f k (couple e (besideFresh U V)) T) :
    Moves (interact L M f P e) k U T :=
  Moves.seq (Moves.seq (hp.live L U) (apply_moves (L.pair M) e _)) (feed_moves L M f he)

end

section

variable [Fintype I] [DecidableEq I]

local notation "Wd" => (I → ZMod p)
local notation "Letters" => Layout.many I (cell p)

/-!
## Preparing the private decoder registers

Before copying the input each symbol waits for a fresh blank on
its own lane. Each compromised pair contributes to the same set
of exceptions for the data and the blank.
-/

section

def readPair (p : ℕ) [Fact p.Prime] :
    Program (polynomialAlphabet p) (cell p) ((cell p).pair (cell p)) :=
  ((blank p).par (single .idle) rfl).route (Wiring.addLeft _) (Wiring.refl _)

theorem readPair_clean {A : Matrix (κ × κ) κ ℂ} (h : (readPair p).act 0 A)
    (t : κ × κ) (x : κ) (hn : A t x ≠ 0) : t.1 = 0 ∧ t.2 = x := by
  obtain ⟨B, hb, rfl⟩ := Program.route_act h
  obtain ⟨C, D, hc, hd, rfl⟩ := Program.par_clean hb
  change C t.1 () * D t.2 x ≠ 0 at hn
  rw [blank_matrix C hc, idle_matrix D hd, Matrix.of_apply, Matrix.one_apply] at hn
  by_cases ht : t.1 = 0
  · refine ⟨ht, ?_⟩
    by_contra he
    simp [he] at hn
  simp [ht] at hn

variable [Nonempty I]

def readBank (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (p : ℕ) [Fact p.Prime] :
    Program.Batch (fun _ : I => readPair p) 1 :=
  Program.Batch.assemble _ (fun _ => rfl)

theorem readBank_spread {n : ℕ} {A : Matrix (I → κ × κ) Wd ℂ}
    (h : (readBank I p).program.act n A)
    {t : I → κ × κ} {x : Wd} (hn : A t x ≠ 0) :
    ∃ s : Finset I, s.card ≤ n ∧ ∀ i ∉ s, (t i).1 = 0 ∧ (t i).2 = x i := by
  obtain ⟨k, M, rfl, hm, rfl⟩ := (readBank I p).factors h
  refine ⟨univ.filter (fun i => k i ≠ 0), Program.count_failed k, ?_⟩
  intro i hi
  have hz : k i = 0 := by simpa using hi
  rw [Matrix.piKronecker_apply] at hn
  exact readPair_clean (hz ▸ hm i) _ _ ((prod_ne_zero_iff.mp hn) i (mem_univ _))

end

/-!
## The records seen by the physical decision lanes

A nonzero output entry admits a compatible record at each clean
decision lane. The records can disagree on the failed copy columns.
No reader gets a noiseless broadcast of a global decoded value.
-/

section

omit [DecidableEq I] in
theorem local_output [DecidableEq X]
    {s : Finset I} {d : Decision I X Y} {A : Matrix (I → X) (I → X × Y) ℂ}
    (h : LocalDecisions s d A) {y : I → X} {t : I → X × Y}
    (ht : A y t ≠ 0) (i : I) (hi : i ∉ s) :
    ∃ w, Agrees s (fun j => (t j).2) w ∧ y i = d i w (t i).1 := by
  let v : I → Y := fun j => (t j).2
  let u : I → X := fun j => (t j).1
  by_contra hn
  suffices he : ∀ M ∈ response s d v, M y u = 0 from ht (he _ (h v))
  intro M hm
  induction hm using Submodule.span_induction with
  | mem T hT =>
    obtain ⟨L, hl, rfl⟩ := hT
    obtain ⟨w, hw, he⟩ := hl i hi
    rw [Matrix.piKronecker_apply]
    apply prod_eq_zero (mem_univ i)
    rw [he, fwd, ite_eq_right (fun hx => hn ⟨w, hw, hx⟩)]
  | zero => rfl
  | add _ _ _ _ ha hb => rw [Matrix.add_apply, ha, hb, zero_add]
  | smul _ _ _ ha => rw [Matrix.smul_apply, ha, smul_zero]

variable [Nonempty I]

def readProgram (d : Decision I κ κ) : Program G₁ (Wₚ I) (Wₚ I) :=
  ((readBank I p).program.seq (feed C₁ C₁ d)).route
    (Wiring.flatten Σp I) (Wiring.flatten Σp I)

theorem local_records {d : Decision I κ κ} {n : ℕ} {A : Matrix Wd Wd ℂ}
    (h : (readProgram d).act n A) {y x : Wd} (ht : A y x ≠ 0) :
    ∃ s : Finset I, s.card ≤ n ∧
      ∀ i ∉ s, ∃ w, Agrees s x w ∧ y i = d i w 0 := by
  obtain ⟨B, hb, rfl⟩ := Program.route_act h
  obtain ⟨a, b, C, D, rfl, hc, hd, rfl⟩ := Program.seq_act hb
  change (D * C) y x ≠ 0 at ht
  rw [Matrix.mul_apply] at ht
  obtain ⟨t, _, hh⟩ := exists_ne_zero_of_sum_ne_zero ht
  obtain ⟨s, hs, he⟩ := readBank_spread hc (right_ne_zero_of_mul hh)
  obtain ⟨r, hr, hp⟩ := feed_spread C₁ C₁ d hd
  refine ⟨s ∪ r, (card_union_le s r).trans (Nat.add_le_add hs hr), ?_⟩
  intro i hi
  obtain ⟨hi, hj⟩ := not_or.mp (mt mem_union.mpr hi)
  obtain ⟨w, hw, hw'⟩ := local_output hp (left_ne_zero_of_mul hh) i hj
  refine ⟨w, ?_, hw'.trans (congrArg (d i w) (he i hi).1)⟩
  intro j hj
  obtain ⟨ha, hb⟩ := not_or.mp (mt mem_union.mpr hj)
  exact (he j ha).2.symm.trans (hw j hb)

end

end

end

end FTQCLean.AharonovBenOr.PolynomialMachine
