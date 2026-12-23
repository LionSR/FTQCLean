/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Resources
import FTQCLean.FT.AharonovBenOr.Density.Universal.LocalUniversality
import Mathlib.Computability.PartrecCode

/-!
# The compiler as a primitive recursive program

Primitive recursion for the integer arithmetic, the tables and the search, and the synthesis program
on finite integer input for every projectively universal gate set.
-/

/-!
## Output in physical gate addresses

The fixed bit mask suppresses entries representing an identity.
Every retained index addresses one of the original generators.
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision

variable {d n j k a b c m : ℕ} {Γ : Type}

def clean (on : Fin m → Bool) (w : Word (Fin m)) : Word (Fin m) :=
  w.flatMap fun i => if on i then [i] else []

def emit (q : Data (Fin m) d) (on : Fin m → Bool) (p : Tape m d) :=
  clean on (machine q p)

theorem clean_length (on : Fin m → Bool) (w : Word (Fin m)) :
    (clean on w).length ≤ w.length := by
  induction w with
  | nil => simp [clean]
  | cons a w ih =>
    unfold clean at *
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    split <;> simp only [List.length_singleton, List.length_nil] <;> omega

end FTQCLean.AharonovBenOr.FinitePrecision

section

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision

noncomputable section

open scoped Matrix.Norms.L2Operator
open SolovayKitaev

variable {d n j k a b c m : ℕ} {Γ : Type}

local notation "N" => Fin d
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
local notation "SU" => Matrix.specialUnitaryGroup (Fin d) ℂ

/-!
## Finite dyadic names always exist and have bounded digits

Rounding is used to show representability. The finite machine
has no access to exact real or complex numbers.
-/

def Within (a : Digit) (r : ℕ) :=
  a.1.1 ≤ r ∧ a.1.2 ≤ r ∧ a.2.1 ≤ r ∧ a.2.2 ≤ r

def Small (X : Grid d) (r : ℕ) := ∀ i j, Within (X i j) r

def name (U : Mat) (k : ℕ) : Grid d := fun i j => digit ((2 : ℂ) ^ k * U i j)

theorem canonical (U : Mat) : Names (name U) U := by
  intro k i j
  exact (digit_error _).trans (by norm_num)

theorem entry_bound (U : SU) (i j : N) : ‖U.val i j‖ ≤ 1 := by
  let : Nonempty (Fin d) := ⟨i⟩
  exact (Matrix.norm_apply_le_l2_opNorm U.val i j).trans_eq
    (CStarRing.norm_of_mem_unitary (coe_mem_unitary U))

theorem canonical_small (U : SU) (k : ℕ) : Small (name U.val k) (2 ^ k) := by
  intro i j
  have h : ‖(2 : ℂ) ^ k * U.val i j‖ ≤ (↑(2 ^ k : ℕ) : ℝ) := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (by positivity) (entry_bound U i j)).trans_eq (by norm_num)
  obtain ⟨v, hv⟩ := digit_fits h
  rw [name, ← hv]
  exact ⟨Nat.le_of_lt_succ v.1.1.isLt, Nat.le_of_lt_succ v.1.2.isLt,
    Nat.le_of_lt_succ v.2.1.isLt, Nat.le_of_lt_succ v.2.2.isLt⟩

def input (g : Γ → Matrix.specialUnitaryGroup (Fin d) ℂ) : Input Γ d :=
  fun k a => name (g a).val k

theorem input_reads (g : Γ → Matrix.specialUnitaryGroup (Fin d) ℂ) : Reads (input g) g :=
  fun k i => canonical (g i).val k

/-!
## A finite contract for the compiler inputs
-/

section

variable {g : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ}
  {q : Data (Fin m) d} {U : Matrix.specialUnitaryGroup (Fin d) ℂ} {p : Tape m d}

structure Valid (q : Data (Fin m) d) (g : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ)
    (U : SU) (p : Tape m d) : Prop where
  gates : p.2.1.length = q.cutoff p.1 + 1
  target : p.2.2.length = q.cutoff p.1 + 1
  gate_name : ∀ i ≤ q.cutoff p.1, ∀ a, At i (Tape.x p i a) (g a).val
  target_name : ∀ i ≤ q.cutoff p.1, At i (Tape.y p i) U.val
  gate_size : ∀ i ≤ q.cutoff p.1, ∀ a, Small (Tape.x p i a) (2 ^ i)
  target_size : ∀ i ≤ q.cutoff p.1, Small (Tape.y p i) (2 ^ i)

def describe (q : Data (Fin m) d) (g : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ)
    (U : SU) (k : ℕ) := packet (input g) (name U.val) k (q.cutoff k)

theorem describe_valid (q : Data (Fin m) d)
    (g : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ) (U : SU) (k : ℕ) :
    Valid q g U (describe q g U k) := by
  constructor
  · exact List.length_ofFn
  · exact List.length_ofFn
  · intro i hi a
    change i ≤ q.cutoff k at hi
    rw [describe, packet_x _ _ _ hi]
    exact input_reads g i a
  · intro i hi
    change i ≤ q.cutoff k at hi
    rw [describe, packet_y _ _ _ hi]
    exact canonical _ _
  · intro i hi a
    change i ≤ q.cutoff k at hi
    rw [describe, packet_x _ _ _ hi]
    exact canonical_small _ _
  · intro i hi
    change i ≤ q.cutoff k at hi
    rw [describe, packet_y _ _ _ hi]
    exact canonical_small _ _

theorem Valid.extend (hp : Valid q g U p) :
    ∃ x y, Reads x g ∧ Names y U.val ∧
      (∀ i ≤ q.cutoff p.1, Tape.x p i = x i) ∧
      (∀ i ≤ q.cutoff p.1, Tape.y p i = y i) := by
  refine ⟨fun i => if i ≤ q.cutoff p.1 then Tape.x p i else input g i,
    fun i => if i ≤ q.cutoff p.1 then Tape.y p i else name U.val i, ?_, ?_, ?_, ?_⟩
  · intro i a
    dsimp only
    split
    · exact hp.gate_name _ (by assumption) a
    · exact input_reads g i a
  · intro i
    dsimp only
    split
    · exact hp.target_name _ (by assumption)
    · exact canonical _ _
  · exact fun i hi => (ite_eq_left hi).symm
  · exact fun i hi => (ite_eq_left hi).symm

end

end

end FTQCLean.AharonovBenOr.FinitePrecision

end

section

open Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision.Effective

noncomputable section

variable {d n j k a b c m : ℕ} {Γ α β δ : Type}
  [Primcodable α] [Primcodable β] [Primcodable δ] [Primcodable Γ]

open Primrec (fst snd nat_add nat_mul nat_div)

/-!
## Primitive recursive integer arithmetic for dyadic evaluation
-/

theorem pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.mp Nat.Primrec.pow

theorem signed_add : Primrec₂ ((· + ·) : Signed → Signed → Signed) := by
  apply Primrec₂.mk
  exact (nat_add.comp (fst.comp fst) (fst.comp snd)).pair
    (nat_add.comp (snd.comp fst) (snd.comp snd))

theorem signed_times : Primrec₂ Signed.times := by
  apply Primrec₂.mk
  exact (nat_add.comp (nat_mul.comp (fst.comp fst) (fst.comp snd))
    (nat_mul.comp (snd.comp fst) (snd.comp snd))).pair
    (nat_add.comp (nat_mul.comp (fst.comp fst) (snd.comp snd))
      (nat_mul.comp (snd.comp fst) (fst.comp snd)))

theorem signed_cut {p q : α → ℕ} {x : α → Signed} (hp : Primrec p) (hq : Primrec q)
    (hx : Primrec x) : Primrec fun a => Signed.cut (p a) (q a) (x a) :=
  (nat_div.comp (nat_mul.comp (fst.comp hx) hp) hq).pair
    (nat_div.comp (nat_mul.comp (snd.comp hx) hp) hq)

theorem signed_close (t : ℕ) : Primrec₂ (Signed.close t) := by
  apply Primrec₂.mk
  have u : Primrec fun p : Signed × Signed => p.1.1 + p.2.2 :=
    nat_add.comp (fst.comp fst) (snd.comp snd)
  have v : Primrec fun p : Signed × Signed => p.2.1 + p.1.2 :=
    nat_add.comp (fst.comp snd) (snd.comp fst)
  exact Primrec.and.comp (Primrec.nat_le.comp u (nat_add.comp v (Primrec.const t))).decide
    (Primrec.nat_le.comp v (nat_add.comp u (Primrec.const t))).decide

theorem digit_add : Primrec₂ ((· + ·) : Digit → Digit → Digit) := by
  apply Primrec₂.mk
  exact (signed_add.comp (fst.comp fst) (fst.comp snd)).pair
    (signed_add.comp (snd.comp fst) (snd.comp snd))

theorem digit_times : Primrec₂ Digit.times := by
  apply Primrec₂.mk
  have swap : Primrec (@Prod.swap ℕ ℕ) := snd.pair fst
  exact (signed_add.comp (signed_times.comp (fst.comp fst) (fst.comp snd))
    (swap.comp (signed_times.comp (snd.comp fst) (snd.comp snd)))).pair
    (signed_add.comp (signed_times.comp (fst.comp fst) (snd.comp snd))
      (signed_times.comp (snd.comp fst) (fst.comp snd)))

theorem digit_cut {p q : α → ℕ} {x : α → Digit} (hp : Primrec p) (hq : Primrec q)
    (hx : Primrec x) : Primrec fun a => Digit.cut (p a) (q a) (x a) :=
  (signed_cut hp hq (fst.comp hx)).pair (signed_cut hp hq (snd.comp hx))

theorem digit_close (t : ℕ) : Primrec₂ (Digit.close t) := by
  apply Primrec₂.mk
  exact Primrec.and.comp ((signed_close t).comp (fst.comp fst) (fst.comp snd))
    ((signed_close t).comp (snd.comp fst) (snd.comp snd))

/-!
## Computability of the finite matrix operations
-/

theorem array {f : α → Fin n → β} (h : ∀ i, Primrec fun a => f a i) : Primrec f :=
  Primrec.fin_curry.mpr
    (Primrec₂.swap ((Primrec.fin_curry₁ (f := fun i a => f a i)).mpr h))

theorem entry {f : α → Grid d} (hf : Primrec f) (i j : Fin d) :
    Primrec fun a => f a i j :=
  Primrec.fin_app.comp (Primrec.fin_app.comp hf (Primrec.const i)) (Primrec.const j)

theorem grid_add : Primrec₂ ((· + ·) : Grid d → Grid d → Grid d) := by
  apply Primrec₂.mk
  exact array fun i => array fun j => digit_add.comp (entry fst i j) (entry snd i j)

theorem grid_diag (d : ℕ) : Primrec (Grid.diag d) := by
  refine array fun i => array fun j => ?_
  by_cases hij : i = j
  · simp only [Grid.diag, ite_eq_left hij]
    exact (Primrec.id.pair (Primrec.const 0)).pair (Primrec.const (0, 0))
  · simp only [Grid.diag, ite_eq_right hij]
    exact Primrec.const _

theorem digit_sum {f : α → Fin n → Digit} (h : ∀ i, Primrec fun a => f a i)
    (s : Finset (Fin n)) : Primrec fun a => ∑ i ∈ s, f a i := by
  induction s using Finset.induction with
  | empty => simpa using (Primrec.const (α := α) (0 : Digit))
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using digit_add.comp (h i) ih

theorem finite_all {p : α → Fin n → Prop} (h : ∀ i, PrimrecPred fun a => p a i) :
    PrimrecPred fun a => ∀ i, p a i := by
  suffices ∀ s : Finset (Fin n), PrimrecPred fun a => ∀ i ∈ s, p a i by
    simpa using this univ
  intro s
  induction s using Finset.induction with
  | empty =>
    apply (Primrec.eq.comp (Primrec.const true) (Primrec.const true)).of_eq
    simp
  | insert i s hi ih =>
    apply ((h i).and ih).of_eq
    simp

theorem grid_times : Primrec₂ (@Grid.times d) := by
  apply Primrec₂.mk
  exact array fun i => array fun j => digit_sum
    (fun r => digit_times.comp (entry fst i r) (entry snd r j)) univ

theorem grid_cut {p q : α → ℕ} {x : α → Grid d} (hp : Primrec p) (hq : Primrec q)
    (hx : Primrec x) : Primrec fun a => Grid.cut (p a) (q a) (x a) :=
  array fun i => array fun j => digit_cut hp hq (entry hx i j)

theorem grid_close (t : ℕ) : Primrec₂ (@Grid.close d t) := by
  apply Primrec₂.mk
  unfold Grid.close
  apply PrimrecPred.decide
  refine finite_all fun i => finite_all fun j => ?_
  exact Primrec.eq.comp ((digit_close t).comp (entry fst i j) (entry snd i j))
    (Primrec.const true)

/-!
## Effective access to descriptions, products and comparisons
-/

def Encoded (x : α → Input Γ d) : Prop :=
  Primrec fun p : α × ℕ × Γ => x p.1 p.2.1 p.2.2

theorem Encoded.read {x : α → Input Γ d} (hx : Encoded x)
    {f : β → α} {n : β → ℕ} {i : β → Γ} (hf : Primrec f) (hn : Primrec n)
    (hi : Primrec i) : Primrec fun a => x (f a) (n a) (i a) :=
  Primrec.comp hx (hf.pair (hn.pair hi))

theorem Encoded.pull {x : α → Input Γ d} (hx : Encoded x)
    {f : β → α} (hf : Primrec f) : Encoded fun a => x (f a) :=
  hx.read (hf.comp fst) (fst.comp snd) (snd.comp snd)

theorem product_rec {g : α → Γ → Grid d} (hg : Primrec₂ g)
    {w : α → Word Γ} (hw : Primrec w) : Primrec fun a => product (g a) (w a) := by
  let h (a : α) (p : Γ × Grid d) := Grid.times (g a p.1) p.2
  have hh : Primrec₂ h := by
    apply Primrec₂.mk
    exact grid_times.comp (hg.comp fst (fst.comp snd)) (snd.comp snd)
  apply (hw.list_foldr (Primrec.const (Grid.diag d 1)) hh).of_eq
  intro a
  induction w a with
  | nil => rfl
  | cons i l ih => simp only [List.foldr_cons, h, product, ih]

theorem evaluate_rec {x : α → Input Γ d} (hx : Encoded x) (b : ℕ)
    {k : α → ℕ} {w : α → Word Γ} (hk : Primrec k) (hw : Primrec w) :
    Primrec fun a => evaluate (x a) b (k a) (w a) := by
  have hl := Primrec.list_length.comp hw
  have hs : Primrec fun a => bits b (k a) (w a).length :=
    nat_add.comp (nat_add.comp hk (Primrec.const b)) hl
  have hg : Primrec₂ fun a i => x a (bits b (k a) (w a).length) i := by
    apply Primrec₂.mk
    exact hx.read fst (hs.comp fst) snd
  exact grid_cut (pow.comp (Primrec.const 2) hk)
    (pow.comp (Primrec.const 2) (nat_mul.comp hs hl)) (product_rec hg hw)

/-!
## Effective generation of the candidate tables
-/

section

theorem cross_rec {f : Word Γ → Word Γ → Word Γ} (hf : Primrec₂ f) :
    Primrec₂ (cross f) := by
  apply Primrec₂.mk
  have h : Primrec₂ fun (p : Table Γ × Table Γ) u => p.2.map (f u) := by
    apply Primrec₂.mk
    refine Primrec.list_map (snd.comp fst) ?_
    apply Primrec₂.mk
    exact hf.comp (snd.comp fst) snd
  exact Primrec.list_flatMap fst h

theorem chain_rec : Primrec₂ (@chain Γ) :=
  cross_rec Primrec.list_append

theorem powers_rec (n : ℕ) : Primrec (fun t : Table Γ => powers t n) := by
  induction n with
  | zero => exact Primrec.const _
  | succ _ ih => exact chain_rec.comp Primrec.id ih

theorem lookup_rec : Primrec₂ (@lookup Γ) := by
  apply Primrec₂.mk
  exact Primrec.option_getD.comp (Primrec.list_getElem?.comp fst snd) (Primrec.const [])

theorem cascade_rec {s : α → List (Table Γ)} {j : α → ℕ} (hs : Primrec s)
    (hj : Primrec j) (n : ℕ) :
    Primrec fun a => cascade (lookup (s a)) (j a) n := by
  induction n with
  | zero => exact Primrec.const _
  | succ n ih =>
    exact chain_rec.comp (lookup_rec.comp hs (nat_add.comp hj (Primrec.const n))) ih

variable [Finite Γ]

theorem invert_rec (rev : Γ → Γ) : Primrec (invert rev) := by
  refine Primrec.list_map Primrec.list_reverse ?_
  apply Primrec₂.mk
  exact (Primrec.dom_finite rev).comp snd

theorem loop_rec (rev : Γ → Γ) : Primrec₂ (loopWord rev) := by
  apply Primrec₂.mk
  exact Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp fst snd)
    ((invert_rec rev).comp fst)) ((invert_rec rev).comp snd)

theorem loops_rec (rev : Γ → Γ) (m : ℕ) : Primrec (loops rev m) :=
  (powers_rec m).comp ((cross_rec (loop_rec rev)).comp Primrec.id Primrec.id)

theorem trials_rec (q : Data Γ d) : Primrec₂ q.trials := by
  apply Primrec₂.mk
  exact (loops_rec q.rev (d - 1)).comp (cascade_rec snd
    (nat_div.comp fst (Primrec.const 2)) (3 * q.b))

end

/-!
## Effective approximate tests and retention of one word per key
-/

section

theorem pick_rec {f : α → Word Γ → Bool} (hf : Primrec₂ f)
    {l : α → Table Γ} (hl : Primrec l) : Primrec fun a => pick (f a) (l a) := by
  let h (a : α) (p : Word Γ × Word Γ) := if f a p.1 then p.1 else p.2
  have hh : Primrec₂ h := by
    apply Primrec₂.mk
    exact Primrec.ite (Primrec.eq.comp (hf.comp fst (fst.comp snd)) (Primrec.const true))
      (fst.comp snd) (snd.comp snd)
  apply (hl.list_foldr (Primrec.const []) hh).of_eq
  intro a
  induction l a with
  | nil => rfl
  | cons i l ih => simp only [List.foldr_cons, h, pick, ih]

variable {x : α → Input Γ d} (q : Data Γ d)

theorem select_rec (hx : Encoded x) (b : ℕ) {k : α → ℕ} {Y : α → Grid d}
    {l : α → Table Γ} (hk : Primrec k) (hY : Primrec Y) (hl : Primrec l) :
    Primrec fun a => select (x a) b (k a) (Y a) (l a) := by
  unfold select
  refine pick_rec ?_ hl
  apply Primrec₂.mk
  exact (grid_close 7).comp (evaluate_rec (hx.pull fst) b (hk.comp fst) snd)
    (hY.comp fst)

theorem retain_rec (hx : Encoded x) {n : α → ℕ} {l : α → Table Γ}
    (hn : Primrec n) (hl : Primrec l) :
    Primrec fun a => q.retain (x a) (n a) (l a) := by
  unfold Data.retain
  have hk := nat_add.comp hn (Primrec.const (2 * q.b))
  refine Primrec.list_map (Primrec.const q.keys) ?_
  apply Primrec₂.mk
  exact select_rec (hx.pull fst) q.b (hk.comp fst)
    (grid_add.comp snd ((grid_diag d).comp (pow.comp (Primrec.const 2) (hk.comp fst))))
    (hl.comp fst)

theorem next_rec [Finite Γ] (hx : Encoded x) {n : α → ℕ} {s : α → List (Table Γ)}
    (hn : Primrec n) (hs : Primrec s) :
    Primrec fun a => q.next (x a) (n a) (s a) :=
  Primrec.ite (Primrec.nat_lt.comp hn (Primrec.const (12 * q.b))) (Primrec.const q.base)
    (retain_rec q hx hn ((trials_rec q).comp hn hs))

end

/-!
## Primitive recursion for the full search program
-/

section

variable [Finite Γ] (q : Data Γ d)
  {x : α → Input Γ d} {y : α → ℕ → Grid d} {k : α → ℕ}

theorem tables_rec (hx : Encoded x) (hk : Primrec k) :
    Primrec fun a => q.tables (x a) (k a) := by
  let h (a : α) (p : ℕ × List (Table Γ)) := p.2 ++ [q.next (x a) p.1 p.2]
  have hh : Primrec₂ h := by
    apply Primrec₂.mk
    exact Primrec.list_append.comp (snd.comp snd) (Primrec.list_cons.comp
      (next_rec q (hx.pull fst) (fst.comp snd) (snd.comp snd)) (Primrec.const []))
  apply (Primrec.nat_rec' hk (Primrec.const []) hh).of_eq
  intro a
  induction k a with
  | zero => rfl
  | succ n ih =>
    simp only [h, Data.tables, ih]

theorem advance_rec (hx : Encoded x) (hy : Primrec₂ y)
    {w : α → Word Γ} (hk : Primrec k) (hw : Primrec w) :
    Primrec fun a => q.advance (x a) (y a) (k a) (w a) := by
  have hn := nat_add.comp hk (Primrec.const q.b)
  have ht := next_rec q hx hk (tables_rec q hx hk)
  unfold Data.advance
  refine select_rec hx q.b hn (hy.comp Primrec.id hn) (Primrec.list_map ht ?_)
  apply Primrec₂.mk
  exact Primrec.list_append.comp snd (hw.comp fst)

theorem compile_rec (hx : Encoded x) (hy : Primrec₂ y) (hk : Primrec k) :
    Primrec fun a => q.compile (x a) (y a) (k a) := by
  let h (a : α) (p : ℕ × Word Γ) := q.advance (x a) (y a) (p.1 + 1) p.2
  have hh : Primrec₂ h := by
    apply Primrec₂.mk
    apply advance_rec q (hx.pull fst) _ (nat_add.comp (fst.comp snd) (Primrec.const 1))
      (snd.comp snd)
    apply Primrec₂.mk
    exact hy.comp (fst.comp fst) snd
  have hz := advance_rec q hx hy (Primrec.const 0) (Primrec.const [])
  apply (Primrec.nat_rec' hk hz hh).of_eq
  intro a
  induction k a with
  | zero => rfl
  | succ n ih =>
    simp only [h, Data.compile, ih]

end

/-!
## Primitive recursive synthesis on finite data

The totality statement holds for every finite tape. Accuracy
is a separate property of a well formed input.
-/

theorem tape_encoded : Encoded (@Tape.x m d) :=
  Primrec.fin_app.comp (Primrec.option_getD.comp (Primrec.list_getElem?.comp
    (fst.comp (snd.comp fst)) (fst.comp snd)) (Primrec.const 0)) (snd.comp snd)

theorem tape_target : Primrec₂ (@Tape.y m d) := by
  apply Primrec₂.mk
  exact Primrec.option_getD.comp (Primrec.list_getElem?.comp
    (snd.comp (snd.comp fst)) snd) (Primrec.const 0)

theorem machine_primrec (q : Data (Fin m) d) : Primrec (machine q) :=
  compile_rec q tape_encoded tape_target fst

theorem machine_computable (q : Data (Fin m) d) : Computable (machine q) :=
  (machine_primrec q).to_comp

end

end FTQCLean.AharonovBenOr.FinitePrecision.Effective

end

section

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision

noncomputable section

/-!
## Solovay–Kitaev on finite integer input

The stored program is fixed before any requested precision or
target is given. The error guarantee holds for all valid tapes,
including noncanonical encodings of their signed coordinates.
-/

section

open scoped Matrix.Norms.L2Operator
open SolovayKitaev

variable {d n j k a b c m : ℕ} {Γ : Type}

local notation "N" => Fin d
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
local notation "SU" => Matrix.specialUnitaryGroup (Fin d) ℂ

variable {g : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ}
  {q : Data (Fin m) d} {U : Matrix.specialUnitaryGroup (Fin d) ℂ} {p : Tape m d}

theorem Ready.machine_error (hq : Ready q g) (hp : Valid q g U p) :
    ‖(run g (machine q p)).val - U.val‖ < radius p.1 := by
  obtain ⟨x, y, hx, hy, h₁, h₂⟩ := hp.extend
  rw [machine, Data.compile_agree hq.offset.pos h₁ h₂ le_rfl]
  exact hq.strict hx hy _

theorem Ready.machine_length (hq : Ready q g) (p : Tape m d) :
    (machine q p).length ≤ q.baseline * (p.1 + 1) ^ (3 * q.fan + 1) := by
  rw [← Data.size_eq]
  exact Data.short_output hq.offset.pos _ _ _

theorem finite_synthesis (hr : IsInvClosed (Set.range g))
    (hd : Dense (Subgroup.closure (Set.range g) : Set SU)) :
    ∃ q : Data (Fin m) d, Primrec (machine q) ∧
      (∀ (U : SU) (k : ℕ), ∃ p : Tape m d, p.1 = k ∧ Valid q g U p) ∧
      (∀ (U : SU) p, Valid q g U p → ‖(run g (machine q p)).val - U.val‖ < radius p.1) ∧
      ∀ p, (machine q p).length ≤ q.baseline * (p.1 + 1) ^ (3 * q.fan + 1) := by
  obtain ⟨q, hq⟩ := ready_of_dense hr hd
  exact ⟨q, Effective.machine_primrec _, fun U k => ⟨describe q g U k, rfl, describe_valid q g U k⟩,
    fun _ _ hp => hq.machine_error hp, hq.machine_length⟩

end

section

variable {E : Type} [Fintype E] [DecidableEq E] {m d k : ℕ}

local notation "Mat" => Matrix E E ℂ
local notation "Un" => Matrix.unitaryGroup E ℂ
local notation "SU" => Matrix.specialUnitaryGroup (Fin d) ℂ
local notation "FMat" => Matrix (Fin d) (Fin d) ℂ

open scoped Matrix.Norms.L2Operator
open SolovayKitaev PolynomialDensity

variable {S : Set (Matrix.unitaryGroup E ℂ)} {e : Fin d ≃ E}
    {g : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ} {q : Data (Fin m) d}
    {A : Fin m → Matrix.unitaryGroup E ℂ} {on : Fin m → Bool}

/-!
## A finite address book for a projectively universal gate set
-/

theorem emit_primrec (q : Data (Fin m) d) (on : Fin m → Bool) : Primrec (emit q on) := by
  unfold emit clean
  refine Primrec.list_flatMap (Effective.machine_primrec q) ?_
  apply Primrec₂.mk
  exact (Primrec.dom_finite (fun i => if on i then [i] else [])).comp Primrec.snd

structure Addresses (S : Set Un) (e : Fin d ≃ E) (g : Fin m → SU) (A : Fin m → Un)
    (on : Fin m → Bool) : Prop where
  active : ∀ i, on i = true → A i ∈ S
  idle : ∀ i, on i = false → A i = 1
  letter : ∀ i, ∃ z : ℂ, ‖z‖ = 1 ∧ (g i).val = z • (relabel e (A i)).val

theorem address_exists (h : Set.range g ⊆ lifts (relabel e '' S)) :
    ∃ A on, Addresses S e g A on := by
  have aux (i : Fin m) :
      ∃ (u : Un) (b : Bool), (b = true → u ∈ S) ∧ (b = false → u = 1) ∧
        ∃ z : ℂ, ‖z‖ = 1 ∧ (g i).val = z • (relabel e u).val := by
    obtain ⟨v, hv, z, hz, he⟩ := h ⟨i, rfl⟩
    rcases hv with rfl | ⟨u, hu, rfl⟩
    · exact ⟨1, false, by simp, by simp, z, hz, by rw [map_one]; exact he⟩
    · exact ⟨u, true, fun _ => hu, by simp, z, hz, he⟩
  choose A on h₁ h₂ h₃ using aux
  exact ⟨A, on, h₁, h₂, h₃⟩

theorem install [Nonempty E] (hs : Universal S) (e : Fin d ≃ E) :
    ∃ (m : ℕ) (q : Data (Fin m) d) (g : Fin m → SU)
      (A : Fin m → Un) (on : Fin m → Bool),
      Ready q g ∧ Addresses S e g A on := by
  let : Nonempty (Fin d) := Nonempty.map e.symm inferInstance
  have h := hs.relabeling e
  obtain ⟨m, g, q, hg, hq⟩ := finite_ready h.lift_inverse h.lift_dense
  obtain ⟨A, on, ha⟩ := address_exists hg
  exact ⟨m, q, g, A, on, hq, ha⟩

/-!
## Interpretation of the emitted gate addresses
-/

theorem Addresses.mem (ha : Addresses S e g A on) (w : Word (Fin m)) :
    ∀ u ∈ (clean on w).map A, u ∈ S := by
  intro u hu
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu
  obtain ⟨j, _, hij⟩ := List.mem_flatMap.mp hi
  split at hij
  next h =>
    obtain rfl := List.mem_singleton.mp hij
    exact ha.active _ h
  · exact False.elim (List.not_mem_nil hij)

theorem Addresses.identity_product (ha : Addresses S e g A on) (w : Word (Fin m)) :
    ((clean on w).map A).prod = (w.map A).prod := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    unfold clean at *
    cases h : on i with
    | false => simp [h, ha.idle i h, ih]
    | true => simp [h, ih]

theorem Addresses.phase (ha : Addresses S e g A on) (w : Word (Fin m)) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      (run g w).val = z • (relabel e ((clean on w).map A).prod).val := by
  rw [ha.identity_product]
  induction w with
  | nil => exact ⟨1, norm_one, by simp [run]⟩
  | cons i w ih =>
    obtain ⟨z, hz, he⟩ := ih
    obtain ⟨v, hv, hf⟩ := ha.letter i
    refine ⟨v * z, by rw [norm_mul, hv, hz, one_mul], ?_⟩
    change (g i).val * (run g w).val = _
    rw [List.map_cons, List.prod_cons, map_mul, Submonoid.coe_mul, hf, he,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]

theorem relabel_norm (e : Fin d ≃ E) (U V : Un) (z : ℂ) :
    ‖z • (relabel e U).val - (relabel e V).val‖ = ‖z • U.val - V.val‖ := by
  rw [relabel_apply, relabel_apply]
  exact StarAlgEquiv.norm_map (Matrix.reindexStarAlgEquiv ℂ ℂ e.symm) (z • U.val - V.val)

/-!
## Projective synthesis on finite integer descriptions

A target is represented by the entries of any determinant-one
representative. Addresses are fixed for the entire gate family.
-/

def ValidFor (q : Data (Fin m) d) (e : Fin d ≃ E) (g : Fin m → SU)
    (V : Un) (p : Tape m d) :=
  ∃ (U : SU) (μ : ℂ), ‖μ‖ = 1 ∧ μ • U.val = (relabel e V).val ∧ Valid q g U p

theorem valid_for [Nonempty E] (q : Data (Fin m) d) (e : Fin d ≃ E)
    (g : Fin m → SU) (V : Un) (k : ℕ) : ∃ p : Tape m d, p.1 = k ∧ ValidFor q e g V p := by
  let : Nonempty (Fin d) := Nonempty.map e.symm inferInstance
  obtain ⟨μ, hμ, hV⟩ := exists_phase_mem_specialUnitaryGroup (relabel e V)
  let U : Matrix.specialUnitaryGroup (Fin d) ℂ := ⟨_, hV⟩
  have hm : μ ≠ 0 := fun h => by simp [h] at hμ
  refine ⟨describe q g U k, rfl, U, μ, hμ, ?_, describe_valid _ _ _ _⟩
  exact smul_inv_smul₀ hm _

theorem emit_length (hq : Ready q g) (A : Fin m → Un) (on : Fin m → Bool) (p : Tape m d) :
    ((emit q on p).map A).length ≤ q.baseline * (p.1 + 1) ^ (3 * q.fan + 1) := by
  rw [List.length_map]
  exact (clean_length _ _).trans (hq.machine_length p)

theorem Addresses.correct (ha : Addresses S e g A on) (hq : Ready q g) {V : Un}
    {p : Tape m d} (hp : ValidFor q e g V p) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      ‖z • ((emit q on p).map A).prod.val - V.val‖ < radius p.1 := by
  obtain ⟨U, μ, hμ, hU, hp⟩ := hp
  obtain ⟨z, hz, he⟩ := ha.phase (machine q p)
  refine ⟨μ * z, by rw [norm_mul, hμ, hz, one_mul], ?_⟩
  rw [← relabel_norm e, ← hU, ← smul_smul, emit, ← he, ← smul_sub,
    norm_smul, hμ, one_mul]
  exact hq.machine_error hp

/-!
## A fixed synthesis program for every projectively universal family

The program returns a list of finite addresses. The family
may be infinite, since the finite seed restricts its vocabulary.
-/

theorem projective_synthesis [Nonempty E] (hs : Universal S) (e : Fin d ≃ E) :
    ∃ (m : ℕ) (q : Data (Fin m) d) (g : Fin m → SU)
      (A : Fin m → Un) (on : Fin m → Bool),
      Ready q g ∧ Addresses S e g A on ∧ Primrec (emit q on) ∧
      (∀ (V : Un) (k : ℕ), ∃ p : Tape m d, p.1 = k ∧ ValidFor q e g V p) ∧
      (∀ p, ∀ u ∈ (emit q on p).map A, u ∈ S) ∧
      (∀ p, ((emit q on p).map A).length ≤ q.baseline * (p.1 + 1) ^ (3 * q.fan + 1)) ∧
      ∀ (V : Un) p, ValidFor q e g V p →
        ∃ z : ℂ, ‖z‖ = 1 ∧ ‖z • ((emit q on p).map A).prod.val - V.val‖ < radius p.1 := by
  obtain ⟨m, q, g, A, on, hq, ha⟩ := install hs e
  exact ⟨m, q, g, A, on, hq, ha, emit_primrec q on, valid_for q e g,
    fun p => ha.mem (machine q p), emit_length hq A on, fun _ _ hp => ha.correct hq hp⟩

end

end

end FTQCLean.AharonovBenOr.FinitePrecision

end
