/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.WordSearch

/-!
# Accuracy and size of the tables of the compiler

The recurrence for the tables of candidate words, polynomial bounds on their size and on the number
of queried bits, and the accuracy of the resulting algorithm.
-/

/-!
## Indexing the previously computed tables

A call to the recursive step reads only entries that the
forward iteration already stored.
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision

variable {d n j k a b c m : ℕ} {Γ : Type}

namespace Data

theorem table_append (q : Data Γ d) (x : Input Γ d) (n : ℕ) :
    q.tables x (n + 1) = q.tables x n ++ [q.table x n] := by
  rw [tables]
  rfl

theorem tables_length (q : Data Γ d) (x : Input Γ d) (n : ℕ) :
    (q.tables x n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [table_append, List.length_append, ih, List.length_singleton]

theorem lookup_tables (q : Data Γ d) (x : Input Γ d) (hi : j < n) :
    lookup (q.tables x n) j = q.table x j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [table_append]
    have hl := q.tables_length x n
    by_cases hj : j < n
    · unfold lookup
      rw [List.getElem?_append_left (by omega)]
      exact ih hj
    have he : j = n := by omega
    subst j
    unfold lookup
    rw [List.getElem?_append_right (by omega), hl, Nat.sub_self]
    rfl

end Data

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
## Lengths and numbers of enumerated words

The bounds are independent of the success of any comparison.
They apply even to malformed input names.
-/

def Short (l : Table Γ) (L : ℕ) := ∀ w ∈ l, w.length ≤ L

theorem Short.mono {l : Table Γ} (h : Short l a) (hle : a ≤ b) :
    Short l b := fun w hw => (h w hw).trans hle

theorem Short.selection {l : Table Γ} (h : Short l a)
    (x : Input Γ d) (b k : ℕ) (Y : Grid d) : (select x b k Y l).length ≤ a := by
  rcases pick_mem (fun w => Grid.close 7 (evaluate x b k w) Y) l with hm | he
  · exact h _ hm
  rw [select, he]
  exact Nat.zero_le _

theorem cross_length (f : Word Γ → Word Γ → Word Γ) (l r : Table Γ) :
    (cross f l r).length = l.length * r.length := by
  unfold cross
  induction l with
  | nil => simp
  | cons u l ih => rw [List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons, ih, Nat.add_mul, one_mul, add_comm]

theorem Short.chain {l r : Table Γ} (h : Short l a) (g : Short r b) :
    Short (chain l r) (a + b) := by
  intro w hw
  obtain ⟨u, hu, huv⟩ := List.mem_flatMap.mp hw
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp huv
  rw [List.length_append]
  exact Nat.add_le_add (h u hu) (g v hv)

theorem powers_length (l : Table Γ) (m : ℕ) :
    (powers l m).length = l.length ^ m := by
  induction m with
  | zero => simp [powers]
  | succ m ih => rw [powers, chain, cross_length, ih, pow_succ']

theorem Short.powers_bound {l : Table Γ} (h : Short l a) (m : ℕ) :
    Short (powers l m) (m * a) := by
  induction m with
  | zero => simp [powers, Short]
  | succ m ih => rw [powers, Nat.succ_mul, Nat.add_comm]; exact h.chain ih

/-!
## Commutator tables have fixed cardinal bounds

The number of operands and the number of refinement levels
per commutator are constants once the gate family is chosen.
-/

theorem loops_length (rev : Γ → Γ) (m : ℕ) (l : Table Γ) :
    (loops rev m l).length = (l.length * l.length) ^ m := by
  rw [loops, powers_length, cross_length]

theorem Short.loops {l : Table Γ} (h : Short l a) (rev : Γ → Γ) (m : ℕ) :
    Short (loops rev m l) (m * (4 * a)) := by
  apply Short.powers_bound
  intro w hw
  obtain ⟨u, hu, huv⟩ := List.mem_flatMap.mp hw
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp huv
  have ha := h u hu
  have hb := h v hv
  simp only [loopWord, List.length_append, invert, List.length_map, List.length_reverse]
  omega

theorem cascade_length {t : ℕ → Table Γ} (h : ∀ i, j ≤ i → i < j + a → (t i).length ≤ k) :
    (cascade t j a).length ≤ k ^ a := by
  induction a with
  | zero => simp [cascade]
  | succ a ih =>
    rw [cascade, chain, cross_length, pow_succ']
    exact Nat.mul_le_mul (h (j + a) (by omega) (by omega)) (ih fun i hj hi => h i hj (by omega))

theorem short_cascade {t : ℕ → Table Γ} (h : ∀ i, j ≤ i → i < j + a → Short (t i) k) :
    Short (cascade t j a) (a * k) := by
  induction a with
  | zero => simp [cascade, Short]
  | succ a ih =>
    rw [cascade, Nat.succ_mul, Nat.add_comm (a * k)]
    exact (h (j + a) (by omega) (by omega)).chain (ih fun i hj hi => h i hj (by omega))

namespace Data

variable (q : Data Γ d) (x : Input Γ d)

def count := max q.base.length q.keys.length

def trialsCount := (q.count ^ (3 * q.b) * q.count ^ (3 * q.b)) ^ (d - 1)

theorem table_count (n : ℕ) : (q.table x n).length ≤ q.count := by
  rw [table, next]
  split
  · exact le_max_left _ _
  rw [retain, List.length_map]
  exact le_max_right _ _

theorem trials_count (hn : 12 * q.b ≤ n) :
    (q.trials n (q.tables x n)).length ≤ q.trialsCount := by
  rw [trials, loops_length, trialsCount]
  have h : (cascade (lookup (q.tables x n)) (n / 2) (3 * q.b)).length ≤ q.count ^ (3 * q.b) := by
    apply cascade_length
    intro i _ hi
    rw [lookup_tables _ _ (by omega : i < n)]
    exact table_count _ _ _
  exact Nat.pow_le_pow_left (Nat.mul_le_mul h h) _

end Data

/-!
## An integer polynomial solving the table recurrence

At or above the cutoff every lower argument plus one is at
most three quarters of the current argument plus one. A fixed
power absorbs the full branching factor.
-/

theorem absorbs (c i n : ℕ) (h : 4 * i ≤ 3 * n) :
    c * i ^ (3 * c) ≤ n ^ (3 * c) := by
  have he : c ≤ 2 ^ c := Nat.lt_two_pow_self.le
  have hp : 3 ^ (3 * c) * c ≤ 4 ^ (3 * c) := by
    rw [pow_mul, pow_mul]
    refine (Nat.mul_le_mul_left _ he).trans ?_
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ (3 * c))
  rw [← mul_assoc, ← mul_pow]
  refine (Nat.mul_le_mul_right _ hp).trans ?_
  rw [← mul_pow]
  exact Nat.pow_le_pow_left h _

namespace Data

variable (q : Data Γ d)

def fan := (d - 1) * (4 * (3 * q.b))

def baseline := q.base.flatten.length + 1

def limit (n : ℕ) := q.baseline * (n + 1) ^ (3 * q.fan)

theorem limit_mono : Monotone q.limit := by
  intro m n h
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ h) _)

theorem child_limit (h : 4 * (j + 1) ≤ 3 * (n + 1)) :
    (d - 1) * (4 * (3 * q.b * q.limit j)) ≤ q.limit n := by
  have he := Nat.mul_le_mul_left q.baseline (absorbs q.fan _ _ h)
  unfold limit
  refine le_trans (le_of_eq ?_) he
  unfold fan
  ring

theorem short_base (n : ℕ) : Short q.base (q.limit n) := by
  intro w hw
  have ha : w.length ≤ q.base.flatten.length := by
    obtain ⟨l, r, hr⟩ := List.append_of_mem hw
    rw [hr, List.flatten_append, List.flatten_cons, List.length_append, List.length_append]
    omega
  have hz := q.limit_mono (Nat.zero_le n)
  apply le_trans _ hz
  rw [limit, zero_add, one_pow, mul_one, baseline]
  exact ha.trans (Nat.le_succ _)

end Data

/-!
## The table contents fit the polynomial bound

The proof covers every candidate and the fallback empty word.
It requires only a positive offset, including on inputs that
fail the matrix precision contract.
-/

namespace Data

variable {q : Data Γ d} {x : Input Γ d}

theorem short_trials (hb : 1 ≤ q.b) (hn : 12 * q.b ≤ n)
    (ih : ∀ j < n, Short (q.table x j) (q.limit j)) :
    Short (q.trials n (q.tables x n)) (q.limit n) := by
  let r := n / 2 + 3 * q.b - 1
  have h : Short (cascade (lookup (q.tables x n)) (n / 2) (3 * q.b))
      (3 * q.b * q.limit r) := by
    apply short_cascade
    intro i _ hi
    have hi' : i < n := by omega
    rw [lookup_tables _ _ hi']
    exact (ih i hi').mono (q.limit_mono (by unfold r; omega))
  exact (h.loops q.rev (d - 1)).mono (q.child_limit (by unfold r; omega))

theorem short_table (hb : 1 ≤ q.b) (x : Input Γ d) (n : ℕ) :
    Short (q.table x n) (q.limit n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [table, next]
    split
    · exact q.short_base n
    next hn =>
      have hp := short_trials hb (by omega : 12 * q.b ≤ n) ih
      intro w hw
      obtain ⟨offset, _, rfl⟩ := List.mem_map.mp hw
      exact hp.selection _ _ _ _

theorem every_trial (hb : 1 ≤ q.b) (x : Input Γ d) (hn : 12 * q.b ≤ n) :
    Short (q.trials n (q.tables x n)) (q.limit n) :=
  short_trials hb hn fun i _ => short_table hb x i

theorem short_advance (hb : 1 ≤ q.b) (x : Input Γ d) (y : ℕ → Grid d)
    (n : ℕ) (w : Word Γ) :
    (q.advance x y n w).length ≤ q.limit n + w.length := by
  have hs : Short ((q.table x n).map (· ++ w)) (q.limit n + w.length) := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    rw [List.length_append]
    exact Nat.add_le_add_right (short_table hb x n u hu) _
  exact hs.selection _ _ _ _

end Data

/-!
## Signed coordinates for the finite list of offsets

Truncating the real part and imaginary part toward zero
requires two naturals per coordinate. The bounds concern
these numerators and are independent of the scale index.
-/

def round (x : ℝ) : Signed := (⌊x⌋₊, ⌊-x⌋₊)

theorem round_error (x : ℝ) : |Signed.value (round x) - x| ≤ 1 := by
  rw [Signed.value, round]
  rw [abs_le]
  rcases le_total 0 x with h | h
  · simp only [Nat.floor_of_nonpos (neg_nonpos.mpr h), Nat.cast_zero, sub_zero]
    constructor <;> linarith [Nat.floor_le h, Nat.lt_floor_add_one x]
  simp only [Nat.floor_of_nonpos h, Nat.cast_zero, zero_sub]
  constructor <;> linarith [Nat.floor_le (neg_nonneg.mpr h), Nat.lt_floor_add_one (-x)]

def digit (z : ℂ) : Digit := (round z.re, round z.im)

theorem digit_error (z : ℂ) : ‖Digit.value (digit z) - z‖ ≤ 2 :=
  (Complex.norm_le_abs_re_add_abs_im _).trans
    ((add_le_add (round_error z.re) (round_error z.im)).trans_eq one_add_one_eq_two)

abbrev Span (m : ℕ) := Fin (m + 1) × Fin (m + 1)

def signedPair (v : Span m) : Signed := (v.1.val, v.2.val)

theorem round_fits {x : ℝ} (hx : |x| ≤ m) :
    ∃ v : Span m, signedPair v = round x := by
  have h₁ : ⌊x⌋₊ ≤ m := Nat.floor_le_of_le ((le_abs_self _).trans hx)
  have h₂ : ⌊-x⌋₊ ≤ m := Nat.floor_le_of_le ((neg_le_abs _).trans hx)
  exact ⟨(⟨_, Nat.lt_succ_of_le h₁⟩, ⟨_, Nat.lt_succ_of_le h₂⟩), rfl⟩

theorem digit_fits {z : ℂ} (hz : ‖z‖ ≤ m) :
    ∃ w : Span m × Span m, (signedPair w.1, signedPair w.2) = digit z := by
  obtain ⟨u, hu⟩ := round_fits ((Complex.abs_re_le_norm z).trans hz)
  obtain ⟨v, hv⟩ := round_fits ((Complex.abs_im_le_norm z).trans hz)
  exact ⟨(u, v), Prod.ext hu hv⟩

/-!
## The same list of offsets covers every scale

The center is the identity in units of the current precision.
The displacement ranges over a fixed finite box. Its size can
depend on the dimension and the chosen offset.
-/

abbrev Key (d b : ℕ) := Fin d → Fin d → Span (2 ^ (2 * b)) × Span (2 ^ (2 * b))

def materialize (x : Key d b) : Grid d := fun i j =>
  (signedPair (x i j).1, signedPair (x i j).2)

def keyList (d b : ℕ) : List (Grid d) :=
  (Finset.univ : Finset (Key d b)).toList.map materialize

def Charts (d b : ℕ) (l : List (Grid d)) :=
  ∀ n (U : Matrix.specialUnitaryGroup (Fin d) ℂ), dist U 1 ≤ radius n →
    ∃ X ∈ l, At (n + 2 * b) (X + Grid.diag d (2 ^ (n + 2 * b))) U.val

theorem charts (d b : ℕ) : Charts d b (keyList d b) := by
  intro n U hu
  let k := n + 2 * b
  let V := U.val - (1 : Matrix (Fin d) (Fin d) ℂ)
  have hV : ‖V‖ ≤ radius n := by rw [dist_specialUnitary] at hu; exact hu
  let f (i j : Fin d) := (2 : ℂ) ^ k * V i j
  have hf (i j) : ‖f i j‖ ≤ (↑(2 ^ (2 * b) : ℕ) : ℝ) := by
    rw [show f i j = (2 : ℂ) ^ k * V i j from rfl, norm_mul, norm_pow]
    norm_num
    rw [scaled_bound, show k = n + 2 * b from rfl, radius_add,
      mul_left_comm, radius_cancel, mul_one]
    exact (Matrix.norm_apply_le_l2_opNorm _ _ _).trans hV
  choose x hx using fun i j => digit_fits (hf i j)
  let X := materialize (b := b) x
  have hv (i j) : X i j = digit (f i j) := hx i j
  refine ⟨X, List.mem_map.mpr ⟨x, ?_, rfl⟩, ?_⟩
  · simp
  intro i j
  rw [value_add, value_diag, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  change ‖Digit.value (X i j) + (↑(2 ^ k : ℕ) : ℂ) * _ - (2 : ℂ) ^ k * _‖ ≤ 3
  rw [hv, Nat.cast_pow, Nat.cast_ofNat, add_sub_assoc, ← mul_sub, ← neg_sub,
    mul_neg, ← sub_eq_add_neg]
  exact (digit_error (f i j)).trans (by norm_num)

section

variable {g : Γ → Matrix.specialUnitaryGroup (Fin d) ℂ} {rev : Γ → Γ}

section

variable {x : Input Γ d} {q : Data Γ d} {l : Table Γ} {Y : Grid d}

/-!
## A uniform covering guarantee for every computed table

The seed is required at one fixed accuracy. In later steps the
same finite array of offsets is reused at successively smaller
radii. The induction calls only previously stored tables.
-/

structure Ready (q : Data Γ d) (g : Γ → Matrix.specialUnitaryGroup (Fin d) ℂ) : Prop where
  offset : Offset d q.b
  reverse : Inverse g q.rev
  keys : Charts d q.b q.keys
  seed : ∀ U : SU, ∃ w ∈ q.base, dist (run g w) U ≤ radius (14 * q.b)

theorem Ready.retains (hq : Ready q g) (h : Reads x g)
    (hl : Covers g n l (radius (n + 2 * q.b))) :
    Covers g n (q.retain x n l) (radius (n + q.b)) := by
  intro U hu
  obtain ⟨Y, hy, hv⟩ := hq.keys n U hu
  refine ⟨_, List.mem_map.mpr ⟨Y, hy, rfl⟩, ?_⟩
  have he := hl U hu
  rw [show n + 2 * q.b = n + q.b + q.b by omega] at hv he
  have hm := selected h hq.offset hv he
  rw [show n + 2 * q.b = n + q.b + q.b by omega]
  exact hm.trans (radius_anti (Nat.le_succ _))

theorem Ready.covers (hq : Ready q g) (h : Reads x g) (n : ℕ) :
    Covers g n (q.table x n) (radius (n + q.b)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [Data.table, Data.next]
    split
    next hn =>
      intro U _
      obtain ⟨w, hw, he⟩ := hq.seed U
      exact ⟨w, hw, he.trans (radius_anti (by omega))⟩
    next hn =>
      apply hq.retains h
      apply candidates_cover hq.reverse hq.offset
      intro i _ hi
      have hlt : i < n := by omega
      rw [Data.lookup_tables _ _ hlt]
      intro U hu
      obtain ⟨w, hw, he⟩ := ih i hlt U hu
      exact ⟨w, hw, he.trans (radius_anti (Nat.add_le_add_left hq.offset.pos i))⟩

/-!
## Accuracy of the finite-precision algorithm

A fixed initial list handles an arbitrary target. After that
first step each stage chooses a correction to a previous word
using integer comparisons against the given target name.
-/

section

variable {y : ℕ → Grid d} {U : Matrix.specialUnitaryGroup (Fin d) ℂ}

theorem Ready.starts (hq : Ready q g) (h : Reads x g) (hy : Names y U.val) :
    dist (run g (q.compile x y 0)) U ≤ radius 1 := by
  rw [Data.compile, Data.advance]
  apply selected h hq.offset (hy _)
  have hpos := hq.offset.pos
  obtain ⟨w, hw, hd⟩ := hq.seed U
  have ht : q.table x 0 = q.base := by
    rw [Data.table, Data.next, ite_eq_left (by omega)]
  rw [ht]
  exact ⟨w, List.mem_map.mpr ⟨w, hw, List.append_nil _⟩,
    hd.trans (radius_anti (by omega))⟩

theorem Ready.improves (hq : Ready q g) (h : Reads x g) (hy : Names y U.val)
    {w : Word Γ} (hw : dist (run g w) U ≤ radius n) :
    dist (run g (q.advance x y n w)) U ≤ radius (n + 1) := by
  have he : dist (U * (run g w)⁻¹) 1 ≤ radius n := by
    rw [residual_dist, dist_comm]
    exact hw
  obtain ⟨v, hv, hd⟩ := hq.covers h n _ he
  rw [Data.advance]
  apply selected h hq.offset (hy _)
  refine ⟨v ++ w, List.mem_map.mpr ⟨v, hv, rfl⟩, ?_⟩
  rw [run_append, correction_dist]
  exact hd

theorem Ready.accuracy (hq : Ready q g) (h : Reads x g) (hy : Names y U.val) (k : ℕ) :
    dist (run g (q.compile x y k)) U ≤ radius (k + 1) := by
  induction k with
  | zero => exact hq.starts h hy
  | succ k ih => rw [Data.compile]; exact hq.improves h hy ih

theorem Ready.strict (hq : Ready q g) (h : Reads x g) (hy : Names y U.val) (k : ℕ) :
    ‖(run g (q.compile x y k)).val - U.val‖ < radius k := by
  have hh := hq.accuracy h hy k
  rw [dist_specialUnitary, radius_step] at hh
  linarith [radius_pos k]

end

end

/-!
## Density supplies the fixed initial list

There are no analytic inputs to the initialization once the
gate library is fixed. The precision-dependent choices are made
by the executable search in CompilerSearch.
-/

theorem named_word {l : List SU} (h : IsWord (Set.range g) l) :
    ∃ w : Word Γ, w.map g = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons u l ih =>
    obtain ⟨a, ha⟩ := h u List.mem_cons_self
    obtain ⟨w, hw⟩ := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    exact ⟨a :: w, by rw [List.map_cons, ha, hw]⟩

theorem inverse_of_range (h : IsInvClosed (Set.range g)) : ∃ rev, Inverse g rev := by
  choose rev he using fun a => h (g a) ⟨a, rfl⟩
  exact ⟨rev, he⟩

theorem seed_exists (hr : IsInvClosed (Set.range g))
    (hd : Dense (Subgroup.closure (Set.range g) : Set SU))
    {ε : ℝ} (he : 0 < ε) :
    ∃ l : Table Γ, ∀ U : SU, ∃ w ∈ l, dist (run g w) U ≤ ε := by
  obtain ⟨t, _, hf, hc⟩ :=
    finite_cover_balls_of_compact (isCompact_univ (X := SU)) (half_pos he)
  have h (U : SU) : ∃ w : Word Γ, dist (run g w) U < ε / 2 := by
    obtain ⟨u, hu, hd'⟩ := Metric.mem_closure_iff.mp (hd U) _ (half_pos he)
    obtain ⟨l, hl, rfl⟩ := exists_word_of_mem_closure hr hu
    obtain ⟨w, hw⟩ := named_word hl
    exact ⟨w, by rw [run, hw, dist_comm]; exact hd'⟩
  choose w hw using h
  refine ⟨hf.toFinset.toList.map w, fun U => ?_⟩
  obtain ⟨u, hu, hU⟩ := Set.mem_iUnion₂.mp (hc (Set.mem_univ U))
  refine ⟨w u, List.mem_map.mpr ⟨u, by simp [hu], rfl⟩, ?_⟩
  have h₁ : dist U u < ε / 2 := Metric.mem_ball.mp hU
  exact (dist_triangle _ u _).trans (by rw [dist_comm u U]; linarith [hw u])

theorem ready_of_dense (hr : IsInvClosed (Set.range g))
    (hd : Dense (Subgroup.closure (Set.range g) : Set SU)) :
    ∃ q : Data Γ d, Ready q g := by
  obtain ⟨b, ho⟩ := choose_offset d
  obtain ⟨rev, hv⟩ := inverse_of_range hr
  obtain ⟨l, hl⟩ := seed_exists hr hd (radius_pos (14 * b))
  exact ⟨⟨b, rev, l, keyList d b⟩, ho, hv, charts _ _, hl⟩

/-!
## Resource bound for the actual finite-precision algorithm

The gate count is a polynomial in the requested precision in
bits. The seed, all table widths, the polynomial and its degree
are fixed before the target and the precision are given.
-/

namespace Data

variable {q : Data Γ d}

def size (q : Data Γ d) (n : ℕ) := (n + 1) * q.limit n

theorem size_eq (q : Data Γ d) (n : ℕ) :
    q.size n = q.baseline * (n + 1) ^ (3 * q.fan + 1) := by
  rw [size, limit, pow_succ]
  ring

theorem size_mono (q : Data Γ d) : Monotone q.size := by
  intro m n h
  exact Nat.mul_le_mul (Nat.succ_le_succ h) (q.limit_mono h)

theorem stage_le_size (q : Data Γ d) (n : ℕ) : q.limit n ≤ q.size n :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem short_output (hb : 1 ≤ q.b) (x : Input Γ d) (y : ℕ → Grid d) (n : ℕ) :
    (q.compile x y n).length ≤ q.size n := by
  induction n with
  | zero =>
    rw [compile]
    simpa only [size, zero_add, one_mul, List.length_nil, add_zero]
      using short_advance hb x y 0 []
  | succ n ih =>
    rw [compile]
    apply (short_advance hb _ _ _ _).trans
    have hh := ih.trans (Nat.mul_le_mul_left (n + 1) (q.limit_mono (Nat.le_succ n)))
    rw [size, Nat.succ_mul, Nat.add_comm _ (q.limit (n + 1))]
    exact Nat.add_le_add le_rfl hh

end Data

theorem compile_special (hr : IsInvClosed (Set.range g))
    (hd : Dense (Subgroup.closure (Set.range g) : Set SU)) :
    ∃ q : Data Γ d, Ready q g ∧
      ∀ x : Input Γ d, Reads x g → ∀ (U : SU) (y : ℕ → Grid d), Names y U.val →
      ∀ k, ‖(run g (q.compile x y k)).val - U.val‖ < radius k ∧
      (q.compile x y k).length ≤ q.baseline * (k + 1) ^ (3 * q.fan + 1) := by
  obtain ⟨q, hq⟩ := ready_of_dense hr hd
  refine ⟨q, hq, fun x h U y hy k => ⟨hq.strict h hy k, ?_⟩⟩
  rw [← Data.size_eq]
  exact Data.short_output hq.offset.pos _ _ _

end

/-!
## An explicit precision cutoff for all generated tables
-/

theorem pick_congr {f h : Word Γ → Bool} {l : Table Γ}
    (hc : ∀ w ∈ l, f w = h w) : pick f l = pick h l := by
  induction l with
  | nil => rfl
  | cons w t ih =>
    rw [pick, pick, hc w List.mem_cons_self, ih fun u hu => hc u (List.mem_cons_of_mem _ hu)]

theorem select_congr {x x' : Input Γ d} {l : Table Γ} {r : ℕ} {Y : Grid d}
    (hx : ∀ i ≤ r, x i = x' i) (ht : Short l m) (hs : k + b + m ≤ r) :
    select x b k Y l = select x' b k Y l := by
  apply pick_congr
  intro w hw
  have he := hx (bits b k w.length) ((Nat.add_le_add_left (ht w hw) _).trans hs)
  simp only [evaluate, he]

namespace Data

variable {q : Data Γ d} {x x' : Input Γ d}

def cutoff (q : Data Γ d) (k : ℕ) := k + 3 * q.b + 2 * q.size k

theorem next_agree (hb : 1 ≤ q.b) (hx : ∀ i ≤ q.cutoff k, x i = x' i) (hn : n ≤ k)
    (hs : q.tables x n = q.tables x' n) :
    q.next x n (q.tables x n) = q.next x' n (q.tables x' n) := by
  rw [← hs, next, next]
  split
  · rfl
  next h =>
    unfold retain
    apply List.map_congr_left
    intro offset _
    apply select_congr hx (every_trial hb x (le_of_not_gt h))
    have he := (q.stage_le_size n).trans (q.size_mono hn)
    unfold cutoff
    omega

theorem tables_agree (hb : 1 ≤ q.b) (hx : ∀ i ≤ q.cutoff k, x i = x' i) (hn : n ≤ k) :
    q.tables x n = q.tables x' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he := ih (by omega)
    exact congrArg₂ (· ++ ·) he (congrArg (fun t => [t]) (next_agree hb hx (by omega) he))

theorem table_agree (hb : 1 ≤ q.b) (hx : ∀ i ≤ q.cutoff k, x i = x' i) (hn : n ≤ k) :
    q.table x n = q.table x' n :=
  next_agree hb hx hn (tables_agree hb hx hn)

end Data

/-!
## All access to descriptions uses a polynomial number of bits
-/

namespace Data

variable {q : Data Γ d} {x x' : Input Γ d} {y y' : ℕ → Grid d}

theorem advance_agree (hb : 1 ≤ q.b) (hx : ∀ i ≤ q.cutoff k, x i = x' i)
    (hy : ∀ i ≤ q.cutoff k, y i = y' i) (hn : n ≤ k) {w : Word Γ}
    (hw : w.length ≤ q.size k) :
    q.advance x y n w = q.advance x' y' n w := by
  have he := (q.stage_le_size n).trans (q.size_mono hn)
  have hs : Short ((q.table x n).map (· ++ w)) (2 * q.size k) := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    rw [List.length_append, two_mul]
    exact Nat.add_le_add ((short_table hb x n u hu).trans he) hw
  unfold advance
  rw [← table_agree hb hx hn, hy (n + q.b) (by unfold cutoff; omega)]
  apply select_congr hx hs
  unfold cutoff
  omega

theorem compile_agree (hb : 1 ≤ q.b) (hx : ∀ i ≤ q.cutoff k, x i = x' i)
    (hy : ∀ i ≤ q.cutoff k, y i = y' i) (hn : n ≤ k) :
    q.compile x y n = q.compile x' y' n := by
  induction n with
  | zero => exact advance_agree hb hx hy hn (Nat.zero_le _)
  | succ n ih =>
    have hl := Nat.le_of_succ_le hn
    rw [compile, compile, ← ih hl]
    exact advance_agree hb hx hy hn ((short_output hb x y n).trans (q.size_mono hl))

theorem run_packet {q : Data (Fin m) d} (hb : 1 ≤ q.b) (x : Input (Fin m) d)
    (y : ℕ → Grid d) (k : ℕ) :
    machine q (packet x y k (q.cutoff k)) = q.compile x y k :=
  compile_agree hb (fun _ hi => packet_x x y k hi) (fun _ hi => packet_y x y k hi) le_rfl

end Data

/-!
## A fixed finite subalphabet suffices

Only symbols of the initial cover and their inverses are used.
The proof applies also to infinite generating sets.
-/

section

variable {g : Γ → Matrix.specialUnitaryGroup (Fin d) ℂ}

theorem rename_seed {l : Table Γ} {h : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ}
    (hc : ∀ a ∈ l.flatten, g a ∈ Set.range h) :
    ∃ t : Table (Fin m), ∀ w ∈ l, ∃ v ∈ t, run h v = run g w := by
  have aux (w : Word Γ) (hw : w ∈ l) : ∃ v, run h v = run g w := by
    have he : IsWord (Set.range h) (w.map g) := by
      intro u hu
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
      exact hc a (List.mem_flatten.mpr ⟨w, hw, ha⟩)
    obtain ⟨v, hv⟩ := named_word he
    exact ⟨v, by rw [run, hv]; rfl⟩
  choose v hv using aux
  refine ⟨l.attach.map fun w => v w.val w.property, fun w hw => ?_⟩
  exact ⟨v w hw, List.mem_map.mpr ⟨⟨w, hw⟩, List.mem_attach _ _, rfl⟩, hv w hw⟩

theorem table_alphabet (g : Γ → Matrix.specialUnitaryGroup (Fin d) ℂ)
    (hr : IsInvClosed (Set.range g)) (l : Table Γ) :
    ∃ (m : ℕ) (h : Fin m → SU), Set.range h ⊆ Set.range g ∧
      IsInvClosed (Set.range h) ∧ ∀ a ∈ l.flatten, g a ∈ Set.range h := by
  classical
  let t := l.flatten.toFinset.image g
  let s := t ∪ t.image (·⁻¹)
  let e := Fintype.equivFin (↥s)
  let h := fun i => (e.symm i).val
  have hm (u : SU) : u ∈ Set.range h ↔ u ∈ s := by
    constructor
    · rintro ⟨i, rfl⟩
      exact (e.symm i).property
    · intro hu
      exact ⟨e ⟨u, hu⟩, by simp [h]⟩
  have ht {u : SU} (hu : u ∈ t) : u ∈ Set.range g := by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨a, rfl⟩
  refine ⟨_, h, ?_, ?_, fun a ha => (hm _).mpr (Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨a, List.mem_toFinset.mpr ha, rfl⟩))⟩
  · intro u hu
    rcases Finset.mem_union.mp ((hm _).mp hu) with h₁ | h₂
    · exact ht h₁
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h₂
    exact hr _ (ht hv)
  · intro u hu
    apply (hm _).mpr
    rcases Finset.mem_union.mp ((hm _).mp hu) with h₁ | h₂
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, h₁, rfl⟩)
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h₂
    exact Finset.mem_union_left _ (by simpa using hv)

end

/-!
## Uniform finite data from density and inverse closure
-/

theorem finite_ready {S : Set SU} (hr : IsInvClosed S)
    (hd : Dense (Subgroup.closure S : Set SU)) :
    ∃ (m : ℕ) (h : Fin m → SU) (q : Data (Fin m) d), Set.range h ⊆ S ∧ Ready q h := by
  let g := fun i : S => i.val
  have hg : Set.range g = S := Subtype.range_coe
  have hr' : IsInvClosed (Set.range g) := hg.symm ▸ hr
  obtain ⟨q, hq⟩ := ready_of_dense hr' (by rw [hg]; exact hd)
  obtain ⟨m, h, hh, hv, hc⟩ := table_alphabet g hr' q.base
  obtain ⟨rev, he⟩ := inverse_of_range hv
  obtain ⟨t, ht⟩ := rename_seed hc
  refine ⟨m, h, ⟨q.b, rev, t, q.keys⟩, hh.trans hg.subset, hq.offset, he, hq.keys, ?_⟩
  intro U
  obtain ⟨w, hw, hd⟩ := hq.seed U
  obtain ⟨v, hu, hr⟩ := ht w hw
  exact ⟨v, hu, by rw [hr]; exact hd⟩

end

end FTQCLean.AharonovBenOr.FinitePrecision

end
