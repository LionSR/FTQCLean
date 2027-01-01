/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Synthesis.SolovayKitaev.SpecialUnitary
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Basic
import Mathlib.Data.Matrix.Basis

/-!
# Search for a word on an integer grid

Integer matrices for words in the gate set, rounding errors of their products, integer distance
tests, and the correctness of taking the first word that passes the test.
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision

variable {d n j k a b c m : ℕ} {Γ : Type}

/-!
## Word operations for the finite-precision compiler

All lists consist of gate names. Each generation step uses only
finite list traversal and the fixed table of inverse names.
-/

abbrev Word (Γ : Type) := List Γ

abbrev Table (Γ : Type) := List (List Γ)

def invert (rev : Γ → Γ) (w : Word Γ) := w.reverse.map rev

def loopWord (rev : Γ → Γ) (u v : Word Γ) :=
  u ++ v ++ invert rev u ++ invert rev v

def cross (f : Word Γ → Word Γ → Word Γ) (l r : Table Γ) :=
  l.flatMap fun u => r.map (f u)

def chain (l r : Table Γ) := cross (· ++ ·) l r

def powers (l : Table Γ) : ℕ → Table Γ
  | 0 => [[]]
  | n + 1 => chain l (powers l n)

def loops (rev : Γ → Γ) (m : ℕ) (l : Table Γ) :=
  powers (cross (loopWord rev) l l) m

def cascade (tables : ℕ → Table Γ) (j : ℕ) : ℕ → Table Γ
  | 0 => [[]]
  | n + 1 => chain (tables (j + n)) (cascade tables j n)

theorem mem_cross {f : Word Γ → Word Γ → Word Γ} {l r : Table Γ} {u v : Word Γ}
    (hu : u ∈ l) (hv : v ∈ r) : f u v ∈ cross f l r :=
  List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨v, hv, rfl⟩⟩

theorem mem_chain {l r : Table Γ} {u v : Word Γ}
    (hu : u ∈ l) (hv : v ∈ r) : u ++ v ∈ chain l r :=
  mem_cross hu hv

theorem mem_power {t : Table Γ} {w : Fin m → Word Γ} (h : ∀ i, w i ∈ t) :
    (List.ofFn w).flatten ∈ powers t m := by
  induction m with
  | zero => simp [powers]
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons, powers]
    exact mem_chain (h 0) (ih fun i => h i.succ)

/-!
## Integer matrix data for the compiler

An integer is stored as a difference of two naturals. Equality
and proximity are insensitive to this redundancy. A word is
multiplied at a common dyadic precision and rounded only once.
-/

abbrev Signed := ℕ × ℕ

abbrev Digit := Signed × Signed

abbrev Grid (d : ℕ) := Fin d → Fin d → Digit

def Signed.times (x y : Signed) : Signed :=
  (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1)

def Signed.cut (p q : ℕ) (x : Signed) : Signed :=
  (x.1 * p / q, x.2 * p / q)

def Signed.close (t : ℕ) (x y : Signed) : Bool :=
  decide (x.1 + y.2 ≤ y.1 + x.2 + t) && decide (y.1 + x.2 ≤ x.1 + y.2 + t)

def Digit.times (x y : Digit) : Digit :=
  (Signed.times x.1 y.1 + (Signed.times x.2 y.2).swap,
    Signed.times x.1 y.2 + Signed.times x.2 y.1)

def Digit.cut (p q : ℕ) (x : Digit) : Digit := (Signed.cut p q x.1, Signed.cut p q x.2)

def Digit.close (t : ℕ) (x y : Digit) : Bool :=
  Signed.close t x.1 y.1 && Signed.close t x.2 y.2

def Grid.diag (d n : ℕ) : Grid d := fun i j =>
  if i = j then ((n, 0), (0, 0)) else 0

def Grid.times (A B : Grid d) : Grid d := fun i j => ∑ r, Digit.times (A i r) (B r j)

def Grid.cut (p q : ℕ) (A : Grid d) : Grid d := fun i j => Digit.cut p q (A i j)

def Grid.close (t : ℕ) (A B : Grid d) : Bool :=
  decide (∀ i j, Digit.close t (A i j) (B i j) = true)

def product (g : Γ → Grid d) : Word Γ → Grid d
  | [] => Grid.diag d 1
  | a :: w => Grid.times (g a) (product g w)

def bits (b k l : ℕ) := k + b + l

def evaluate (g : ℕ → Γ → Grid d) (b k : ℕ) (w : Word Γ) : Grid d :=
  let s := bits b k w.length
  Grid.cut (2 ^ k) (2 ^ (s * w.length)) (product (g s) w)

/-!
## Finite search and precision-indexed tables

The program receives fixed finite data, names of the elementary
gates and a target name. The stored tables depend only on the
gates. Each entry is a word over the original finite alphabet.
-/

structure Data (Γ : Type) (d : ℕ) where
  b : ℕ
  rev : Γ → Γ
  base : Table Γ
  keys : List (Grid d)

abbrev Input (Γ : Type) (d : ℕ) := ℕ → Γ → Grid d

def pick (test : Word Γ → Bool) : Table Γ → Word Γ
  | [] => []
  | w :: l => if test w then w else pick test l

def select (x : Input Γ d) (b k : ℕ) (Y : Grid d) (l : Table Γ) : Word Γ :=
  pick (fun w => Grid.close 7 (evaluate x b k w) Y) l

def lookup (s : List (Table Γ)) (i : ℕ) : Table Γ := s[i]?.getD []

namespace Data

variable (q : Data Γ d) (x : Input Γ d)

def trials (n : ℕ) (past : List (Table Γ)) : Table Γ :=
  loops q.rev (d - 1) (cascade (lookup past) (n / 2) (3 * q.b))

def retain (n : ℕ) (l : Table Γ) : Table Γ :=
  let k := n + 2 * q.b
  q.keys.map fun offset => select x q.b k (offset + Grid.diag d (2 ^ k)) l

def next (n : ℕ) (past : List (Table Γ)) : Table Γ :=
  if n < 12 * q.b then q.base else q.retain x n (q.trials n past)

def tables : ℕ → List (Table Γ)
  | 0 => []
  | n + 1 =>
    let s := tables n
    s ++ [q.next x n s]

def table (n : ℕ) : Table Γ := q.next x n (q.tables x n)

def advance (y : ℕ → Grid d) (n : ℕ) (w : Word Γ) : Word Γ :=
  select x q.b (n + q.b) (y (n + q.b)) ((q.table x n).map (· ++ w))

def compile (y : ℕ → Grid d) : ℕ → Word Γ
  | 0 => q.advance x y 0 []
  | n + 1 => q.advance x y (n + 1) (compile y n)

end Data

/-!
## A finite input convention for the compiler

An input consists of the requested number of bits and two
finite lists of dyadic grids. Missing records read as zero.
-/

abbrev Tape (m d : ℕ) := ℕ × List (Fin m → Grid d) × List (Grid d)

def Tape.x (p : Tape m d) : Input (Fin m) d := fun i => p.2.1[i]?.getD 0

def Tape.y (p : Tape m d) : ℕ → Grid d := fun i => p.2.2[i]?.getD 0

def machine (q : Data (Fin m) d) (p : Tape m d) : Word (Fin m) :=
  q.compile (Tape.x p) (Tape.y p) p.1

def packet (x : Input (Fin m) d) (y : ℕ → Grid d) (k r : ℕ) : Tape m d :=
  (k, List.ofFn (fun i : Fin (r + 1) => x i), List.ofFn (fun i : Fin (r + 1) => y i))

theorem packet_x (x : Input (Fin m) d) (y : ℕ → Grid d) (k : ℕ) (hi : j ≤ n) :
    Tape.x (packet x y k n) j = x j := by
  simp only [List.getElem_ofFn, Option.getD_some, Tape.x, packet,
    List.getElem?_eq_getElem (by simpa using Nat.lt_succ_of_le hi :
      j < (List.ofFn (fun i : Fin (n + 1) => x i)).length)]

theorem packet_y (x : Input (Fin m) d) (y : ℕ → Grid d) (k : ℕ) (hi : j ≤ n) :
    Tape.y (packet x y k n) j = y j := by
  simp only [List.getElem_ofFn, Option.getD_some, Tape.y, packet,
    List.getElem?_eq_getElem (by simpa using Nat.lt_succ_of_le hi :
      j < (List.ofFn (fun i : Fin (n + 1) => y i)).length)]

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
## Dyadic radii for a finite-precision compiler

Scale n is one over two to the n. Commutator operands lie
at the half index. All offsets are fixed before the requested
precision is supplied.
-/

def radius (n : ℕ) : ℝ := (2 ^ n : ℝ)⁻¹

theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

theorem radius_zero : radius 0 = 1 := by simp [radius]

theorem radius_add (m n : ℕ) : radius (m + n) = radius m * radius n := by
  simp [radius, pow_add, mul_comm]

theorem radius_step (n : ℕ) : radius (n + 1) = radius n / 2 := by
  rw [radius_add]
  simp [radius, div_eq_mul_inv]

theorem radius_anti : Antitone radius := by
  intro i j h
  unfold radius
  rw [← one_div, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem radius_le_one (n : ℕ) : radius n ≤ 1 := by
  rw [← radius_zero]
  exact radius_anti (Nat.zero_le _)

theorem root_radius (n : ℕ) :
    Real.sqrt (radius n) ≤ radius (n / 2) ∧
    radius (n / 2) ^ 2 ≤ 2 * radius n := by
  have he : radius (n / 2) ^ 2 = radius (n / 2 + n / 2) := by
    rw [radius_add, pow_two]
  constructor
  · rw [Real.sqrt_le_iff, he]
    exact ⟨(radius_pos _).le, radius_anti (by omega)⟩
  have h : radius (n / 2 + n / 2 + 1) ≤ radius n := radius_anti (by omega)
  rw [radius_step] at h
  rw [he]
  linarith

theorem offset_exists (K : ℝ) : ∃ b : ℕ, 1 ≤ b ∧ K * radius b ≤ 1 := by
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt K (by norm_num : (1 : ℝ) < 2)
  refine ⟨b + 1, Nat.succ_pos _, ?_⟩
  rw [radius, ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
  exact hb.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))

/-!
## One fixed precision offset suffices

The constant below converts an entrywise bound to an operator
norm bound. Its exact value is irrelevant for computability.
The same offset pays for the number of commutators.
-/

def width (d : ℕ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, ‖Matrix.single i j (1 : ℂ)‖

theorem width_nonneg : 0 ≤ width d := by
  unfold width
  positivity

theorem op_bound (A : Mat) {ε : ℝ} (h : ∀ i j, ‖A i j‖ ≤ ε) :
    ‖A‖ ≤ width d * ε := by
  calc
    _ = ‖∑ i, ∑ j, Matrix.single i j (A i j)‖ :=
      congrArg norm (Matrix.matrix_eq_sum_single A)
    _ ≤ ∑ i, ∑ j, ‖Matrix.single i j (A i j)‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ i : N, ∑ j : N, ‖Matrix.single i j (1 : ℂ)‖ * ε := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      have he : Matrix.single i j (A i j) = A i j • Matrix.single i j (1 : ℂ) :=
        by rw [Matrix.smul_single, smul_eq_mul, mul_one]
      rw [he, norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_left (h i j) (norm_nonneg _)
    _ = _ := by simp only [width, Finset.sum_mul]

structure Offset (d b : ℕ) : Prop where
  pos : 1 ≤ b
  entries : 64 * width d * radius b ≤ 1
  turns : 20 * (↑(d - 1 : ℕ) : ℝ) * radius b ≤ 1

theorem choose_offset (d : ℕ) : ∃ b : ℕ, Offset d b := by
  obtain ⟨b, hp, hb⟩ := offset_exists
    (max (64 * width d) (20 * (↑(d - 1 : ℕ) : ℝ)))
  rw [max_mul_of_nonneg _ _ (radius_pos _).le, max_le_iff] at hb
  exact ⟨b, hp, hb.1, hb.2⟩

/-!
## Semantics of named words and commutator products

The word and the inverse table are data. Their matrix interpretation
appears only in the correctness proof.
-/

section

def run (g : Γ → Matrix.specialUnitaryGroup (Fin d) ℂ) (w : Word Γ) : SU := (w.map g).prod

def Inverse (g : Γ → Matrix.specialUnitaryGroup (Fin d) ℂ) (rev : Γ → Γ) :=
  ∀ a, g (rev a) = (g a)⁻¹

variable {g : Γ → Matrix.specialUnitaryGroup (Fin d) ℂ} {rev : Γ → Γ}

theorem run_nil : run g [] = 1 := rfl

theorem run_append (u v : Word Γ) : run g (u ++ v) = run g u * run g v := by
  simp [run]

theorem run_invert (hr : Inverse g rev) (w : Word Γ) :
    run g (invert rev w) = (run g w)⁻¹ := by
  unfold Inverse at hr
  unfold run invert
  rw [← prod_wordInv]
  simp [wordInv, List.map_reverse, Function.comp_def, hr]

theorem run_loop (hr : Inverse g rev) (u v : Word Γ) :
    run g (loopWord rev u v) = run g u * run g v * (run g u)⁻¹ * (run g v)⁻¹ := by
  simp only [loopWord, run_append, run_invert hr]

theorem run_flat (w : Fin m → Word Γ) :
    run g (List.ofFn w).flatten = (List.ofFn fun i => run g (w i)).prod := by
  induction m with
  | zero => simp [run_nil]
  | succ m ih =>
    rw [List.ofFn_succ, List.flatten_cons, run_append, ih, List.ofFn_succ, List.prod_cons]

theorem right_dist (X Y P : SU) : dist (X * P) (Y * P) = dist X Y := by
  rw [dist_specialUnitary, dist_specialUnitary, coe_mul_sub_coe_mul,
    CStarRing.norm_mul_mem_unitary _ (coe_mem_unitary _)]

theorem residual_dist (X Y : SU) : dist (X * Y⁻¹) 1 = dist X Y := by
  rw [← right_dist _ _ Y, inv_mul_cancel_right, one_mul]

theorem correction_dist (X Y U : SU) :
    dist (X * Y) U = dist X (U * Y⁻¹) := by
  rw [← right_dist X (U * Y⁻¹) Y, inv_mul_cancel_right]

end

/-!
## Refining a residual through a finite sequence of tables

The induction uses previously certified tables at every scale
from j through j+a−1. Each factor contracts the remaining
error by at least one half.
-/

section

variable {g : Γ → Matrix.specialUnitaryGroup (Fin d) ℂ} {rev : Γ → Γ}

def Covers (g : Γ → Matrix.specialUnitaryGroup (Fin d) ℂ) (n : ℕ)
    (l : Table Γ) (ε : ℝ) :=
  ∀ U : SU, dist U 1 ≤ radius n → ∃ w ∈ l, dist (run g w) U ≤ ε

theorem cascade_covers {t : ℕ → Table Γ}
    (h : ∀ n, j ≤ n → n < j + a → Covers g n (t n) (radius (n + 1))) :
    Covers g j (cascade t j a) (radius (j + a)) := by
  intro U hu
  induction a with
  | zero =>
    refine ⟨[], by simp [cascade], ?_⟩
    rw [run_nil, dist_comm, Nat.add_zero]
    exact hu
  | succ a ih =>
    obtain ⟨w, hw, he⟩ := ih (fun n hj hn => h n hj (by omega))
    have hr : dist (U * (run g w)⁻¹) 1 ≤ radius (j + a) := by
      rw [residual_dist, dist_comm]
      exact he
    obtain ⟨v, hv, hd⟩ := h (j + a) (by omega) (by omega) _ hr
    refine ⟨v ++ w, mem_chain hv hw, ?_⟩
    rw [run_append, correction_dist]
    exact hd

theorem cascade_operands {t : ℕ → Table Γ} {V : Fin m → SU}
    (h : ∀ n, j ≤ n → n < j + a → Covers g n (t n) (radius (n + 1)))
    (hv : ∀ i, ‖(V i).val - 1‖ ≤ radius j) :
    ∃ w : Fin m → Word Γ, (∀ i, w i ∈ cascade t j a) ∧
      ∀ i, ‖(run g (w i)).val - (V i).val‖ ≤ radius (j + a) := by
  have hv' (i) : dist (V i) 1 ≤ radius j := by rw [dist_specialUnitary]; exact hv i
  choose w hw he using fun i => cascade_covers h _ (hv' i)
  exact ⟨w, hw, fun i => by rw [← dist_specialUnitary]; exact he i⟩

end

/-!
## Signed arithmetic and truncation errors

The two naturals are divided separately. The errors have
the same sign before subtraction, giving an error at most one.
-/

def Signed.value (x : Signed) : ℝ := x.1 - (x.2 : ℝ)

theorem signed_zero : Signed.value 0 = 0 := by simp [Signed.value]

theorem signed_add (x y : Signed) :
    Signed.value (x + y) = Signed.value x + Signed.value y := by
  simp only [Signed.value, Prod.fst_add, Prod.snd_add, Nat.cast_add]
  ring

theorem signed_swap (x : Signed) : Signed.value x.swap = -Signed.value x := by
  simp [Signed.value]

theorem signed_times (x y : Signed) :
    Signed.value (Signed.times x y) = Signed.value x * Signed.value y := by
  simp only [Signed.times, Signed.value, Nat.cast_add, Nat.cast_mul]
  ring

theorem quotient_bounds (u p : ℕ) (hq : 0 < k) :
    (↑(u * p / k) : ℝ) ≤ ↑u * ↑p / (k : ℝ) ∧
    ↑u * ↑p / (k : ℝ) ≤ (↑(u * p / k) : ℝ) + 1 := by
  have hp : (0 : ℝ) < k := by exact_mod_cast hq
  rw [le_div_iff₀ hp, div_le_iff₀ hp]
  constructor
  · exact_mod_cast Nat.div_mul_le_self (u * p) k
  have he : u * p ≤ (u * p / k + 1) * k := by
    rw [Nat.add_mul, Nat.one_mul]
    have ha := Nat.div_add_mod' (u * p) k
    have hb := Nat.mod_lt (u * p) hq
    omega
  exact_mod_cast he

theorem signed_cut (x : Signed) (p : ℕ) (hq : 0 < k) :
    |Signed.value (Signed.cut p k x) - (p / (k : ℝ)) * Signed.value x| ≤ 1 := by
  obtain ⟨hu, hv⟩ := quotient_bounds x.1 p hq
  obtain ⟨hw, ht⟩ := quotient_bounds x.2 p hq
  rw [abs_le]
  simp only [Signed.cut, Signed.value]
  simp only [div_eq_mul_inv] at hu hv hw ht ⊢
  constructor <;> linarith

theorem signed_close (x y : Signed) (t : ℕ) :
    Signed.close t x y = true ↔ |Signed.value x - Signed.value y| ≤ t := by
  simp only [Signed.close, Bool.and_eq_true, decide_eq_true_eq, Signed.value, abs_le]
  have h (a b c d m : ℕ) :
      a + b ≤ c + d + m ↔ (a : ℝ) + b ≤ (c : ℝ) + d + m := by norm_cast
  rw [h, h]
  constructor <;> intro h' <;> constructor <;> linarith

/-!
## Gaussian integers in the entry oracle

The component test is sufficient for a complex error at most
twice its threshold. A complex error within the threshold always
passes both components.
-/

def Digit.value (z : Digit) : ℂ := ⟨Signed.value z.1, Signed.value z.2⟩

theorem digit_zero : Digit.value 0 = 0 := by
  apply Complex.ext <;> exact signed_zero

theorem digit_add (x y : Digit) :
    Digit.value (x + y) = Digit.value x + Digit.value y := by
  apply Complex.ext
  · exact signed_add x.1 y.1
  exact signed_add x.2 y.2

theorem digit_times (x y : Digit) :
    Digit.value (Digit.times x y) = Digit.value x * Digit.value y := by
  apply Complex.ext
  · simp only [Digit.value, Digit.times, signed_add, signed_swap, signed_times,
      Complex.mul_re, sub_eq_add_neg]
  simp only [Digit.value, Digit.times, signed_add, signed_times, Complex.mul_im]

theorem digit_sum {I : Type} (s : Finset I) (f : I → Digit) :
    Digit.value (∑ i ∈ s, f i) = ∑ i ∈ s, Digit.value (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty, digit_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, digit_add, ih]

theorem digit_cut (x : Digit) (p : ℕ) (hq : 0 < k) :
    ‖Digit.value (Digit.cut p k x) - ((p / (k : ℝ) : ℝ) : ℂ) * Digit.value x‖ ≤ 2 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Digit.value, Digit.cut, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  exact (add_le_add (signed_cut _ _ hq) (signed_cut _ _ hq)).trans_eq (one_add_one_eq_two)

theorem close_of_norm {x y : Digit} {t : ℕ} (h : ‖Digit.value x - Digit.value y‖ ≤ t) :
    Digit.close t x y = true := by
  rw [Digit.close, Bool.and_eq_true, signed_close, signed_close]
  exact ⟨(Complex.abs_re_le_norm _).trans h, (Complex.abs_im_le_norm _).trans h⟩

theorem norm_of_close {x y : Digit} {t : ℕ} (h : Digit.close t x y = true) :
    ‖Digit.value x - Digit.value y‖ ≤ 2 * t := by
  rw [Digit.close, Bool.and_eq_true, signed_close, signed_close] at h
  rw [two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add h.1 h.2)

/-!
## Matrix values of the integer grid

The stored product is exact before a single final truncation.
All grid coordinates are compared independently.
-/

def Grid.value (A : Grid d) : Mat := Matrix.of fun i j => Digit.value (A i j)

theorem value_add (A B : Grid d) :
    Grid.value (A + B) = Grid.value A + Grid.value B := by
  ext i j
  exact digit_add (A i j) (B i j)

theorem value_diag (n : ℕ) :
    Grid.value (Grid.diag d n) = (n : ℂ) • (1 : Mat) := by
  ext i j
  by_cases h : i = j
  · subst j
    apply Complex.ext <;> simp [Grid.value, Grid.diag, Digit.value, Signed.value]
  simp [Grid.value, Grid.diag, h, digit_zero]

theorem value_times (A B : Grid d) :
    Grid.value (Grid.times A B) = Grid.value A * Grid.value B := by
  ext i j
  simp only [Grid.value, Grid.times, Matrix.of_apply, Matrix.mul_apply,
    digit_sum, digit_times]

theorem value_product (g : Γ → Grid d) (w : Word Γ) :
    Grid.value (product g w) = (w.map (Grid.value ∘ g)).prod := by
  induction w with
  | nil => simp [product, value_diag]
  | cons x w ih => rw [product, value_times, ih, List.map_cons, List.prod_cons]; rfl

theorem value_cut (A : Grid d) (p : ℕ) (hq : 0 < k) (i j : N) :
    ‖Grid.value (Grid.cut p k A) i j - ((p / (k : ℝ) : ℝ) : ℂ) * Grid.value A i j‖ ≤ 2 :=
  digit_cut (A i j) p hq

theorem grid_close {A B : Grid d} {t : ℕ}
    (h : ∀ i j, ‖Grid.value A i j - Grid.value B i j‖ ≤ t) :
    Grid.close t A B = true := by
  rw [Grid.close, decide_eq_true_eq]
  exact fun i j => close_of_norm (h i j)

theorem grid_gap {A B : Grid d} {t : ℕ} (h : Grid.close t A B = true) (i j : N) :
    ‖Grid.value A i j - Grid.value B i j‖ ≤ 2 * t := by
  rw [Grid.close, decide_eq_true_eq] at h
  exact norm_of_close (h i j)

/-!
## Precision contract for integer matrix names

At precision k each entry is given in units of two to the
minus k with at most three units of error. Both input names
and comparisons of computed products use this contract.
-/

def At (k : ℕ) (X : Grid d) (U : Mat) :=
  ∀ i j, ‖Grid.value X i j - (2 : ℂ) ^ k * U i j‖ ≤ 3

def Names (x : ℕ → Grid d) (U : Mat) := ∀ k, At k (x k) U

theorem rescale (k : ℕ) (x y : ℂ) :
    ‖(2 : ℂ) ^ k * x - (2 : ℂ) ^ k * y‖ = (2 : ℝ) ^ k * ‖x - y‖ := by
  rw [← mul_sub, norm_mul, norm_pow]
  norm_num

theorem radius_cancel (k : ℕ) : (2 : ℝ) ^ k * radius k = 1 := by
  rw [radius, mul_inv_cancel₀ (by positivity)]

theorem scaled_bound (k : ℕ) {x y : ℝ} :
    (2 : ℝ) ^ k * x ≤ y ↔ x ≤ y * radius k := by
  rw [radius, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]

theorem scaled_entry {U V : Mat} (h : ‖U - V‖ ≤ radius k) (i j : N) :
    ‖(2 : ℂ) ^ k * U i j - (2 : ℂ) ^ k * V i j‖ ≤ 1 := by
  rw [rescale, scaled_bound, one_mul]
  exact (Matrix.norm_apply_le_l2_opNorm (U - V) i j).trans h

theorem At.decoded {X : Grid d} {U : Mat} (h : At k X U) :
    ‖((radius k : ℝ) : ℂ) • Grid.value X - U‖ ≤ width d * (3 * radius k) := by
  apply op_bound
  intro i j
  rw [← scaled_bound, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ← rescale]
  have hc : (2 : ℂ) ^ k * (radius k : ℂ) = 1 := by exact_mod_cast radius_cancel k
  rw [← mul_assoc, hc, one_mul]
  exact h i j

/-!
## Robust integer comparisons

The threshold of seven allows the two rounding errors and one
unit of synthesis error. Any accepted comparison gives a useful
operator bound, even at an equality boundary.
-/

section

variable {U V : Matrix (Fin d) (Fin d) ℂ} {X Y : Grid d}

theorem three_differences (x y z t : ℂ) :
    ‖x - t‖ ≤ ‖x - y‖ + ‖y - z‖ + ‖z - t‖ := by
  simpa only [dist_eq_norm] using dist_triangle4 x y z t

theorem At.accepts (h : At k X U) (g : At k Y V) (he : ‖U - V‖ ≤ radius k) :
    Grid.close 7 X Y = true := by
  apply grid_close
  intro i j
  have hh := g i j
  rw [norm_sub_rev] at hh
  refine (three_differences _ _ _ _).trans
    ((add_le_add (add_le_add (h i j) (scaled_entry he i j)) hh).trans ?_)
  norm_num

theorem At.compare (h : At k X U) (g : At k Y V) {t : ℕ}
    (ht : Grid.close t X Y = true) :
    ‖U - V‖ ≤ width d * ((6 + 2 * t) * radius k) := by
  apply op_bound
  intro i j
  rw [Matrix.sub_apply, ← scaled_bound, ← rescale]
  have hh := h i j
  rw [norm_sub_rev] at hh
  refine (three_differences _ _ _ _).trans
    ((add_le_add (add_le_add hh (grid_gap ht i j)) (g i j)).trans ?_)
  linarith

theorem Offset.finer (ho : Offset d b) (n : ℕ) :
    width d * (20 * radius (n + b)) ≤ radius (n + 1) := by
  rw [radius_step, radius_add]
  have he := mul_le_mul_of_nonneg_right ho.entries (radius_pos n).le
  have hn := mul_nonneg (mul_nonneg (width_nonneg (d := d)) (radius_pos b).le)
    (radius_pos n).le
  linarith

theorem At.sound (ho : Offset d b) (h : At (n + b) X U) (g : At (n + b) Y V)
    (ht : Grid.close 7 X Y = true) : ‖U - V‖ ≤ radius (n + 1) := by
  have hc := h.compare g ht
  norm_num at hc
  exact hc.trans (ho.finer n)

end

section

variable {g : Γ → Matrix.specialUnitaryGroup (Fin d) ℂ} {rev : Γ → Γ}

/-!
## Errors in a product of approximate letters

One guard bit per letter absorbs a factor two at each step.
This choice keeps the arithmetic simple and the precision
polynomial in the requested bit count.
-/

theorem step_error (A B : SU) (X Y : Mat) (h : ‖X - A.val‖ ≤ 1) :
    ‖X * Y - A.val * B.val‖ ≤ 2 * ‖Y - B.val‖ + ‖X - A.val‖ := by
  have he : X * Y - A.val * B.val =
      (X - A.val) * (Y - B.val) + A.val * (Y - B.val) + (X - A.val) * B.val := by
    noncomm_ring
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [CStarRing.norm_mem_unitary_mul _ (coe_mem_unitary A),
    CStarRing.norm_mul_mem_unitary _ (coe_mem_unitary B), two_mul]
  exact add_le_add (add_le_add ((norm_mul_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) h)) le_rfl) le_rfl

theorem product_error {X : Γ → Mat} {η : ℝ} (hη : η ≤ 1)
    (h : ∀ x, ‖X x - (g x).val‖ ≤ η) (w : Word Γ) :
    ‖(w.map X).prod - (run g w).val‖ ≤ (2 ^ w.length - 1 : ℝ) * η := by
  induction w with
  | nil => change ‖(1 : Mat) - 1‖ ≤ _; simp
  | cons x w ih =>
    change ‖X x * (w.map X).prod - (g x).val * (run g w).val‖ ≤ _
    refine (step_error (g x) (run g w) _ _ ((h x).trans hη)).trans ?_
    rw [List.length_cons, pow_succ]
    linarith [h x]

theorem input_precision (ho : Offset d b) {X : Grid d} {U : Mat}
    (h : At (bits b k n) X U) :
    ‖((radius (bits b k n) : ℝ) : ℂ) • Grid.value X - U‖ ≤ radius (k + n) := by
  apply h.decoded.trans
  rw [bits, show k + b + n = k + n + b by omega]
  have ha := ho.finer (k + n)
  refine le_trans ?_ (ha.trans (radius_anti (Nat.le_succ _)))
  have hw := width_nonneg (d := d)
  have hr := radius_pos (k + n + b)
  gcongr
  norm_num

/-!
## Every nonempty or empty word has a guaranteed grid value

The proofs bound the product before quantization, then pay
two units for the final rounded real and imaginary coordinates.
-/

section

def Reads (x : ℕ → Γ → Grid d) (g : Γ → Matrix.specialUnitaryGroup (Fin d) ℂ) :=
  ∀ k a, At k (x k a) (g a).val

variable {x : ℕ → Γ → Grid d}

theorem decoded_product (t : Γ → Grid d) (s : ℕ) (w : Word Γ) :
    (radius (s * w.length) : ℂ) • Grid.value (product t w) =
      (w.map (fun y => (radius s : ℂ) • Grid.value (t y))).prod := by
  induction w with
  | nil => simp [product, value_diag, radius_zero]
  | cons y w ih =>
    rw [List.length_cons, Nat.mul_succ, radius_add, Complex.ofReal_mul,
      product, value_times, List.map_cons, List.prod_cons, ← ih, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, mul_comm]

theorem Reads.before_cut (h : Reads x g) (ho : Offset d b) (k : ℕ) (w : Word Γ) :
    let s := bits b k w.length
    ‖(radius (s * w.length) : ℂ) • Grid.value (product (x s) w) - (run g w).val‖ ≤
      radius k := by
  intro s
  rw [decoded_product]
  have he := product_error (g := g) (radius_le_one (k + w.length))
    (fun y => input_precision (n := w.length) (k := k) ho (h _ y)) w
  refine he.trans ?_
  rw [radius_add]
  have hh := congrArg (fun r => r * radius k) (radius_cancel w.length)
  nlinarith [radius_pos k, radius_pos w.length]

theorem Reads.sound (h : Reads x g) (ho : Offset d b) (k : ℕ) (w : Word Γ) :
    At k (evaluate x b k w) (run g w).val := by
  intro i j
  let s := bits b k w.length
  let l := s * w.length
  have ha := value_cut (product (x s) w) (2 ^ k) (by positivity : 0 < 2 ^ l) i j
  have he : ((↑(2 ^ k : ℕ) / ↑(2 ^ l : ℕ) : ℝ) : ℂ) =
      (2 : ℂ) ^ k * (radius l : ℂ) := by
    simp [radius, div_eq_mul_inv]
  rw [he, mul_assoc] at ha
  have hb := scaled_entry (h.before_cut ho k w) i j
  have htr (a b c : ℂ) : ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
    simpa only [dist_eq_norm] using dist_triangle a b c
  exact (htr _ _ _).trans ((add_le_add ha hb).trans (by norm_num))

end

/-!
## Correctness of selection by the first passing integer test

Outside the specified input domain the program is total and
can return the empty word. On covered targets the test succeeds.
-/

section

variable {x : Input Γ d} {q : Data Γ d} {l : Table Γ} {Y : Grid d}

theorem pick_of_mem {test : Word Γ → Bool} {l : Table Γ}
    (h : ∃ u ∈ l, test u = true) : test (pick test l) = true := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [pick]
    split
    · assumption
    next ha =>
      apply ih
      obtain ⟨u, hu, he⟩ := h
      rcases List.mem_cons.mp hu with rfl | h'
      · exact (ha he).elim
      exact ⟨u, h', he⟩

theorem pick_mem (test : Word Γ → Bool) (l : Table Γ) :
    pick test l ∈ l ∨ pick test l = [] := by
  induction l with
  | nil => exact .inr rfl
  | cons a l ih =>
    rw [pick]
    split
    · exact .inl List.mem_cons_self
    exact ih.imp_left (List.mem_cons_of_mem a)

theorem selected {U : SU} (h : Reads x g) (ho : Offset d b)
    (hy : At (n + b) Y U.val)
    (hw : ∃ w ∈ l, dist (run g w) U ≤ radius (n + b)) :
    dist (run g (select x b (n + b) Y l)) U ≤ radius (n + 1) := by
  rw [dist_specialUnitary]
  apply At.sound ho (h.sound ho _ _) hy
  apply pick_of_mem (l := l) (test := fun w => Grid.close 7 (evaluate x b (n + b) w) Y)
  obtain ⟨w, hm, hv⟩ := hw
  rw [dist_specialUnitary] at hv
  exact ⟨w, hm, (h.sound ho _ w).accepts hy hv⟩

end

end

/-!
## Perturbations of half-scale commutator operands

The errors of the two operands carry an extra fixed dyadic
factor. Multiplication by the size of the operands recovers
the full precision requested of the commutator.
-/

theorem turn_error (A B X Y : SU)
    (ha : ‖A.val - 1‖ ≤ radius j) (hb : ‖B.val - 1‖ ≤ radius j)
    (hx : ‖X.val - A.val‖ ≤ radius (j + a)) (hy : ‖Y.val - B.val‖ ≤ radius (j + a)) :
    ‖groupComm X.val Y.val - groupComm A.val B.val‖ ≤
      10 * radius a * radius j ^ 2 := by
  have hp := radius_pos (j + a)
  have hr := radius_pos j
  have hd := radius_le_one j
  have hδ : radius (j + a) ≤ radius j := radius_anti (by omega)
  refine (norm_groupComm_sub_groupComm_le (coe_mem_unitary A) (coe_mem_unitary B)
    (coe_mem_unitary X) (coe_mem_unitary Y) hx hy).trans ?_
  calc
    _ ≤ 2 * radius (j + a) * (radius j + radius j + radius j) +
        4 * radius (j + a) * (radius j * radius j) := by gcongr
    _ ≤ 2 * radius (j + a) * (radius j + radius j + radius j) +
        4 * radius (j + a) * (radius j * 1) := by gcongr
    _ = _ := by rw [radius_add]; ring

theorem sum_turns (ho : Offset d b) (n : ℕ) :
    (↑(d - 1 : ℕ) : ℝ) * (10 * radius (3 * b) * radius (n / 2) ^ 2) ≤
      radius (n + 2 * b) := by
  have ha := radius_pos (3 * b)
  calc
    _ ≤ (↑(d - 1 : ℕ) : ℝ) * (10 * radius (3 * b) * (2 * radius n)) := by
      have := (root_radius n).2
      gcongr
    _ = (20 * (↑(d - 1 : ℕ) : ℝ) * radius b) * radius (n + 2 * b) := by
      rw [show 3 * b = b + 2 * b by omega, radius_add, radius_add]
      ring
    _ ≤ _ := mul_le_of_le_one_left (radius_pos _).le ho.turns

section

variable {g : Γ → Matrix.specialUnitaryGroup (Fin d) ℂ} {rev : Γ → Γ}

/-!
## Producing a close candidate by enumeration

The exact decomposition is used only to prove that the finite
list contains a good word. No decomposition is performed when
the list is constructed.
-/

theorem product_dist (A B X Y : Fin m → SU)
    (ha : ∀ i, ‖(A i).val - 1‖ ≤ radius j)
    (hb : ∀ i, ‖(B i).val - 1‖ ≤ radius j)
    (hx : ∀ i, ‖(X i).val - (A i).val‖ ≤ radius (j + a))
    (hy : ∀ i, ‖(Y i).val - (B i).val‖ ≤ radius (j + a)) :
    dist (List.ofFn fun i => X i * Y i * (X i)⁻¹ * (Y i)⁻¹).prod
      (List.ofFn fun i => A i * B i * (A i)⁻¹ * (B i)⁻¹).prod ≤
        m * (10 * radius a * radius j ^ 2) := by
  rw [dist_specialUnitary, coe_prod_ofFn_groupComm, coe_prod_ofFn_groupComm]
  have h := norm_prod_ofFn_sub_le
    (fun i => groupComm (A i).val (B i).val)
    (fun i => groupComm (X i).val (Y i).val)
    (fun i => groupComm_mem_unitary (coe_mem_unitary _) (coe_mem_unitary _))
    (fun i => groupComm_mem_unitary (coe_mem_unitary _) (coe_mem_unitary _))
  refine h.trans ?_
  calc
    _ ≤ ∑ _ : Fin m, 10 * radius a * radius j ^ 2 :=
      sum_le_sum fun i _ => turn_error _ _ _ _ (ha i) (hb i) (hx i) (hy i)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem product_mem {t : Table Γ} (hr : Inverse g rev) {u v : Fin m → Word Γ}
    (hu : ∀ i, u i ∈ t) (hv : ∀ i, v i ∈ t) :
    ∃ w ∈ loops rev m t, run g w = (List.ofFn fun i =>
      run g (u i) * run g (v i) * (run g (u i))⁻¹ * (run g (v i))⁻¹).prod := by
  let w (i) := loopWord rev (u i) (v i)
  refine ⟨(List.ofFn w).flatten, ?_, ?_⟩
  · exact mem_power fun i => mem_cross (hu i) (hv i)
  simp only [run_flat, w, run_loop hr]

/-!
## Enumerating a cover two offsets finer than the requested radius

The operands are supplied by coarser scales and the exact
commutator lemma. This proof establishes coverage before
rounding or removing redundant candidates.
-/

theorem candidates_cover {t : ℕ → Table Γ} (hr : Inverse g rev) (ho : Offset d b)
    (h : ∀ i, n / 2 ≤ i → i < n / 2 + 3 * b → Covers g i (t i) (radius (i + 1))) :
    Covers g n (loops rev (d - 1) (cascade t (n / 2) (3 * b))) (radius (n + 2 * b)) := by
  intro U hu
  have hu' : ‖U.val - 1‖ ≤ radius n := by rw [dist_specialUnitary] at hu; exact hu
  have hc : HasCommProducts N (d - 1) 1 1 := by
    simpa using (hasCommProducts_specialUnitary (n := N))
  obtain ⟨A, B, he, hv⟩ := hc U (hu'.trans (radius_le_one _))
  have hroot : 1 * Real.sqrt ‖U.val - 1‖ ≤ radius (n / 2) := by
    rw [one_mul]
    exact (Real.sqrt_le_sqrt hu').trans (root_radius n).1
  have ha (i) := (hv i).1.trans hroot
  have hb (i) := (hv i).2.trans hroot
  obtain ⟨u, hu, hx⟩ := cascade_operands h ha
  obtain ⟨v, hv, hy⟩ := cascade_operands h hb
  obtain ⟨w, hw, he'⟩ := product_mem hr hu hv
  refine ⟨w, hw, ?_⟩
  rw [he, he']
  exact (product_dist A B (fun i => run g (u i)) (fun i => run g (v i))
    ha hb hx hy).trans (sum_turns ho n)

end

end

end FTQCLean.AharonovBenOr.FinitePrecision

end
