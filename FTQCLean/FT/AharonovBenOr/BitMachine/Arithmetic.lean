/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BitMachine.Indices
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Program

/-!
# Integer and matrix arithmetic on a finite machine

Polynomial-time addition, multiplication and signed comparison of binary integers, sizes of the
numbers that occur, and products and comparisons of integer matrices.
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

section

open Lane Block

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : δ → Bits}

/-!
## Polynomial-time recurrence on aligned binary prefixes
-/

def stage (F : Pair → β) (p : Pair) (i : ℕ) :=
  (columns p - i, F (high p (columns p - i)))

theorem stage_step {F : Pair → β} {f : Bool × Bool → β → β}
    (he : ∀ p, f (low p) (F (high p 1)) = F p) (p : Pair) (i : ℕ) (hi : i < columns p) :
    colStep f p (stage F p i) = stage F p (i + 1) := by
  let j := columns p - (i + 1)
  have hj : columns p - i = j + 1 := by unfold j; omega
  simp only [colStep, stage, hj, Nat.pred_succ, high_succ p j, he]
  rfl

theorem Fast.columns_rec {F : Pair → β} {f : Bool × Bool → β → β}
    (hf : Fast₂ (both flag flag) b b f)
    (he : ∀ p, f (low p) (F (high p 1)) = F p)
    (hr : Bound (length numerals) (fun p => (b (F p)).length)) :
    Fast numerals b F := by
  obtain ⟨q, hq⟩ := hr
  have hz : Fast numerals (both unary b) (fun p => stage F p 0) := by
    apply (columns_fast.pair (Fast.const (F (0, 0)))).of_eq
    intro p
    simp [stage, high_top]
  have hq' : Bound (length numerals) (fun p => q.eval (length numerals p)) :=
    ⟨q, fun _ => le_rfl⟩
  have ht := ((Bound.const _ 2).mul columns_fast.unary_bound).succ.add hq'
  have hs (p : Pair) (i : ℕ) (_ : i ≤ columns p) :
      (both unary b (stage F p i)).length ≤
        2 * columns p + 1 + q.eval (length numerals p) := by
    simp only [both, stage, pair_length, unary_length]
    exact Nat.add_le_add (Nat.succ_le_succ (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
      ((hq _).trans (monotone_eval q (high_size _ _)))
  have hh := Fast.iterate_with (s := stage F) columns_fast hz (colStep_fast hf)
    (stage_step he) ht hs
  apply (Fast.snd.comp hh).of_eq
  intro p
  simp [stage, high_zero]

/-!
## Signed comparison uses two directional comparisons of naturals
-/

def columnLe (b r : Bool × Bool) := if b.1 && !b.2 then !r.2 else r.1

def order (p : Pair) := (decide (p.1 ≤ p.2), decide (p.2 ≤ p.1))

def columnOrder (b r : Bool × Bool) := (columnLe b r, columnLe b.swap r.swap)

theorem columnLe_fast : Fast₂ (both flag flag) (both flag flag) flag columnLe := by
  apply Fast₂.mk
  exact ((Fast.fst.comp Fast.fst).and (Fast.snd.comp Fast.fst).not).cond
    (Fast.snd.comp Fast.snd).not (Fast.fst.comp Fast.snd)

theorem columnOrder_fast : Fast₂ (both flag flag) (both flag flag) (both flag flag)
    columnOrder := by
  have hs : Fast (both flag flag) (both flag flag) Prod.swap := Fast.snd.pair Fast.fst
  apply Fast₂.mk
  exact Fast.pair columnLe_fast (columnLe_fast.comp (hs.comp Fast.fst) (hs.comp Fast.snd))

theorem columnLe_spec (p : Pair) :
    columnLe (low p) (order (high p 1)) = decide (p.1 ≤ p.2) := by
  have ha := Nat.mod_two_of_bodd p.1
  have hb := Nat.mod_two_of_bodd p.2
  apply Bool.eq_iff_iff.mpr
  cases h : p.1.bodd <;> cases k : p.2.bodd <;>
    simp [columnLe, low, order, high, h, k] at ha hb ⊢ <;> omega

theorem columnOrder_spec (p : Pair) :
    columnOrder (low p) (order (high p 1)) = order p :=
  Prod.ext (columnLe_spec p) (columnLe_spec p.swap)

theorem Fast₂.binary_le : Fast₂ binary binary flag (fun m n => decide (m ≤ n)) := by
  have hr : Bound (length numerals) (fun p => (both flag flag (order p)).length) :=
    Bound.const _ 4
  have hh := Fast.columns_rec (F := order) columnOrder_fast columnOrder_spec hr
  exact Fast.fst.comp hh

/-!
## Binary addition on the four-stack machine
-/

def columnAdd (b : Bool × Bool) (n : ℕ) :=
  if b.1 then Nat.succ (Nat.bit b.2 n) else Nat.bit b.2 n

theorem columnAdd_fast : Fast₂ (both flag flag) binary binary columnAdd := by
  apply Fast₂.mk
  have hb : Fast (both (both flag flag) binary) binary (fun p => Nat.bit p.1.2 p.2) :=
    Fast₂.bit.comp (Fast.snd.comp Fast.fst) Fast.snd
  exact (Fast.fst.comp Fast.fst).cond (Fast.binary_succ.comp hb) hb

theorem columnAdd_spec (p : Pair) :
    columnAdd (low p) ((high p 1).1 + (high p 1).2) = p.1 + p.2 := by
  have ha := Nat.mod_two_of_bodd p.1
  have hb := Nat.mod_two_of_bodd p.2
  unfold columnAdd low high
  cases h : p.1.bodd <;> cases k : p.2.bodd <;>
    simp [h, k] at ha hb ⊢ <;> omega

theorem Fast₂.binary_add : Fast₂ binary binary binary Nat.add := by
  have h : Fast numerals binary Prod.fst := Fast.fst
  have k : Fast numerals binary Prod.snd := Fast.snd
  have hr := ((Bound.const _ 4).mul
    (h.binary_bound.add k.binary_bound).succ).succ
  apply Fast.columns_rec (F := fun p => p.1 + p.2) columnAdd_fast columnAdd_spec
  apply hr.mono
  intro p
  rw [binary_length]
  exact Nat.succ_le_succ (Nat.mul_le_mul_left _ (size_add _ _))

/-!
## Binary multiplication by a left shift and a conditional add
-/

def mulStep (p : Pair) (s : Bool × ℕ) :=
  if s.1 then 2 * s.2 + p.2 else 2 * s.2

theorem mulStep_fast : Fast₂ numerals (both flag binary) binary mulStep := by
  apply Fast₂.mk
  have h : Fast (both numerals (both flag binary)) binary (fun p => 2 * p.2.2) :=
    Fast.double.comp (Fast.snd.comp Fast.snd)
  exact (Fast.fst.comp Fast.snd).cond
    (Fast₂.binary_add.comp h (Fast.snd.comp Fast.fst)) h

theorem Fast₂.binary_mul : Fast₂ binary binary binary Nat.mul := by
  let F (p : Pair) (n : ℕ) := n * p.2
  have he (p : Pair) (i : ℕ) (v : Bool) : mulStep p (v, F p i) = F p (Nat.bit v i) := by
    cases v <;> simp [F, mulStep, Nat.add_mul, Nat.mul_assoc]
  have h : Fast numerals binary Prod.fst := Fast.fst
  have k : Fast numerals binary Prod.snd := Fast.snd
  have hr := ((Bound.const _ 4).mul (h.binary_bound.add k.binary_bound)).succ
  have hz : Fast numerals binary fun p => F p 0 := by
    simpa [F] using (Fast.const (a := numerals) (b := binary) 0)
  apply Fast.digits (F := F) h hz mulStep_fast he hr
  intro p i hi
  rw [binary_length]
  exact Nat.succ_le_succ <| Nat.mul_le_mul_left _
    ((size_mul _ _).trans (Nat.add_le_add_right hi _))

/-!
## Polynomially bounded recursion with a unary index
-/

theorem Fast.recurse {n : α → ℕ} {s : α → ℕ → β}
    {f : α → ℕ × β → β} {r : α → ℕ}
    (hn : Fast a unary n) (hz : Fast a b fun x => s x 0)
    (hf : Fast₂ a (both unary b) b f)
    (he : ∀ x i, i < n x → f x (i, s x i) = s x (i + 1))
    (hr : Bound (length a) r) (hl : ∀ x i, i ≤ n x → (b (s x i)).length ≤ r x) :
    Fast a b fun x => s x (n x) := by
  let T (x : α) (i : ℕ) := (i, s x i)
  let g (x : α) (p : ℕ × β) := (p.1 + 1, f x p)
  have hg : Fast₂ a (both unary b) (both unary b) g :=
    (Fast.succ.comp (Fast.fst.comp Fast.snd)).pair hf
  have hh := ((Bound.const _ 2).mul hn.unary_bound).succ.add hr
  have ht := Fast.iterate_with (s := T) hn ((Fast.const 0).pair hz) hg
    (fun x i hi => Prod.ext rfl (he x i hi)) hh
    (fun x i hi => by
      simp only [both, pair_length, unary_length, T]
      exact Nat.add_le_add (Nat.succ_le_succ (Nat.mul_le_mul_left _ hi)) (hl x i hi))
  exact Fast.snd.comp ht

theorem Fast.all {p : α → Fin n → Prop} [∀ x i, Decidable (p x i)]
    (h : ∀ i, Fast a flag fun x => decide (p x i)) :
    Fast a flag fun x => decide (∀ i, p x i) := by
  have aux (s : Finset (Fin n)) :
      Fast a flag fun x => decide (∀ i ∈ s, p x i) := by
    induction s using Finset.induction with
    | empty => simpa using (Fast.const (a := a) (b := flag) true)
    | insert i s hi ih =>
      apply ((h i).and ih).of_eq
      intro x
      apply Bool.eq_iff_iff.mpr
      simp
  simpa using aux Finset.univ

end

section

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : ℕ}

/-!
## The complete input and output encodings for synthesis

The precision is unary. Matrix coordinates are binary. Every
address belongs to a fixed finite alphabet.
-/

def signed := both binary binary

def digitCode := both signed signed

def grid (d : ℕ) := array d (array d digitCode)

def gates (m d : ℕ) := lists (array m (grid d))

def targets (d : ℕ) := lists (grid d)

def tape (m d : ℕ) := both unary (both (gates m d) (targets d))

def word (m : ℕ) := lists (index m)

def table (m : ℕ) := lists (word m)

def history (m : ℕ) := lists (table m)

theorem fixed_address (f : Fin n → Fin m) : Fast (index n) (index m) f :=
  Fast.fixed f _

theorem Fast.addresses {l : α → List (Fin m)} {f : Fin m → Fin n}
    (hl : Fast a (word m) l) : Fast a (word n) fun x => (l x).map f :=
  hl.map ((fixed_address f).comp Fast.snd)

theorem Fast.grid_entry {X : α → Grid d} (h : Fast a (grid d) X) (i j : Fin d) :
    Fast a digitCode fun x => X x i j :=
  (Fast₂.apply d _).comp ((Fast₂.apply d _).comp h (Fast.const i)) (Fast.const j)

theorem Fast.make_grid {X : α → Grid d}
    (h : ∀ i j, Fast a digitCode fun x => X x i j) : Fast a (grid d) X :=
  Fast.array fun i => Fast.array fun j => h i j

/-!
## Sizes of fixed arrays and variable-length records
-/

theorem lists_bound {l : List α} {a : α → Bits} (h : ∀ i ∈ l, (a i).length ≤ n) :
    (lists a l).length ≤ l.length * (2 * n + 2) + 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [lists_cons, List.length_cons, Nat.succ_mul l.length]
    have hh := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x List.mem_cons_self
    omega

theorem array_bound {f : Fin n → α} (h : ∀ i, (a (f i)).length ≤ k) :
    (array n a f).length ≤ n * (2 * k + 2) + 1 := by
  unfold array
  apply (lists_bound (n := k) ?_).trans
  · rw [List.length_ofFn]
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact h i

theorem array_member (a : α → Bits) (f : Fin n → α) (i : Fin n) :
    (a (f i)).length ≤ (array n a f).length :=
  size_of_mem a (List.mem_ofFn.mpr ⟨i, rfl⟩)

theorem grid_member (X : Grid d) (i j : Fin d) :
    (digitCode (X i j)).length ≤ (grid d X).length :=
  (array_member digitCode (X i) j).trans (array_member _ X i)

theorem word_bound (w : Word (Fin m)) :
    (word m w).length ≤ w.length * (2 * m + 2) + 1 := by
  apply lists_bound
  intro i _
  rw [index, unary_length]
  exact i.isLt.le

theorem table_bound {l : Table (Fin m)} (h : ∀ w ∈ l, List.length w ≤ n) :
    (table m l).length ≤ l.length * (2 * (n * (2 * m + 2) + 1) + 2) + 1 := by
  apply lists_bound
  intro w hw
  exact (word_bound w).trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ (h w hw)))

/-!
## Conversion between integer magnitude and tape length
-/

theorem magnitude (x : Digit) (h : (digitCode x).length ≤ n) : Within x (2 ^ n) := by
  simp only [digitCode, signed, both, pair_length, binary_length] at h
  unfold Within
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact (Nat.size_le.mp (by omega)).le

theorem grid_magnitude {X : Grid d} (h : (grid d X).length ≤ n) : Small X (2 ^ n) :=
  fun i j => magnitude _ ((grid_member X i j).trans h)

theorem digit_length (x : Digit) (hx : Within x (2 ^ n)) : (digitCode x).length ≤
    40 * (n + 1) + 16 := by
  obtain ⟨ha, hb, hc, hd⟩ := hx
  have aux {m : ℕ} (h : m ≤ 2 ^ n) : m.size ≤ n + 1 :=
    (Nat.size_le_size h).trans_eq Nat.size_pow
  simp only [digitCode, signed, both, pair_length, binary_length]
  have := aux ha
  have := aux hb
  have := aux hc
  have := aux hd
  omega

def recordBound (n k : ℕ) := n * (2 * k + 2) + 1

def gridBound (d k : ℕ) := recordBound d (recordBound d (40 * (k + 1) + 16))

theorem grid_length {X : Grid d} (h : Small X (2 ^ n)) :
    (grid d X).length ≤ gridBound d n :=
  array_bound fun i => array_bound fun j => digit_length _ (h i j)

theorem Bound.record {a r s : α → ℕ} (hr : Bound a r) (hs : Bound a s) :
    Bound a fun x => recordBound (r x) (s x) :=
  (hr.mul (((Bound.const _ 2).mul hs).add (Bound.const _ 2))).succ

theorem Bound.grid {a r : α → ℕ} (hr : Bound a r) (d : ℕ) :
    Bound a fun x => gridBound d (r x) :=
  (Bound.const _ d).record ((Bound.const _ d).record
    (((Bound.const _ 40).mul hr.succ).add (Bound.const _ 16)))

/-!
## Growth of integer entries through a full matrix product

The bound includes the two nonnegative registers used for each
signed coordinate. Cancellation cannot hide a large intermediate.
-/

theorem coord {x x' y y' : ℕ} (hx : x ≤ n) (hx' : x' ≤ n) (hy : y ≤ m) (hy' : y' ≤ m) :
    x * y + x' * y' ≤ 2 * (n * m) := by
  rw [two_mul]
  exact Nat.add_le_add (Nat.mul_le_mul hx hy) (Nat.mul_le_mul hx' hy')

theorem times_bound {x y : Digit} (hx : Within x n) (hy : Within y m) :
    Within (Digit.times x y) (4 * (n * m)) := by
  obtain ⟨a, b, c, d⟩ := hx
  obtain ⟨e, f, g, h⟩ := hy
  rw [show 4 * (n * m) = 2 * (n * m) + 2 * (n * m) by omega]
  exact ⟨Nat.add_le_add (coord a b e f) (coord c d h g),
    Nat.add_le_add (coord a b f e) (coord c d g h),
    Nat.add_le_add (coord a b g h) (coord c d e f),
    Nat.add_le_add (coord a b h g) (coord c d f e)⟩

theorem sum_bound (t : Finset (Fin d)) (f : Fin d → Digit) (h : ∀ i, Within (f i) n) :
    Within (∑ i ∈ t, f i) (t.card * n) := by
  induction t using Finset.induction with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  | insert i s hi ih =>
    obtain ⟨a, b, c, d⟩ := h i
    obtain ⟨e, f, g, h⟩ := ih
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm]
    exact ⟨Nat.add_le_add a e, Nat.add_le_add b f, Nat.add_le_add c g, Nat.add_le_add d h⟩

theorem times_small {A B : Grid d} (ha : Small A n) (hb : Small B m) :
    Small (Grid.times A B) (d * (4 * (n * m))) := by
  intro i j
  have h := sum_bound Finset.univ (fun r => Digit.times (A i r) (B r j))
    (fun r => times_bound (ha _ _) (hb _ _))
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h

theorem word_small {g : Fin m → Grid d} (hg : ∀ i, Small (g i) (2 ^ n))
    (w : Word (Fin m)) :
    Small (product g w) (2 ^ ((d + 2 + n) * w.length)) := by
  induction w with
  | nil =>
    intro i j
    rw [product, Grid.diag, List.length_nil, Nat.mul_zero, pow_zero]
    split <;> exact ⟨by decide, by decide, by decide, by decide⟩
  | cons i w ih =>
    have hz := times_small (hg i) ih
    have hs : d * (4 * (2 ^ n * 2 ^ ((d + 2 + n) * w.length))) ≤
        2 ^ ((d + 2 + n) * (i :: w).length) := by
      rw [List.length_cons, Nat.mul_succ, Nat.add_comm _ (d + 2 + n), pow_add,
        pow_add, pow_add]
      simp only [Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    intro j k
    obtain ⟨a, b, c, e⟩ := hz j k
    exact ⟨a.trans hs, b.trans hs, c.trans hs, e.trans hs⟩

section

open Fast (fst snd)

/-!
## Signed pairs and complex integer arithmetic on binary digits
-/

theorem signed_add : Fast₂ signed signed signed ((· + ·) : Signed → Signed → Signed) := by
  apply Fast₂.mk
  exact (Fast₂.binary_add.comp (fst.comp fst) (fst.comp snd)).pair
    (Fast₂.binary_add.comp (snd.comp fst) (snd.comp snd))

theorem signed_times : Fast₂ signed signed signed Signed.times := by
  apply Fast₂.mk
  exact (Fast₂.binary_add.comp (Fast₂.binary_mul.comp (fst.comp fst) (fst.comp snd))
    (Fast₂.binary_mul.comp (snd.comp fst) (snd.comp snd))).pair
    (Fast₂.binary_add.comp (Fast₂.binary_mul.comp (fst.comp fst) (snd.comp snd))
      (Fast₂.binary_mul.comp (snd.comp fst) (fst.comp snd)))

theorem signed_cut {p q : α → ℕ} {x : α → Signed} (hp : Fast a unary p)
    (hq : Fast a unary q)
    (hx : Fast a signed x) : Fast a signed fun y => Signed.cut (2 ^ p y) (2 ^ q y) (x y) :=
  (Fast₂.divPow.comp (Fast₂.mulPow.comp (fst.comp hx) hp) hq).pair
    (Fast₂.divPow.comp (Fast₂.mulPow.comp (snd.comp hx) hp) hq)

theorem signed_close (t : ℕ) : Fast₂ signed signed flag (Signed.close t) := by
  apply Fast₂.mk
  have u : Fast (both signed signed) binary fun p : Signed × Signed => p.1.1 + p.2.2 :=
    Fast₂.binary_add.comp (fst.comp fst) (snd.comp snd)
  have v : Fast (both signed signed) binary fun p : Signed × Signed => p.2.1 + p.1.2 :=
    Fast₂.binary_add.comp (fst.comp snd) (snd.comp fst)
  exact Fast.and
    (Fast₂.binary_le.comp u (Fast₂.binary_add.comp v (Fast.const t)))
    (Fast₂.binary_le.comp v (Fast₂.binary_add.comp u (Fast.const t)))

theorem digit_add : Fast₂ digitCode digitCode digitCode ((· + ·) : Digit → Digit → Digit) := by
  apply Fast₂.mk
  exact (signed_add.comp (fst.comp fst) (fst.comp snd)).pair
    (signed_add.comp (snd.comp fst) (snd.comp snd))

theorem digit_times : Fast₂ digitCode digitCode digitCode Digit.times := by
  apply Fast₂.mk
  have swap : Fast signed signed (@Prod.swap ℕ ℕ) := snd.pair fst
  exact (signed_add.comp (signed_times.comp (fst.comp fst) (fst.comp snd))
    (swap.comp (signed_times.comp (snd.comp fst) (snd.comp snd)))).pair
    (signed_add.comp (signed_times.comp (fst.comp fst) (snd.comp snd))
      (signed_times.comp (snd.comp fst) (fst.comp snd)))

theorem digit_cut {p q : α → ℕ} {x : α → Digit} (hp : Fast a unary p)
    (hq : Fast a unary q)
    (hx : Fast a digitCode x) :
    Fast a digitCode fun y => Digit.cut (2 ^ p y) (2 ^ q y) (x y) :=
  (signed_cut hp hq (fst.comp hx)).pair (signed_cut hp hq (snd.comp hx))

theorem digit_close (t : ℕ) : Fast₂ digitCode digitCode flag (Digit.close t) := by
  apply Fast₂.mk
  exact Fast.and ((signed_close t).comp (fst.comp fst) (fst.comp snd))
    ((signed_close t).comp (snd.comp fst) (snd.comp snd))

/-!
## Finite matrix multiplication, shifts and comparisons in polynomial time
-/

theorem grid_add : Fast₂ (grid d) (grid d) (grid d) ((· + ·) : Grid d → Grid d → Grid d) := by
  apply Fast₂.mk
  exact Fast.make_grid fun i j => digit_add.comp (fst.grid_entry i j) (snd.grid_entry i j)

theorem grid_diag (d : ℕ) : Fast binary (grid d) (Grid.diag d) := by
  refine Fast.make_grid fun i j => ?_
  by_cases h : i = j
  · simp only [Grid.diag, ite_eq_left h]
    exact ((Fast.identity _).pair (Fast.const 0)).pair (Fast.const (0, 0))
  · simp only [Grid.diag, ite_eq_right h]
    exact Fast.const _

theorem digit_sum {f : α → Fin n → Digit}
    (hf : ∀ i, Fast a digitCode fun x => f x i) (s : Finset (Fin n)) :
    Fast a digitCode fun x => ∑ i ∈ s, f x i := by
  induction s using Finset.induction with
  | empty => simpa using (Fast.const (a := a) (b := digitCode) (0 : Digit))
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using digit_add.comp (hf i) ih

theorem grid_times : Fast₂ (grid d) (grid d) (grid d) (@Grid.times d) := by
  apply Fast₂.mk
  exact Fast.make_grid fun i j => digit_sum
    (fun r => digit_times.comp (fst.grid_entry i r) (snd.grid_entry r j)) Finset.univ

theorem grid_cut {p q : α → ℕ} {X : α → Grid d} (hp : Fast a unary p)
    (hq : Fast a unary q) (hx : Fast a (grid d) X) :
    Fast a (grid d) fun x => Grid.cut (2 ^ p x) (2 ^ q x) (X x) :=
  Fast.make_grid fun i j => digit_cut hp hq (hx.grid_entry i j)

theorem grid_close (t : ℕ) : Fast₂ (grid d) (grid d) flag (@Grid.close d t) := by
  apply Fast₂.mk
  unfold Grid.close
  refine Fast.all fun i => Fast.all fun j => ?_
  apply ((digit_close t).comp (fst.grid_entry i j) (snd.grid_entry i j)).of_eq
  simp

end

/-!
## A whole word of variable length can be evaluated in polynomial time

The temporary products may retain redundant signed coordinates.
Their lengths are bounded before the single final division.
-/

theorem Fast.product {g : α → Fin m → Grid d} {w : α → Word (Fin m)}
    (hg : Fast₂ a (index m) (grid d) g) (hw : Fast a (word m) w) :
    Fast a (grid d) fun x => FinitePrecision.product (g x) (w x) := by
  obtain ⟨r, hr, he⟩ := hg.uniform (Bound.const _ m)
  have hm (x : α) (i : Fin m) : Small (g x i) (2 ^ r x) :=
    grid_magnitude (he x i (by rw [index, unary_length]; exact i.isLt.le))
  let f (x : α) (p : Fin m × Grid d) := Grid.times (g x p.1) p.2
  have hf : Fast₂ a (both (index m) (grid d)) (grid d) f := by
    apply Fast₂.mk
    exact grid_times.comp (hg.comp Fast.fst (Fast.fst.comp Fast.snd))
      (Fast.snd.comp Fast.snd)
  have hprod (x : α) (u : Word (Fin m)) :
      reduce f x (Grid.diag d 1) u = FinitePrecision.product (g x) u := by
    induction u with
    | nil => rfl
    | cons i l ih =>
      change Grid.times (g x i) (reduce f x (Grid.diag d 1) l) = _
      rw [ih, FinitePrecision.product]
  have ht := (((Bound.const _ (d + 2)).add hr).mul hw.size).grid d
  have hs (x : α) (u : Word (Fin m)) (h : (word m u).length ≤ (word m (w x)).length) :
      (grid d (reduce f x (Grid.diag d 1) u)).length ≤
        gridBound d ((d + 2 + r x) * (word m (w x)).length) := by
    rw [hprod]
    apply grid_length
    have le := (count_le (index m) u).trans h
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left (d + 2 + r x) le)
    intro i j
    obtain ⟨v₁, v₂, v₃, v₄⟩ := word_small (hm x) u i j
    exact ⟨v₁.trans hp, v₂.trans hp, v₃.trans hp, v₄.trans hp⟩
  exact (hw.foldr (Fast.const (Grid.diag d 1)) hf ht hs).of_eq (fun x => hprod x _)

/-!
## Accessing finite descriptions and evaluating one trial
-/

def Access (a : α → Bits) (x : α → Input (Fin m) d) :=
  Fast₂ a unary (array m (grid d)) x

theorem Access.pull {x : α → Input (Fin m) d} (hx : Access a x)
    {f : β → α} (hf : Fast b a f) : Access b fun v => x (f v) :=
  Fast₂.comp hx (hf.comp Fast.fst) Fast.snd

theorem Access.query {x : α → Input (Fin m) d} (hx : Access a x)
    {n : α → ℕ} (hn : Fast a unary n) : Fast₂ a (index m) (grid d) fun t i => x t (n t) i :=
  (Fast₂.apply m _).comp ((Fast₂.comp hx (Fast.identity a) hn).comp Fast.fst) Fast.snd

theorem evaluate_fast {x : α → Input (Fin m) d} (hx : Access a x)
    (b : ℕ) {k : α → ℕ} {w : α → Word (Fin m)}
    (hk : Fast a unary k) (hw : Fast a (word m) w) :
    Fast a (grid d) fun t => evaluate (x t) b (k t) (w t) := by
  have hl := (Fast.list_length _).comp hw
  have hs : Fast a unary fun t => bits b (k t) (w t).length :=
    Fast₂.add.comp (Fast₂.add.comp hk (Fast.const b)) hl
  exact grid_cut hk (Fast₂.mul.comp hs hl) (Fast.product (hx.query hs) hw)

theorem gate_access : Access (tape m d) (@Tape.x d m) := by
  have hg : Fast (tape m d) (gates m d) (fun p => p.2.1) := Fast.fst.comp Fast.snd
  exact Fast₂.getD.comp ((Fast₂.get _).comp (hg.comp Fast.fst) Fast.snd) (Fast.const 0)

theorem target_access : Fast₂ (tape m d) unary (grid d) (@Tape.y d m) := by
  have hg : Fast (tape m d) (targets d) (fun p => p.2.2) := Fast.snd.comp Fast.snd
  exact Fast₂.getD.comp ((Fast₂.get _).comp (hg.comp Fast.fst) Fast.snd) (Fast.const 0)

end

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
