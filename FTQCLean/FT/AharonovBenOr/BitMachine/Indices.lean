/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BitMachine.Lists
import Mathlib.Data.Nat.Size

/-!
# Binary digits, indices and finite tables

Binary successors, shifts and columns, unary counters, comparisons, lookup in finite tables and in
description lists, in polynomial time.
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

section

open Lane Block

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : δ → Bits}

/-!
## Arithmetic on unary counters for lengths and indices
-/

theorem Fast.unary_bound {f : α → ℕ} (hf : Fast a unary f) : Bound (length a) f :=
  hf.size.mono (by simp)

theorem Fast.succ : Fast unary unary Nat.succ :=
  ((Fast.identity unary).prefix [true]).change_output (fun _ => rfl)

theorem Fast.pred : Fast unary unary Nat.pred := by
  refine ⟨(Bound.same _).mono ?_, pop main, _, Bound.const _ 1, ?_⟩
  · intro n
    simp [length]
  intro n h
  cases n with
  | zero =>
    simpa only [store_main, set_main, unary_zero, List.tail_nil, Nat.pred_zero]
      using Runs.pop (store [] h [] []) main
  | succ n => exact Runs.drop_main _ _ _ _ true

theorem Fast.isZero : Fast unary flag (fun n => decide (n = 0)) := by
  obtain ⟨_, A, t, ht, ha⟩ := Fast.const (a := unary) (b := flag) false
  obtain ⟨_, B, s, hs, hb⟩ := Fast.const (a := unary) (b := flag) true
  refine ⟨Bound.const _ 1, branch main top A B, _,
    (Bound.const _ 1).add (ht.add hs), ?_⟩
  intro n h
  cases n with
  | zero => exact Runs.right rfl ((hb 0 h).mono (Nat.le_add_left _ _))
  | succ n =>
    simp only [Nat.succ_ne_zero, decide_false]
    exact Runs.left rfl ((ha _ h).mono (Nat.le_add_right _ _))

theorem Fast₂.sub : Fast₂ unary unary unary Nat.sub := by
  let S (p : ℕ × ℕ) (i : ℕ) := p.1 - i
  have h : Fast (both unary unary) unary Prod.fst := Fast.fst
  have hr := h.unary_bound
  apply Fast₂.mk
  exact Fast.iterate (s := S) Fast.snd h Fast.pred (fun _ _ _ => rfl)
    hr (fun x i _ => by rw [unary_length]; exact Nat.sub_le _ _)

theorem Fast₂.add : Fast₂ unary unary unary Nat.add := by
  let S (p : ℕ × ℕ) (i : ℕ) := p.1 + i
  have h : Fast (both unary unary) unary Prod.fst := Fast.fst
  have hr := h.unary_bound.add Fast.snd.unary_bound
  apply Fast₂.mk
  exact Fast.iterate (s := S) Fast.snd h Fast.succ (fun _ _ _ => rfl) hr
    (fun _ _ hi => by rw [unary_length]; exact Nat.add_le_add_left hi _)

theorem Fast₂.mul : Fast₂ unary unary unary Nat.mul := by
  let S (p : ℕ × ℕ) (i : ℕ) := p.1 * i
  have h : Fast (both unary unary) unary Prod.fst := Fast.fst
  have hr := h.unary_bound.mul Fast.snd.unary_bound
  have hf : Fast₂ (both unary unary) unary unary (fun p z => z + p.1) :=
    Fast₂.add.comp Fast.snd (h.comp Fast.fst)
  apply Fast₂.mk
  apply Fast.iterate_with (s := S) Fast.snd _ hf _ hr
  · intro p i hi
    rw [unary_length]
    exact Nat.mul_le_mul_left _ hi
  · simpa [S] using (Fast.const (a := both unary unary) (b := unary) 0)
  · intro p i _
    exact (Nat.mul_succ _ _).symm

/-!
## Comparison, halving and indexing a description list
-/

theorem Fast₂.le : Fast₂ unary unary flag (fun x y => decide (x ≤ y)) := by
  apply Fast₂.mk
  apply (Fast.isZero.comp Fast₂.sub).of_eq
  intro p
  simp [Nat.sub_eq_zero_iff_le]

theorem Fast₂.lt : Fast₂ unary unary flag (fun x y => decide (x < y)) :=
  Fast₂.le.comp (Fast.succ.comp Fast.fst) Fast.snd

theorem Fast₂.eq : Fast₂ unary unary flag (fun x y => decide (x = y)) := by
  apply Fast₂.mk
  apply ((Fast₂.le.comp Fast.fst Fast.snd).and (Fast₂.le.comp Fast.snd Fast.fst)).of_eq
  intro p
  apply Bool.eq_iff_iff.mpr
  simp [le_antisymm_iff]

theorem Fast.half : Fast unary unary fun n => n / 2 := by
  let S (_ : ℕ) (i : ℕ) := (i / 2, i % 2)
  let f (p : ℕ × ℕ) := if decide (p.2 = 0) then (p.1, 1) else (p.1 + 1, 0)
  let e := both unary unary
  have hf : Fast e e f := (Fast.isZero.comp Fast.snd).cond
    (Fast.fst.pair (Fast.const 1)) ((Fast.succ.comp Fast.fst).pair (Fast.const 0))
  have he (x i : ℕ) (_ : i < x) : f (S x i) = S x (i + 1) := by
    simp only [S, f, decide_eq_true_eq]
    split <;> apply Prod.ext <;> dsimp only <;> omega
  have hz : Fast unary e fun x => S x 0 := Fast.const (0, 0)
  have hh (x i : ℕ) (hi : i ≤ x) : (e (S x i)).length ≤ 3 * length unary x + 1 := by
    simp only [e, S, both, pair_length, unary_length, length]
    omega
  exact Fast.fst.comp (Fast.iterate (s := S) (Fast.identity unary) hz hf he
    (Bound.affine _ _ _) hh)

theorem Fast₂.drop (a : α → Bits) : Fast₂ unary (lists a) (lists a) (@List.drop α) := by
  let S (p : ℕ × List α) (i : ℕ) := p.2.drop i
  have h : Fast (both unary (lists a)) (lists a) Prod.snd := Fast.snd
  apply Fast₂.mk
  exact Fast.iterate (s := S) Fast.fst h (Fast.tail a)
    (fun x i _ => List.tail_drop) h.size (fun x i _ => drop_size _ _ _)

theorem Fast₂.get (a : α → Bits) : Fast₂ (lists a) unary (optional a) (fun t i => t[i]?) := by
  apply Fast₂.mk
  apply ((Fast.head _).comp ((Fast₂.drop a).comp Fast.snd Fast.fst)).of_eq
  intro p
  simp

/-!
## Finite addresses and fixed lookup tables
-/

def index (n : ℕ) (i : Fin n) : Bits := unary i.val

def array (n : ℕ) (a : α → Bits) (f : Fin n → α) : Bits := lists a (List.ofFn f)

theorem Fast.addr (n : ℕ) : Fast (index n) unary Fin.val :=
  (Fast.identity _).change_output fun _ => rfl

theorem Fast.fixed (f : Fin n → β) (b : β → Bits) : Fast (index n) b f := by
  cases n with
  | zero =>
    refine ⟨⟨0, fun i => i.elim0⟩, Block.nop, _, Bound.const _ 1, ?_⟩
    intro i
    exact i.elim0
  | succ n =>
    classical
    have aux (s : Finset (Fin (n + 1))) : Fast (index (n + 1)) b
        (fun i => if i ∈ s then f i else f 0) := by
      induction s using Finset.induction with
      | empty => simpa using (Fast.const (a := index (n + 1)) (b := b) (f 0))
      | insert i s hi ih =>
        apply ((Fast₂.eq.comp (Fast.addr _) (Fast.const i.val)).cond
          (Fast.const (f i)) ih).of_eq
        intro j
        by_cases h : j = i
        · simp [h]
        · simp [Fin.ext_iff.symm, h]
    simpa using aux Finset.univ

theorem Fast.array {f : α → Fin n → β} (h : ∀ i, Fast a b fun x => f x i) :
    Fast a (BitTime.array n b) f := by
  induction n with
  | zero =>
    apply (Fast.const (a := a) (b := lists b) []).change_output
    intro x
    simp [BitTime.array]
  | succ n ih =>
    have ht := ih (f := fun x i => f x i.succ) (fun i => h i.succ)
    apply (Fast₂.cons.comp (h 0) (Fast.change_output ht
      (g := fun x => List.ofFn (fun i : Fin n => f x i.succ))
      (c := lists b) (fun _ => rfl))).change_output
    intro x
    rw [BitTime.array, List.ofFn_succ]

theorem Fast₂.apply [Inhabited α] (n : ℕ) (a : α → Bits) :
    Fast₂ (array n a) (index n) a (@id (Fin n → α)) := by
  have he : Fast (array n a) (lists a) List.ofFn :=
    (Fast.identity _).change_output fun _ => rfl
  apply Fast₂.mk
  apply (Fast₂.getD.comp ((Fast₂.get _).comp (he.comp Fast.fst)
    ((Fast.addr n).comp Fast.snd)) (Fast.const default)).of_eq
  rintro ⟨f, i⟩
  simp

/-!
## Binary descriptions of matrix numerators

Each bit is a Boolean field. The linear encoding overhead is
fixed. Precision indices remain unary and can serve as clocks.
-/

def binary (n : ℕ) := lists flag n.bits

theorem bools_size (l : Bits) : (lists flag l).length = 4 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [lists_cons, ih, List.length_cons]
    change 2 * 1 + _ + _ = _
    omega

theorem binary_length (n : ℕ) : (binary n).length = 4 * n.size + 1 := by
  rw [binary, bools_size, Nat.size_eq_bits_len]

theorem size_succ (n : ℕ) : (n + 1).size ≤ n.size + 1 := by
  rw [Nat.size_le, pow_succ]
  have := Nat.lt_size_self n
  omega

theorem size_add (m n : ℕ) : (m + n).size ≤ m.size + n.size + 1 := by
  rw [Nat.size_le, pow_succ]
  have h₁ := (Nat.lt_size_self m).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right m.size n.size))
  have h₂ := (Nat.lt_size_self n).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left n.size m.size))
  omega

theorem size_mul (m n : ℕ) : (m * n).size ≤ m.size + n.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self m) (Nat.lt_size_self n)

theorem Fast.binary_bound {f : α → ℕ} (hf : Fast a binary f) :
    Bound (length a) fun i => (f i).size := by
  apply hf.size.mono
  intro i
  rw [binary_length]
  omega

theorem Fast.bits : Fast binary (lists flag) Nat.bits :=
  (Fast.identity binary).change_output fun _ => rfl

theorem Fast.binary_size : Fast binary unary Nat.size := by
  apply ((Fast.list_length _).comp Fast.bits).of_eq
  exact Nat.size_eq_bits_len

theorem Fast.bodd : Fast binary flag Nat.bodd := by
  apply (Fast₂.getD.comp ((Fast.head _).comp Fast.bits) (Fast.const false)).of_eq
  intro n
  rw [Nat.bodd_eq_bits_head]
  cases n.bits <;> rfl

theorem Fast.div2 : Fast binary binary (fun n => n / 2) := by
  apply ((Fast.tail _).comp Fast.bits).change_output
  intro n
  exact congrArg (lists flag) (Nat.div2_bits_eq_tail n).symm

/-!
## Bounded right recursion over a binary integer
-/

def number (l : Bits) := l.foldr Nat.bit 0

theorem number_bits (n : ℕ) : number n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h]
    exact congrArg (Nat.bit b) ih

theorem number_size (t : Bits) : (number t).size ≤ t.length := by
  induction t with
  | nil => exact le_rfl
  | cons b l ih =>
    change (Nat.bit b (number l)).size ≤ l.length + 1
    by_cases h : Nat.bit b (number l) = 0
    · simp [h]
    rw [Nat.size_bit h]
    exact Nat.succ_le_succ ih

theorem Fast.digits {u : α → ℕ} {F : α → ℕ → β} {f : α → Bool × β → β} {r : α → ℕ}
    (hu : Fast a binary u) (hz : Fast a b fun x => F x 0)
    (hf : Fast₂ a (both flag b) b f)
    (he : ∀ x j v, f x (v, F x j) = F x (Nat.bit v j))
    (hr : Bound (length a) r)
    (hs : ∀ x (j : ℕ), j.size ≤ (u x).size → (b (F x j)).length ≤ r x) :
    Fast a b fun x => F x (u x) := by
  have hv (x : α) (t : Bits) : reduce f x (F x 0) t = F x (number t) := by
    induction t with
    | nil => rfl
    | cons v t ih =>
      change f x (v, reduce f x (F x 0) t) = F x (Nat.bit v (number t))
      rw [ih, he]
  have ht (x : α) (t : Bits) (h : (lists flag t).length ≤ (lists flag (u x).bits).length) :
      (b (reduce f x (F x 0) t)).length ≤ r x := by
    rw [hv]
    apply hs
    rw [bools_size, bools_size, Nat.size_eq_bits_len] at h
    exact (number_size _).trans (by omega)
  apply (Fast.foldr (Fast.bits.comp hu) hz hf hr ht).of_eq
  intro x
  rw [hv, number_bits]

end

/-!
## The input and output codes distinguish all values
-/

section

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : ℕ}

theorem pair_eq {s t u v : Bits} (h : pair s t = pair u v) : s = u ∧ t = v := by
  induction s generalizing u with
  | nil =>
    cases u with
    | nil => exact ⟨rfl, (List.cons.inj h).2⟩
    | cons => simp at h
  | cons b l ih =>
    cases u with
    | nil => simp at h
    | cons a r =>
      rw [pair_cons, pair_cons] at h
      obtain ⟨he, hh⟩ := List.cons.inj (List.cons.inj h).2
      obtain ⟨hu, hv⟩ := ih hh
      exact ⟨by rw [he, hu], hv⟩

theorem both_inj (ha : Function.Injective a) (hb : Function.Injective b) :
    Function.Injective (both a b) := by
  intro x y h
  obtain ⟨hx, hy⟩ := pair_eq h
  exact Prod.ext (ha hx) (hb hy)

theorem lists_inj (ha : Function.Injective a) : Function.Injective (lists a) := by
  intro x y h
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rfl
    | cons => simp [lists] at h
  | cons b l ih =>
    cases y with
    | nil => simp [lists] at h
    | cons v r =>
      rw [lists, lists] at h
      obtain ⟨he, hh⟩ := pair_eq (List.cons.inj h).2
      rw [ha he, ih hh]

theorem array_inj (n : ℕ) (ha : Function.Injective a) :
    Function.Injective (array n a) :=
  fun _ _ h => List.ofFn_injective (lists_inj ha h)

theorem unary_inj : Function.Injective unary := by
  intro x y h
  simpa using congrArg List.length h

theorem binary_inj : Function.Injective binary := by
  have hi : Function.Injective flag := fun _ _ h => (List.cons.inj h).1
  intro x y h
  simpa only [number_bits] using congrArg number (lists_inj hi h)

end

section

open Lane Block

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : δ → Bits}

/-!
## Binary shifts by unary counts and exact scaling
-/

theorem Fast₂.bit : Fast₂ flag binary binary Nat.bit := by
  have hz := ((Fast.fst (a := flag) (b := binary)).not).and
    (Fast.isZero.comp (Fast.binary_size.comp Fast.snd))
  have hc := Fast₂.cons.comp (Fast.fst (a := flag)) (Fast.bits.comp Fast.snd)
  apply Fast₂.mk
  apply (hz.cond (Fast.const []) hc).change_output
  rintro ⟨v, n⟩
  cases v
  · by_cases h : n = 0
    · subst n
      rfl
    · simp [h, binary, Nat.size_eq_zero]
  · simp [binary]

theorem Fast.double : Fast binary binary (fun n => 2 * n) :=
  Fast₂.bit.comp (Fast.const false) (Fast.identity binary)

theorem Fast₂.divPow : Fast₂ binary unary binary (fun n j => n / 2 ^ j) := by
  let S (p : ℕ × ℕ) (i : ℕ) := p.1 / 2 ^ i
  have h := Fast.fst (a := binary) (b := unary)
  have hz : Fast (both binary unary) binary (fun p => S p 0) := by simpa [S] using h
  have he (p : ℕ × ℕ) (i : ℕ) (_ : i < p.2) : S p i / 2 = S p (i + 1) := by
    unfold S
    rw [Nat.div_div_eq_div_mul, pow_succ]
  apply Fast₂.mk
  apply Fast.iterate (s := S) Fast.snd hz Fast.div2 he h.size
  intro p i _
  rw [binary_length, binary_length]
  exact Nat.succ_le_succ (Nat.mul_le_mul_left _ (Nat.size_le_size (Nat.div_le_self _ _)))

theorem Fast₂.mulPow : Fast₂ binary unary binary (fun n j => n * 2 ^ j) := by
  let S (p : ℕ × ℕ) (i : ℕ) := p.1 * 2 ^ i
  have h := Fast.fst (a := binary) (b := unary)
  have hz : Fast (both binary unary) binary (fun p => S p 0) := by simpa [S] using h
  have he (p : ℕ × ℕ) (i : ℕ) (_ : i < p.2) : 2 * S p i = S p (i + 1) := by
    unfold S
    rw [pow_succ, mul_comm 2, mul_assoc]
  have hr := ((Bound.const _ 4).mul (h.binary_bound.add Fast.snd.unary_bound.succ)).succ
  apply Fast₂.mk
  apply Fast.iterate (s := S) Fast.snd hz Fast.double he hr
  intro p i hi
  rw [binary_length]
  apply Nat.succ_le_succ
  apply Nat.mul_le_mul_left
  exact (size_mul p.1 (2 ^ i)).trans
    (Nat.add_le_add_left (by rw [Nat.size_pow]; omega) _)

theorem Fast.power : Fast unary binary (fun i => 2 ^ i) := by
  apply (Fast₂.mulPow.comp (Fast.const 1) (Fast.identity unary)).of_eq
  simp

/-!
## Matching binary columns of two integers, padded by zeros
-/

abbrev Pair := ℕ × ℕ

def numerals := both binary binary

def high (p : Pair) (i : ℕ) : Pair := (p.1 / 2 ^ i, p.2 / 2 ^ i)

def low (p : Pair) := (p.1.bodd, p.2.bodd)

def columns (p : Pair) := p.1.size + p.2.size

theorem high_zero (p : Pair) : high p 0 = p := by simp [high]

theorem high_succ (p : Pair) (i : ℕ) : high p (i + 1) = high (high p i) 1 := by
  simp [high, Nat.div_div_eq_div_mul, pow_succ]

theorem high_top (p : Pair) : high p (columns p) = (0, 0) := by
  have h₁ : p.1 < 2 ^ columns p := Nat.size_le.mp (Nat.le_add_right _ _)
  have h₂ : p.2 < 2 ^ columns p := Nat.size_le.mp (Nat.le_add_left _ _)
  exact Prod.ext (Nat.div_eq_of_lt h₁) (Nat.div_eq_of_lt h₂)

theorem high_size (p : Pair) (j : ℕ) : length numerals (high p j) ≤ length numerals p := by
  simp only [length, numerals, both, pair_length, high, binary_length]
  have h₁ := Nat.size_le_size (Nat.div_le_self p.1 (2 ^ j))
  have h₂ := Nat.size_le_size (Nat.div_le_self p.2 (2 ^ j))
  omega

theorem columns_fast : Fast numerals unary columns :=
  Fast₂.add.comp (Fast.binary_size.comp Fast.fst) (Fast.binary_size.comp Fast.snd)

theorem high_fast : Fast₂ numerals unary numerals high :=
  (Fast₂.divPow.comp (Fast.fst.comp Fast.fst) Fast.snd).pair
    (Fast₂.divPow.comp (Fast.snd.comp Fast.fst) Fast.snd)

theorem low_fast : Fast numerals (both flag flag) low :=
  (Fast.bodd.comp Fast.fst).pair (Fast.bodd.comp Fast.snd)

def colStep (f : Bool × Bool → β → β) (p : Pair) (s : ℕ × β) :=
  (s.1.pred, f (low (high p s.1.pred)) s.2)

theorem colStep_fast {f : Bool × Bool → β → β} (hf : Fast₂ (both flag flag) b b f) :
    Fast₂ numerals (both unary b) (both unary b) (colStep f) := by
  apply Fast₂.mk
  have hn : Fast (both numerals (both unary b)) unary (fun p => p.2.1.pred) :=
    Fast.pred.comp (Fast.fst.comp Fast.snd)
  exact hn.pair (hf.comp (low_fast.comp (high_fast.comp Fast.fst hn))
    (Fast.snd.comp Fast.snd))

/-!
## Computing a binary successor and its carry
-/

def increment (p : Bool × ℕ × ℕ) :=
  (Nat.bit p.1 p.2.1, if p.1 then 2 * p.2.2 else Nat.bit true p.2.1)

theorem increment_spec (b : Bool) (n : ℕ) :
    increment (b, n, n + 1) = (Nat.bit b n, Nat.bit b n + 1) := by
  cases b <;> simp [increment]
  omega

theorem increment_fast :
    Fast (both flag (both binary binary)) (both binary binary) increment :=
  (Fast₂.bit.comp Fast.fst (Fast.fst.comp Fast.snd)).pair
    (Fast.fst.cond (Fast.double.comp (Fast.snd.comp Fast.snd))
      (Fast₂.bit.comp (Fast.const true) (Fast.fst.comp Fast.snd)))

theorem Fast.binary_succ : Fast binary binary Nat.succ := by
  let F (_ : ℕ) (j : ℕ) := (j, j + 1)
  have hf : Fast₂ binary (both flag (both binary binary)) (both binary binary)
      (fun _ p => increment p) := increment_fast.comp Fast.snd
  have hr := ((Bound.const _ 12).mul (Fast.identity binary).binary_bound).add
    (Bound.const _ 8)
  have hs (x j : ℕ) (h : j.size ≤ x.size) :
      (both binary binary (F x j)).length ≤ 12 * x.size + 8 := by
    simp only [both, F, pair_length, binary_length]
    have := size_succ j
    omega
  have hh := Fast.digits (F := F) (Fast.identity binary) (Fast.const (0, 1)) hf
    (fun _ j v => increment_spec v j) hr hs
  exact Fast.snd.comp hh

end

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
