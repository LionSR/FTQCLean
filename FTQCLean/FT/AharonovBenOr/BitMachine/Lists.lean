/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BitMachine.Machine

/-!
# Folds, iteration and lists in polynomial time

Polynomial-time closure under left and right folds, mapping, concatenation, case analysis,
projections and iterations of bounded number.
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

open Lane Block

section

variable {x y z h u v : Bits}

/-!
## Projection, skipping a field and compositional substitution
-/

theorem Runs.field (x y h u : Bits) :
    Runs (each main (Block.push tmp)) (store (pair x y) h u [])
      (store (false :: y) h (x.reverse ++ u) []) (5 * x.length + 1) := by
  induction x generalizing u with
  | nil => exact Runs.stop rfl
  | cons b x ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    have hs : Runs (Block.push tmp b)
        (Function.update (store (pair (b :: x) y) h u []) main (pair x y))
        (store (pair x y) h (b :: u) []) 1 := by
      rw [set_main]
      exact Runs.write_tmp _ _ _ _ _
    apply (Runs.each_cons (i := main) (s := store (pair (b :: x) y) h u [])
      (f := Block.push tmp) (b := b) rfl hs (ih (b :: u))).mono
    rw [List.length_cons]
    omega

def Block.first := ((decode main (push tmp)).seq clear).seq (move tmp main)

theorem Runs.first (x y h : Bits) :
    Runs Block.first (store (pair x y) h [] []) (store x h [] [])
      (10 * (pair x y).length + 5) := by
  have hx := Runs.field x y h []
  rw [List.append_nil] at hx
  have ht := Runs.transfer (by decide : tmp ≠ main) (store [] h x.reverse [])
  simp only [set_tmp, set_main, store_tmp, store_main, List.reverse_reverse,
    List.append_nil, List.length_reverse] at ht
  apply (((hx.seq (Runs.drop_main _ _ _ _ _)).seq (Runs.clear _ _ _ _)).seq ht).mono
  rw [pair_length]
  omega

theorem Runs.skip (x y h u : Bits) :
    Runs (each main (fun _ => Block.nop)) (store (pair x y) h u [])
      (store (false :: y) h u []) (5 * x.length + 1) := by
  induction x with
  | nil => exact Runs.stop rfl
  | cons b x ih =>
    have hs : Runs Block.nop
        (Function.update (store (pair (b :: x) y) h u []) main (pair x y))
        (store (pair x y) h u []) 1 := by
      rw [set_main]
      exact Runs.nop _
    apply (Runs.each_cons (i := main) (s := store (pair (b :: x) y) h u [])
      (f := fun _ => Block.nop) (b := b) rfl hs ih).mono
    rw [List.length_cons]
    omega

theorem Fast.fst {a : α → Bits} {b : β → Bits} : Fast (both a b) a Prod.fst := by
  refine ⟨(Bound.same _).mono ?_, Block.first, _, Bound.affine _ 10 5,
    fun _ _ => Runs.first _ _ _⟩
  intro i
  simp only [length, both, pair_length]
  omega

theorem Fast.snd {a : α → Bits} {b : β → Bits} : Fast (both a b) b Prod.snd := by
  refine ⟨(Bound.same _).mono ?_, decode main (fun _ => Block.nop), _,
    Bound.affine _ 5 2, ?_⟩
  · intro i
    simp only [length, both, pair_length]
    omega
  intro p h
  apply ((Runs.skip (a p.1) (b p.2) h []).seq (Runs.drop_main _ _ _ _ _)).mono
  simp only [length, both, pair_length]
  omega

/-!
## A unary loop counter on the caller stack
-/

def unary (n : ℕ) : Bits := List.replicate n true

@[simp] theorem unary_zero : unary 0 = [] := rfl

@[simp] theorem unary_succ (n : ℕ) : unary (n + 1) = true :: unary n := List.replicate_succ

@[simp] theorem unary_length (n : ℕ) : (unary n).length = n := List.length_replicate

def counter (n : ℕ) (h : Bits) := unary n ++ false :: h

def Block.start := (push keep false).seq (decode main (fun _ => push keep true))

theorem Runs.load_counter (x h : Bits) (n : ℕ) :
    Runs (each main (fun _ => Block.push keep true)) (store (pair (unary n) x) h [] [])
      (store (false :: x) (unary n ++ h) [] []) (5 * n + 1) := by
  induction n generalizing h with
  | zero => exact Runs.stop rfl
  | succ n ih =>
    have he : unary (n + 1) ++ h = unary n ++ true :: h := by
      unfold unary
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [he]
    have hz : Runs (Block.push keep true)
        (Function.update (store (pair (unary (n + 1)) x) h [] []) main (pair (unary n) x))
        (store (pair (unary n) x) (true :: h) [] []) 1 := by
      rw [set_main]
      exact Runs.write_keep _ _ _ _ _
    apply (Runs.each_cons (i := main) (s := store (pair (unary (n + 1)) x) h [] [])
      (f := fun _ => Block.push keep true) (b := true)
      (by rw [store_main, unary_succ, pair_cons]) hz (ih (true :: h))).mono
    omega

theorem Runs.start (n : ℕ) (x h : Bits) :
    Runs Block.start (store (pair (unary n) x) h [] [])
      (store x (counter n h) [] []) (5 * n + 3) := by
  apply ((Runs.write_keep _ _ _ _ false).seq
    ((Runs.load_counter x (false :: h) n).seq (Runs.drop_main _ _ _ _ _))).mono
  omega

/-!
## Reusing one code block for a bounded number of iterations
-/

section

def Block.times (P : Block) := loop keep top ((pop keep).seq P)

def Block.iterate (P : Block) := (start.seq (times P)).seq (pop keep)

variable {P : Block}

theorem Runs.times (n t : ℕ) (h : Bits) (s : ℕ → Bits)
    (hs : ∀ i < n, ∀ y, Runs P (store (s i) y [] []) (store (s (i + 1)) y [] []) t) :
    Runs (Block.times P) (store (s 0) (counter n h) [] [])
      (store (s n) (false :: h) [] []) (n * (t + 2) + 1) := by
  induction n generalizing s with
  | zero =>
    rw [Nat.zero_mul]
    exact Runs.stop rfl
  | succ n ih =>
    have hi := ih (fun i => s (i + 1)) (fun i h => hs _ (Nat.succ_lt_succ h))
    have he : counter (n + 1) h = true :: counter n h := by simp [counter]
    rw [he, Nat.succ_mul]
    apply (Runs.more (i := keep) (p := top) rfl
      ((Runs.drop_keep (s 0) (counter n h) [] [] true).seq
        (hs 0 (Nat.succ_pos _) _)) hi).mono
    omega

theorem Runs.iterate (n t : ℕ) (h : Bits) (s : ℕ → Bits)
    (hs : ∀ i < n, ∀ y, Runs P (store (s i) y [] []) (store (s (i + 1)) y [] []) t) :
    Runs (Block.iterate P) (store (pair (unary n) (s 0)) h [] [])
      (store (s n) h [] []) (5 * n + 3 + (n * (t + 2) + 1) + 1) :=
  ((Runs.start n (s 0) h).seq (Runs.times n t h s hs)).seq (Runs.drop_keep _ _ _ _ _)

end

/-!
## Two-input routines and operations on encoded arguments
-/

section

def Fast₂ (a : α → Bits) (b : β → Bits) (c : γ → Bits) (f : α → β → γ) :=
  Fast (both a b) c fun p => f p.1 p.2

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : δ → Bits}

theorem Fast₂.mk {f : α → β → γ} (h : Fast (both a b) c fun p => f p.1 p.2) :
    Fast₂ a b c f := h

theorem Fast₂.comp {f : β → γ → δ} {g : α → β} {h : α → γ} (hf : Fast₂ b c d f)
    (hg : Fast a b g) (hh : Fast a c h) :
    Fast a d fun x => f (g x) (h x) :=
  Fast.comp hf (hg.pair hh)

theorem Fast₂.swap {f : α → β → γ} (h : Fast₂ a b c f) :
    Fast₂ b a c fun y x => f x y :=
  h.comp Fast.snd Fast.fst

theorem Fast₂.of_eq {f g : α → β → γ} (h : Fast₂ a b c f)
    (he : ∀ x y, f x y = g x y) : Fast₂ a b c g :=
  Fast.of_eq h (fun p => he p.1 p.2)

theorem Fast.prefix {f : α → β} (h : Fast a b f) (l : Bits) :
    Fast a (fun x => l ++ b x) f := by
  obtain ⟨hl, P, t, ht, hh⟩ := h
  refine ⟨?_, P.seq (Block.write l), _, ht.add (Bound.const _ (l.length + 1)),
    fun x h => (hh x h).seq (Runs.prepend _ _ _ _ _)⟩
  simp only [List.length_append]
  exact (Bound.const _ l.length).add hl

theorem Fast.change_output {f : α → β} {g : α → γ} (h : Fast a b f)
    (he : ∀ x, b (f x) = c (g x)) : Fast a c g := by
  obtain ⟨hl, P, t, ht, hh⟩ := h
  exact ⟨hl.mono (fun i => (congrArg List.length (he i)).symm.le), P, t, ht,
    fun x y => by rw [← he]; exact hh x y⟩

theorem Fast.change_input {f : α → β} (h : Fast a b f) {g : γ → α}
    (he : ∀ x, c x = a (g x)) : Fast c b fun x => f (g x) := by
  obtain ⟨hl, P, t, ht, hh⟩ := h
  have hu : length c = fun x => length a (g x) := by ext; simp [length, he]
  refine ⟨by rw [hu]; exact hl.pull g, P, fun x => t (g x), by rw [hu]; exact ht.pull g, ?_⟩
  intro x y
  rw [he]
  exact hh _ _

end

end

section

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : δ → Bits}

/-!
## Branching on a tagged disjoint union
-/

def union (a : α → Bits) (b : β → Bits) : α ⊕ β → Bits
  | .inl x => true :: a x
  | .inr y => false :: b y

theorem Bound.cases {s : α → ℕ} {t : β → ℕ}
    (hs : Bound (length a) s) (ht : Bound (length b) t) :
    Bound (length (union a b)) (Sum.elim s t) := by
  obtain ⟨p, hp⟩ := hs
  obtain ⟨q, hq⟩ := ht
  refine ⟨p + q, fun i => ?_⟩
  rw [eval_add]
  cases i with
  | inl x => exact ((hp x).trans (monotone_eval p (Nat.le_succ _))).trans (Nat.le_add_right _ _)
  | inr x => exact ((hq x).trans (monotone_eval q (Nat.le_succ _))).trans (Nat.le_add_left _ _)

theorem Fast.sum {f : α → γ} {g : β → γ} (hf : Fast a c f) (hg : Fast b c g) :
    Fast (union a b) c (Sum.elim f g) := by
  obtain ⟨hl, P, s, hs, hp⟩ := hf
  obtain ⟨hm, Q, t, ht, hq⟩ := hg
  refine ⟨(hl.cases hm).mono ?_, branch main top ((pop main).seq P) ((pop main).seq Q),
    _, (Bound.const _ 1).add ((Bound.const _ 1).add (hs.cases ht)), ?_⟩
  · intro i
    cases i <;> exact le_rfl
  intro i h
  cases i with
  | inl x => exact Runs.left rfl ((Runs.drop_main _ _ _ _ true).seq (hp x h))
  | inr x => exact Runs.right rfl ((Runs.drop_main _ _ _ _ false).seq (hq x h))

theorem Fast.ignore_bit (a : α → Bits) (p : α → Bool) :
    Fast (fun x => p x :: a x) a id :=
  ⟨(Bound.same _).mono (fun _ => Nat.le_succ _), pop main, _, Bound.const _ 1,
    fun x _ => Runs.drop_main _ _ _ _ (p x)⟩

theorem Fast.inl {b : β → Bits} (a : α → Bits) :
    Fast a (union a b) Sum.inl :=
  ((Fast.identity a).prefix [true]).change_output fun _ => rfl

theorem Fast.inr {a : α → Bits} (b : β → Bits) :
    Fast b (union a b) Sum.inr :=
  ((Fast.identity b).prefix [false]).change_output fun _ => rfl

/-!
## Conditional execution with a computed Boolean guard
-/

def flag (b : Bool) : Bits := [b]

theorem Fast.cond {p : α → Bool} {f g : α → β} (hp : Fast a flag p)
    (hf : Fast a b f) (hg : Fast a b g) :
    Fast a b fun x => if p x then f x else g x := by
  let turn (z : Bool × α) : α ⊕ α := if z.1 then Sum.inl z.2 else Sum.inr z.2
  let c := fun x => false :: a x
  have h : Fast (both flag a) (union c c) turn :=
    (Fast.ignore_bit (union c c) (fun _ => true)).change_input
      (g := turn) (by rintro ⟨u, x⟩; cases u <;> rfl)
  have hu := Fast.ignore_bit a (fun _ => false)
  have ha := ((hf.comp hu).sum (hg.comp hu)).comp (h.comp (hp.pair (Fast.identity a)))
  apply ha.of_eq
  intro x
  cases p x <;> simp [turn]

theorem Fast.bool (f : Bool → β) (b : β → Bits) : Fast flag b f := by
  apply ((Fast.identity flag).cond (Fast.const (b := b) (f true))
    (Fast.const (f false))).of_eq
  intro z
  cases z <;> rfl

theorem Fast₂.bool (f : Bool → Bool → β) (b : β → Bits) : Fast₂ flag flag b f := by
  apply Fast₂.mk
  apply ((Fast.fst (a := flag) (b := flag)).cond
    ((Fast.bool (f true) b).comp Fast.snd)
    ((Fast.bool (f false) b).comp Fast.snd)).of_eq
  rintro ⟨x, y⟩
  cases x <;> rfl

theorem Fast.and {p q : α → Bool} (hp : Fast a flag p) (hq : Fast a flag q) :
    Fast a flag fun x => p x && q x :=
  (Fast₂.bool (· && ·) flag).comp hp hq

theorem Fast.not {p : α → Bool} (hp : Fast a flag p) :
    Fast a flag fun x => !(p x) :=
  (Fast.bool (!·) flag).comp hp

/-!
## A polynomial-time rule for bounded iteration

A polynomial bound on each intermediate description is required
up to the actual stopping index. The clock includes the cost of
computing the starting state and the unary counter.
-/

section

variable {n : α → ℕ} {s : α → ℕ → β}

theorem Fast.iterate {f : β → β} {r : α → ℕ}
    (hn : Fast a unary n) (hz : Fast a b fun x => s x 0)
    (hf : Fast b b f) (he : ∀ x i, i < n x → f (s x i) = s x (i + 1))
    (hr : Bound (length a) r) (hl : ∀ x i, i ≤ n x → (b (s x i)).length ≤ r x) :
    Fast a b fun x => s x (n x) := by
  have hc : Bound (length a) n := hn.size.mono (by simp)
  obtain ⟨_, A, t, ht, ha⟩ := hn.pair hz
  obtain ⟨_, P, u, ⟨p, hp⟩, h⟩ := hf
  have hb : Bound (length a) (fun x => p.eval (r x)) :=
    hr.trans ⟨p, fun _ => le_rfl⟩
  have hb' := (hc.trans (Bound.affine _ 5 3)).add
    (hc.mul (hb.add (Bound.const _ 2))).succ
  refine ⟨hr.mono (fun x => hl x _ le_rfl), A.seq (Block.iterate P), _,
    ht.add hb'.succ, fun x y => ?_⟩
  refine (ha x y).seq (Runs.iterate (n x) (p.eval (r x)) y (fun i => b (s x i)) ?_)
  intro i hi z
  rw [← he x i hi]
  exact (h _ _).mono ((hp _).trans (monotone_eval _ (hl x i hi.le)))

theorem Fast.iterate_with {f : α → β → β} {r : α → ℕ}
    (hn : Fast a unary n) (hz : Fast a b fun x => s x 0)
    (hf : Fast₂ a b b f) (he : ∀ x i, i < n x → f x (s x i) = s x (i + 1))
    (hr : Bound (length a) r) (hl : ∀ x i, i ≤ n x → (b (s x i)).length ≤ r x) :
    Fast a b fun x => s x (n x) := by
  have h : Fast (both a b) (both a b) (fun p => (p.1, f p.1 p.2)) :=
    Fast.fst.pair hf
  have hs := ((Bound.const _ 2).mul (Bound.same (length a))).succ.add hr
  have hh := Fast.iterate (s := fun x i => (x, s x i)) hn
    ((Fast.identity a).pair hz) h (fun x i hi => Prod.ext rfl (he x i hi)) hs
    (fun x i hi => by
      rw [both, pair_length]
      exact Nat.add_le_add_left (hl x i hi) _)
  exact Fast.snd.comp hh

end

/-!
## Case analysis with and without an extra argument
-/

def empty (_ : Unit) : Bits := []

def optional (a : α → Bits) : Option α → Bits
  | some x => true :: a x
  | none => [false]

theorem Fast₂.cases {f : α → γ → δ} {g : β → γ → δ}
    (hf : Fast₂ a c d f) (hg : Fast₂ b c d g) :
    Fast₂ (union a b) c d (fun x y => Sum.elim (fun i => f i y) (fun j => g j y) x) := by
  let flip : (α ⊕ β) × γ → (α × γ) ⊕ (β × γ)
    | (.inl x, z) => .inl (x, z)
    | (.inr x, z) => .inr (x, z)
  have ha : Fast (both (union a b) c) (union (both a c) (both b c)) flip :=
    (Fast.ignore_bit _ (fun _ => true)).change_input (g := flip)
      (by rintro ⟨x, y⟩; cases x <;> rfl)
  apply Fast₂.mk
  apply ((Fast.sum hf hg).comp ha).of_eq
  rintro ⟨x, y⟩
  cases x <;> rfl

theorem Fast.optional_cases {f : α → β} (hf : Fast a b f) (y : β) :
    Fast (optional a) b (fun o => o.elim y f) := by
  let u : Option α → α ⊕ Unit := fun x => x.elim (.inr ()) .inl
  have hc (x) : optional a x = union a empty (u x) := by cases x <;> rfl
  apply ((Fast.sum hf (Fast.const (a := empty) y)).change_input hc).of_eq
  intro x
  cases x <;> rfl

theorem Fast₂.getD : Fast₂ (optional a) a a (@Option.getD α) := by
  let u : Option α × α → (α ⊕ Unit) × α :=
    fun p => (p.1.elim (.inr ()) .inl, p.2)
  have hl : Fast₂ a a a (fun x _ => x) := Fast.fst
  have hr : Fast₂ empty a a (fun _ y => y) := Fast.snd
  apply Fast₂.mk
  have hc : Fast (both (optional a) a) (both (union a empty) a) u :=
    (Fast.identity _).change_input (g := u) (by rintro ⟨x, y⟩; cases x <;> rfl)
  apply (Fast.comp (hl.cases hr) hc).of_eq
  rintro ⟨x, y⟩
  cases x <;> rfl

theorem Fast.some (a : α → Bits) : Fast a (optional a) Option.some :=
  ((Fast.identity _).prefix [true]).change_output fun _ => rfl

/-!
## Linear-size lists of variable length descriptions
-/

def lists (a : α → Bits) : List α → Bits
  | [] => [false]
  | x :: l => true :: pair (a x) (lists a l)

@[simp] theorem lists_nil (a : α → Bits) : (lists a []).length = 1 := rfl

@[simp] theorem lists_cons (a : α → Bits) (x : α) (l : List α) :
    (lists a (x :: l)).length = 2 * (a x).length + 2 + (lists a l).length := by
  rw [lists, List.length_cons, pair_length]
  omega

theorem count_le (a : α → Bits) (l : List α) : l.length ≤ (lists a l).length := by
  induction l <;> simp_all only [List.length_nil, lists_nil, List.length_cons, lists_cons] <;>
    omega

theorem split_size (a : α → Bits) (l t : List α) :
    (lists a (l ++ t)).length + 1 = (lists a l).length + (lists a t).length := by
  induction l with
  | nil => simp [Nat.add_comm]
  | cons x l ih =>
    rw [List.cons_append, lists_cons, lists_cons]
    omega

theorem size_of_mem {x : α} {l : List α} (a : α → Bits) (h : x ∈ l) :
    (a x).length ≤ (lists a l).length := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rw [lists_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · exact (ih h).trans (Nat.le_add_left _ _)

def unpack : List α → (α × List α) ⊕ Unit
  | [] => .inr ()
  | x :: l => .inl (x, l)

theorem Fast.unpack (a : α → Bits) :
    Fast (lists a) (union (both a (lists a)) empty) BitTime.unpack := by
  apply (Fast.identity (lists a)).change_output
  intro l
  cases l <;> rfl

theorem Fast.list_cases {f : α × List α → β} (hf : Fast (both a (lists a)) b f)
    (v : β) :
    Fast (lists a) b (fun l => l.casesOn v (fun x t => f (x, t))) := by
  apply ((hf.sum (Fast.const v)).comp (Fast.unpack a)).of_eq
  intro l
  cases l <;> rfl

theorem Fast₂.cons : Fast₂ a (lists a) (lists a) (@List.cons α) := by
  apply Fast₂.mk
  exact ((Fast.identity _).prefix [true]).change_output fun _ => rfl

theorem Fast.tail (a : α → Bits) : Fast (lists a) (lists a) List.tail := by
  apply (Fast.snd.list_cases []).of_eq
  intro l
  cases l <;> rfl

theorem Fast.head (a : α → Bits) : Fast (lists a) (optional a) List.head? := by
  apply (((Fast.some a).comp Fast.fst).list_cases none).of_eq
  intro l
  cases l <;> rfl

/-!
## One step of a left fold, retaining the unread input
-/

theorem lists_pos (a : α → Bits) (l : List α) : 0 < (lists a l).length := by
  cases l <;> simp only [lists_nil, lists_cons] <;> omega

theorem drop_size (a : α → Bits) (l : List α) (i : ℕ) :
    (lists a (l.drop i)).length ≤ (lists a l).length := by
  have h := split_size a (l.take i) (l.drop i)
  rw [List.take_append_drop] at h
  have := lists_pos a (l.take i)
  omega

theorem take_size (a : α → Bits) (l : List α) (i : ℕ) :
    (lists a (l.take i)).length ≤ (lists a l).length := by
  have h := split_size a (l.take i) (l.drop i)
  rw [List.take_append_drop] at h
  have := lists_pos a (l.drop i)
  omega

def foldStep (f : α → γ × β → γ) (x : α) : List β × γ → List β × γ
  | ([], z) => ([], z)
  | (y :: t, z) => (t, f x (z, y))

theorem Fast₂.fold_step {f : α → γ × β → γ} (hf : Fast₂ a (both c b) c f) :
    Fast₂ a (both (lists b) c) (both (lists b) c) (foldStep f) := by
  have hs : Fast₂ (both b (lists b)) (both a c) (both (lists b) c)
      (fun p q => (p.2, f q.1 (q.2, p.1))) := by
    apply Fast₂.mk
    exact (Fast.snd.comp Fast.fst).pair (hf.comp (Fast.fst.comp Fast.snd)
      ((Fast.snd.comp Fast.snd).pair (Fast.fst.comp Fast.fst)))
  have hz : Fast₂ empty (both a c) (both (lists b) c) (fun _ q => ([], q.2)) :=
    (Fast.const []).pair (Fast.snd.comp Fast.snd)
  apply Fast₂.mk
  apply ((hs.cases hz).comp ((Fast.unpack b).comp (Fast.fst.comp Fast.snd))
    (Fast.fst.pair (Fast.snd.comp Fast.snd))).of_eq
  rintro ⟨x, l, z⟩
  cases l <;> rfl

/-!
## Computing a unary list length with linear bit cost
-/

def Block.count := loop main top
  (((pop main).seq (decode main (fun _ => nop))).seq (push tmp true))

def Block.measure := (count.seq (pop main)).seq (move tmp main)

theorem Runs.count (a : α → Bits) (l : List α) (h u : Bits) :
    Runs Block.count (store (lists a l) h u [])
      (store [false] h (unary l.length ++ u) []) (3 * (lists a l).length) := by
  induction l generalizing u with
  | nil => exact (Runs.stop (B := ((Block.pop main).seq (decode main
      (fun _ => Block.nop))).seq (Block.push tmp true)) (i := main) (p := top)
      (s := store [false] h u []) rfl).mono (by rw [lists_nil]; decide)
  | cons x l ih =>
    have hh := ih (true :: u)
    have hu : unary (x :: l).length ++ u = unary l.length ++ true :: u := by
      rw [List.length_cons, unary, List.replicate_succ', List.append_assoc,
        List.singleton_append]
      rfl
    rw [hu]
    have hx : Runs (each main (fun _ => Block.nop))
        (store (pair (a x) (lists a l)) h u [])
        (store (false :: lists a l) h u []) (5 * (a x).length + 1) :=
      Runs.skip _ _ _ _
    apply (Runs.more (p := top) (i := main) rfl
      (((Runs.drop_main _ _ _ _ true).seq
        (hx.seq (Runs.drop_main _ _ _ _ _))).seq (Runs.write_tmp _ _ _ _ _)) hh).mono
    rw [lists_cons]
    omega

theorem Runs.measure (a : α → Bits) (l : List α) (h : Bits) :
    Runs Block.measure (store (lists a l) h [] []) (store (unary l.length) h [] [])
      (7 * (lists a l).length + 2) := by
  have he := Runs.count a l h []
  rw [List.append_nil] at he
  have hm := Runs.transfer (by decide : tmp ≠ main) (store [] h (unary l.length) [])
  simp only [set_tmp, set_main, store_tmp, store_main, unary, List.reverse_replicate,
    List.append_nil, List.length_replicate] at hm
  apply ((he.seq (Runs.drop_main _ _ _ _ _)).seq hm).mono
  have := count_le a l
  omega

theorem Fast.list_length (a : α → Bits) : Fast (lists a) unary List.length := by
  refine ⟨(Bound.same _).mono ?_, Block.measure, _, Bound.affine _ 7 2,
    fun _ _ => Runs.measure _ _ _⟩
  intro l
  rw [unary_length]
  exact count_le a l

/-!
## Folding over a list with polynomially bounded accumulators
-/

def accumulate (f : α → γ × β → γ) (x : α) (z : γ) (l : List β) :=
  l.foldl (fun s y => f x (s, y)) z

theorem Fast.foldl {l : α → List β} {z : α → γ} {f : α → γ × β → γ} {r : α → ℕ}
    (hl : Fast a (lists b) l) (hz : Fast a c z) (hf : Fast₂ a (both c b) c f)
    (hr : Bound (length a) r)
    (hs : ∀ x i, i ≤ (l x).length → (c (accumulate f x (z x) ((l x).take i))).length ≤ r x) :
    Fast a c fun x => accumulate f x (z x) (l x) := by
  let S (x : α) (i : ℕ) := ((l x).drop i, accumulate f x (z x) ((l x).take i))
  have h₀ : Fast a (both (lists b) c) fun x => S x 0 := hl.pair hz
  have h₁ (x : α) (i : ℕ) (hi : i < (l x).length) :
      foldStep f x (S x i) = S x (i + 1) := by
    simp only [S, List.take_succ_eq_append_getElem hi, List.drop_eq_getElem_cons hi,
      foldStep, accumulate, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have h₂ := ((Bound.const _ 2).mul hl.size).succ.add hr
  have h₃ (x : α) (i : ℕ) (hi : i ≤ (l x).length) :
      (both (lists b) c (S x i)).length ≤ 2 * (lists b (l x)).length + 1 + r x := by
    rw [both, pair_length]
    exact Nat.add_le_add (Nat.succ_le_succ (Nat.mul_le_mul_left _ (drop_size _ _ _))) (hs x i hi)
  have h := Fast.iterate_with (s := S) ((Fast.list_length _).comp hl) h₀
    hf.fold_step h₁ h₂ h₃
  apply (Fast.snd.comp h).of_eq
  intro x
  simp [S]

/-!
## Reverse traversal and structural recursion on the right
-/

@[simp] theorem reverse_size (a : α → Bits) (l : List α) :
    (lists a l.reverse).length = (lists a l).length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have he := split_size a l.reverse [x]
    rw [List.reverse_cons, lists_cons]
    rw [ih, lists_cons, lists_nil] at he
    omega

theorem Fast.reverse (a : α → Bits) : Fast (lists a) (lists a) List.reverse := by
  let f (_ : List α) (p : List α × α) := p.2 :: p.1
  have hf : Fast₂ (lists a) (both (lists a) a) (lists a) f := by
    apply Fast₂.mk
    exact Fast₂.cons.comp (Fast.snd.comp Fast.snd) (Fast.fst.comp Fast.snd)
  have hs (l : List α) (i : ℕ) (_ : i ≤ l.length) :
      (lists a (accumulate f l [] (l.take i))).length ≤ length (lists a) l := by
    simp only [accumulate, f, List.foldl_flip_cons_eq_append', List.append_nil, reverse_size]
    exact take_size _ _ _
  apply (Fast.foldl (Fast.identity _) (Fast.const []) hf (Bound.same _) hs).of_eq
  intro l
  simp only [id, accumulate, f, List.foldl_flip_cons_eq_append', List.append_nil]

def reduce (f : α → β × γ → γ) (x : α) (z : γ) (l : List β) :=
  l.foldr (fun y s => f x (y, s)) z

theorem Fast.foldr {l : α → List β} {z : α → γ} {f : α → β × γ → γ} {r : α → ℕ}
    (hl : Fast a (lists b) l) (hz : Fast a c z) (hf : Fast₂ a (both b c) c f)
    (hr : Bound (length a) r)
    (hs : ∀ x t, (lists b t).length ≤ (lists b (l x)).length →
      (c (reduce f x (z x) t)).length ≤ r x) :
    Fast a c fun x => reduce f x (z x) (l x) := by
  let g (x : α) (p : γ × β) := f x (p.2, p.1)
  have hg : Fast₂ a (both c b) c g := by
    apply Fast₂.mk
    exact hf.comp Fast.fst ((Fast.snd.comp Fast.snd).pair (Fast.fst.comp Fast.snd))
  have he (x : α) (t : List β) : accumulate g x (z x) t = reduce f x (z x) t.reverse := by
    rw [accumulate, reduce, List.foldr_reverse]
  have ht (x : α) (i : ℕ) (_ : i ≤ (l x).reverse.length) :
      (c (accumulate g x (z x) ((l x).reverse.take i))).length ≤ r x := by
    rw [he]
    apply hs
    rw [reverse_size]
    exact (take_size b (l x).reverse i).trans_eq (reverse_size _ _)
  apply (Fast.foldl ((Fast.reverse _).comp hl) hz hg hr ht).of_eq
  intro x
  rw [he, List.reverse_reverse]

/-!
## Concatenation and uniform bounds for computed elements
-/

theorem append_size (a : α → Bits) (s t : List α) :
    (lists a (s ++ t)).length ≤ (lists a s).length + (lists a t).length :=
  (Nat.le_succ _).trans_eq (split_size _ _ _)

theorem Fast₂.append : Fast₂ (lists a) (lists a) (lists a) ((· ++ ·) : List α → List α → _) := by
  let f (_ : List α × List α) (p : α × List α) := p.1 :: p.2
  have hf : Fast₂ (both (lists a) (lists a)) (both a (lists a)) (lists a) f := by
    apply Fast₂.mk
    exact Fast₂.cons.comp (Fast.fst.comp Fast.snd) (Fast.snd.comp Fast.snd)
  have hr := (Fast.fst (a := lists a) (b := lists a)).size.add Fast.snd.size
  have hs (x : List α × List α) (t : List α)
      (ht : (lists a t).length ≤ (lists a x.1).length) :
      (lists a (reduce f x x.2 t)).length ≤
        (lists a x.1).length + (lists a x.2).length := by
    simp only [reduce, f, List.foldr_cons_eq_append']
    exact (append_size _ _ _).trans (Nat.add_le_add_right ht _)
  apply Fast₂.mk
  apply (Fast.foldr Fast.fst Fast.snd hf hr hs).of_eq
  intro x
  simp only [reduce, f, List.foldr_cons_eq_append']

theorem Fast₂.uniform {f : α → β → γ} (hf : Fast₂ a b c f)
    {r : α → ℕ} (hr : Bound (length a) r) :
    ∃ u : α → ℕ, Bound (length a) u ∧
      ∀ x y, (b y).length ≤ r x → (c (f x y)).length ≤ u x := by
  obtain ⟨p, hp⟩ := Fast.size hf
  let t (x : α) := 2 * length a x + 1 + r x
  have ht : Bound (length a) t := (Bound.affine _ _ _).add hr
  refine ⟨fun x => p.eval (t x), ht.trans ⟨p, fun _ => le_rfl⟩, fun x y hy => ?_⟩
  apply (hp (x, y)).trans
  apply monotone_eval
  simp only [length, both, pair_length, t]
  exact Nat.add_le_add_left hy _

/-!
## Computing lists of outputs with a shared input
-/

theorem flat_size (c : γ → Bits) (f : β → List γ) (t : List β)
    (h : ∀ y ∈ t, (lists c (f y)).length ≤ n) :
    (lists c (t.flatMap f)).length ≤ t.length * n + 1 := by
  induction t with
  | nil => simp
  | cons y t ih =>
    rw [List.flatMap_cons, List.length_cons, Nat.succ_mul]
    refine (append_size _ _ _).trans ?_
    have hh := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have hy := h y List.mem_cons_self
    omega

theorem Fast.flatMap {l : α → List β} {f : α → β → List γ}
    (hl : Fast a (lists b) l) (hf : Fast₂ a b (lists c) f) :
    Fast a (lists c) fun x => (l x).flatMap (f x) := by
  obtain ⟨r, hr, ht⟩ := hf.uniform hl.size
  let g (x : α) (p : β × List γ) := f x p.1 ++ p.2
  have hg : Fast₂ a (both b (lists c)) (lists c) g := by
    apply Fast₂.mk
    exact Fast₂.append.comp (hf.comp Fast.fst (Fast.fst.comp Fast.snd))
      (Fast.snd.comp Fast.snd)
  have he (x : α) (t : List β) : reduce g x [] t = t.flatMap (f x) := by
    induction t <;> simp_all only [reduce, g, List.foldr_nil, List.flatMap_nil,
      List.foldr_cons, List.flatMap_cons]
  have hs (x : α) (t : List β) (hh : (lists b t).length ≤ (lists b (l x)).length) :
      (lists c (reduce g x [] t)).length ≤ (lists b (l x)).length * r x + 1 := by
    rw [he]
    apply (flat_size c (f x) t (n := r x) ?_).trans
    · exact Nat.succ_le_succ (Nat.mul_le_mul_right _ ((count_le b t).trans hh))
    exact fun y hy => ht x y ((size_of_mem b hy).trans hh)
  apply (Fast.foldr hl (Fast.const []) hg (hl.size.mul hr).succ hs).of_eq
  exact fun x => he x _

theorem Fast.map {l : α → List β} {f : α → β → γ}
    (hl : Fast a (lists b) l) (hf : Fast₂ a b c f) :
    Fast a (lists c) fun x => (l x).map (f x) := by
  have hs : Fast₂ a b (lists c) (fun x y => [f x y]) := by
    apply Fast₂.mk
    exact Fast₂.cons.comp hf (Fast.const [])
  apply (hl.flatMap hs).of_eq
  intro x
  induction l x <;> simp_all only [List.flatMap_nil, List.map_nil, List.flatMap_cons,
    List.map_cons, List.singleton_append]

end

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
