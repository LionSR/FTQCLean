/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Tactic.DeriveFintype

/-!
# Finite stack machines in polynomial time

Tagged fields, copying, scanning and branching on the stacks of a finite Turing machine, with
polynomial time bounds, and the closure of polynomial-time functions under pairing and composition.
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

/-!
## Finite two-state code blocks for the compiler

The four stacks contain individual bits. One block consists of
a finite set of labels with an entry and a single continuation.
Runs count Mathlib TM2 steps in every enclosing program.
-/

section

inductive Lane where
  | main | keep | tmp | aux
  deriving DecidableEq, Fintype

abbrev Bits := List Bool

abbrev Store := Lane → Bits

abbrev Statement (L : Type) := TM2.Stmt (fun _ : Lane => Bool) L Bool

abbrev State (L : Type) := TM2.Cfg (fun _ : Lane => Bool) L Bool

structure Block where
  Lab : Type
  [finite : Fintype Lab]
  entry : Lab
  code : ∀ {L : Type}, (Lab → L) → L → Lab → Statement L

attribute [instance] Block.finite

def atLabel {L : Type} (j : L) (s : Store) : State L := ⟨some j, false, s⟩

def Reaches {L : Type} (M : L → Statement L) (a b : State L) (n : ℕ) :=
  Nonempty (EvalsToInTime (TM2.step M) a (some b) n)

def Runs (B : Block) (s t : Store) (n : ℕ) :=
  ∀ ⦃L : Type⦄ (M : L → Statement L) (f : B.Lab → L) (z : L),
    (∀ i, M (f i) = B.code f z i) →
      Reaches M (atLabel (f B.entry) s) (atLabel z t) n

variable {L : Type} {M : L → Statement L} {a b c : State L}
    {B : Block} {s u : Store}

theorem Reaches.once (he : TM2.step M a = some b) : Reaches M a b 1 :=
  ⟨⟨⟨1, he⟩, le_rfl⟩⟩

theorem Reaches.mono (h : Reaches M a b n) (hn : n ≤ m) : Reaches M a b m := by
  obtain ⟨v⟩ := h
  exact ⟨⟨v.toEvalsTo, v.steps_le_m.trans hn⟩⟩

theorem Reaches.then (h : Reaches M a b n) (g : Reaches M b c m) :
    Reaches M a c (n + m) := by
  obtain ⟨v⟩ := h
  obtain ⟨w⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans _ _ _ _ _ _ v w⟩

theorem Runs.mono (h : Runs B s u n) (hn : n ≤ m) : Runs B s u m := by
  intro T Q f z he
  exact (h Q f z he).mono hn

end

/-!
## Composition and branching on the top symbol of a stack
-/

section

namespace Block

def seq (A B : Block) : Block where
  Lab := A.Lab ⊕ B.Lab
  entry := .inl A.entry
  code f z :=
    Sum.elim (A.code (f ∘ .inl) (f (.inr B.entry))) (B.code (f ∘ .inr) z)

def test {L : Type} (i : Lane) (p : Option Bool → Bool) (j k : L) : Statement L :=
  .peek i (fun _ b => p b) (.branch id (.load (fun _ => false) (.goto (fun _ => j)))
    (.load (fun _ => false) (.goto (fun _ => k))))

def branch (i : Lane) (p : Option Bool → Bool) (A B : Block) : Block where
  Lab := Option (A.Lab ⊕ B.Lab)
  entry := none
  code f z
    | none => test i p (f (some (.inl A.entry))) (f (some (.inr B.entry)))
    | some (.inl a) => A.code (fun j => f (some (.inl j))) z a
    | some (.inr b) => B.code (fun j => f (some (.inr j))) z b

end Block

variable {A B : Block} {s u v : Store} {i : Lane} {p : Option Bool → Bool}

theorem Runs.seq (h : Runs A s u n) (k : Runs B u v m) :
    Runs (A.seq B) s v (n + m) := by
  intro L M f z he
  exact (h M (fun j => f (.inl j)) (f (.inr B.entry)) (fun j => he (.inl j))).then
    (k M (fun j => f (.inr j)) z (fun j => he (.inr j)))

theorem Runs.left (hp : p (s i).head? = true) (h : Runs A s u n) :
    Runs (Block.branch i p A B) s u (1 + n) := by
  intro L M f z he
  refine Reaches.then (Reaches.once ?_) (h M (fun j => f (some (.inl j))) z
    (fun j => he (some (.inl j))))
  change TM2.step M (atLabel (f none) s) = _
  simp only [atLabel, TM2.step, he none]
  simp [Block.branch, Block.test, hp]

theorem Runs.right (hp : p (s i).head? = false) (h : Runs B s u n) :
    Runs (Block.branch i p A B) s u (1 + n) := by
  intro L M f z he
  refine Reaches.then (Reaches.once ?_) (h M (fun j => f (some (.inr j))) z
    (fun j => he (some (.inr j))))
  change TM2.step M (atLabel (f none) s) = _
  simp only [atLabel, TM2.step, he none]
  simp [Block.branch, Block.test, hp]

end

/-!
## Bounded runs of a finite loop and single-symbol instructions
-/

section

namespace Block

def loop (i : Lane) (p : Option Bool → Bool) (B : Block) : Block where
  Lab := Option B.Lab
  entry := none
  code f z
    | none => test i p (f (some B.entry)) z
    | some b => B.code (f ∘ some) (f none) b

def push (i : Lane) (b : Bool) : Block where
  Lab := Unit
  entry := ()
  code _ z _ := .push i (fun _ => b) (.goto (fun _ => z))

def pop (i : Lane) : Block where
  Lab := Unit
  entry := ()
  code _ z _ := .pop i (fun _ _ => false) (.goto (fun _ => z))

end Block

variable {B : Block} {s u v : Store} {i : Lane} {p : Option Bool → Bool}

theorem Runs.stop (hp : p (s i).head? = false) : Runs (Block.loop i p B) s s 1 := by
  intro L M f z he
  apply Reaches.once
  change TM2.step M (atLabel (f none) s) = _
  simp only [atLabel, TM2.step, he none]
  simp [Block.loop, Block.test, hp]

theorem Runs.more (hp : p (s i).head? = true) (h : Runs B s u n)
    (g : Runs (Block.loop i p B) u v m) :
    Runs (Block.loop i p B) s v (1 + (n + m)) := by
  intro L M f z he
  refine Reaches.then (Reaches.once ?_) ((h M (fun i => f (some i)) (f none)
    (fun j => he (some j))).then (g M f z he))
  change TM2.step M (atLabel (f none) s) = _
  simp only [atLabel, TM2.step, he none]
  simp [Block.loop, Block.test, hp]

theorem Runs.push (s : Store) (i : Lane) (b : Bool) :
    Runs (Block.push i b) s (Function.update s i (b :: s i)) 1 := by
  intro L M f z he
  apply Reaches.once
  change TM2.step M (atLabel (f ()) s) = _
  simp only [atLabel, TM2.step, he ()]
  rfl

theorem Runs.pop (s : Store) (i : Lane) :
    Runs (Block.pop i) s (Function.update s i (s i).tail) 1 := by
  intro L M f z he
  apply Reaches.once
  change TM2.step M (atLabel (f ()) s) = _
  simp only [atLabel, TM2.step, he ()]
  rfl

end

/-!
## Closing a block as a Mathlib finite Turing machine

All four stack alphabets are Bool. The scratch stacks must be
empty on return, and a final halt instruction is charged.
-/

section

open Lane

def store (x h a b : Bits) : Store
  | main => x
  | keep => h
  | tmp => a
  | aux => b

abbrev Block.bundle (A : Block) : FinTM2 where
  K := Lane
  k₀ := main
  k₁ := main
  Γ _ := Bool
  Λ := Option A.Lab
  main := some A.entry
  σ := Bool
  initialState := false
  m
    | some a => A.code some none a
    | none => .halt

def Block.machine (A : Block) : TM2ComputableAux Bool Bool :=
  ⟨A.bundle, Equiv.refl _, Equiv.refl _⟩

theorem closed_stack (x : Bits) :
    (fun i : Lane => if i = main then x else []) = store x [] [] [] := by
  funext i
  cases i <;> rfl

theorem Runs.finish {A : Block} {x y : Bits}
    (h : Runs A (store x [] [] []) (store y [] [] []) n) :
    Nonempty (TM2OutputsInTime A.bundle x (some y) (n + 1)) := by
  let M : Option A.Lab → Statement (Option A.Lab)
    | some a => A.code some none a
    | none => .halt
  have hr := h M some none (fun _ => rfl)
  have hh : Reaches M (atLabel none (store y [] [] [])) ⟨none, false, store y [] [] []⟩ 1 :=
    Reaches.once rfl
  have hi : initList A.bundle x = atLabel (some A.entry) (store x [] [] []) := by
    rw [← closed_stack]
    rfl
  have he : haltList A.bundle y =
      (⟨none, false, store y [] [] []⟩ : State (Option A.Lab)) := by
    rw [← closed_stack]
    rfl
  unfold TM2OutputsInTime
  rw [Option.map_some, hi, he]
  exact hr.then hh

theorem polynomial_machine {a : α → Bits} {b : β → Bits} {f : α → β}
    (A : Block) (p : ℕ[X])
    (h : ∀ x, Runs A (store (a x) [] [] []) (store (b (f x)) [] [] [])
      (p.eval (a x).length)) : Nonempty (TM2ComputableInPolyTime a b f) := by
  refine ⟨⟨A.machine, p + 1, fun x => Classical.choice ?_⟩⟩
  change Nonempty (TM2OutputsInTime A.bundle ((a x).map id) (some ((b (f x)).map id)) _)
  rw [List.map_id, List.map_id, eval_add, eval_one]
  exact (h x).finish

end

/-!
## Polynomial bounds for encoded lengths and running times
-/

theorem monotone_eval (p : ℕ[X]) : Monotone fun n => p.eval n := by
  intro a b h
  change p.eval a ≤ p.eval b
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval_add, eval_add]
    exact Nat.add_le_add hp hq
  | monomial n a =>
    rw [eval_monomial, eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

def Bound (a b : ι → ℕ) := ∃ p : ℕ[X], ∀ i, b i ≤ p.eval (a i)

namespace Bound

variable {a b c : ι → ℕ}

theorem same (a : ι → ℕ) : Bound a a :=
  ⟨X, by simp⟩

theorem const (a : ι → ℕ) (n : ℕ) : Bound a fun _ => n :=
  ⟨C n, by simp⟩

theorem mono (h : Bound a b) (h' : ∀ i, c i ≤ b i) : Bound a c := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun i => (h' i).trans (hp i)⟩

theorem trans (h : Bound a b) (g : Bound b c) : Bound a c := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := g
  exact ⟨q.comp p, fun i => by
    rw [eval_comp]
    exact (hq i).trans (monotone_eval q (hp i))⟩

theorem pull (h : Bound a b) (x : α → ι) : Bound (fun i => a (x i)) (fun i => b (x i)) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun i => hp (x i)⟩

theorem add (h : Bound a b) (g : Bound a c) : Bound a fun i => b i + c i := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := g
  exact ⟨p + q, fun i => (Nat.add_le_add (hp i) (hq i)).trans_eq eval_add.symm⟩

theorem mul (h : Bound a b) (g : Bound a c) : Bound a fun i => b i * c i := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := g
  exact ⟨p * q, fun i => (Nat.mul_le_mul (hp i) (hq i)).trans_eq eval_mul.symm⟩

theorem pow (h : Bound a b) (n : ℕ) : Bound a fun i => b i ^ n := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p ^ n, fun i => (Nat.pow_le_pow_left (hp i) n).trans_eq (eval_pow n).symm⟩

theorem succ (h : Bound a b) : Bound a fun i => b i + 1 :=
  h.add (const _ 1)

theorem affine (a : ι → ℕ) (m n : ℕ) : Bound a fun i => m * a i + n :=
  ((const _ m).mul (same _)).add (const _ n)

end Bound

/-!
## Polynomial-time maps on bit-string descriptions

Programs leave an arbitrary caller stack intact. This permits
composition, saving arguments and a single copy of a loop body.
The two extra stacks always return to the empty state.
-/

def length (a : α → Bits) : α → ℕ := fun x => (a x).length

def Fast (a : α → Bits) (b : β → Bits) (f : α → β) : Prop :=
  Bound (length a) (fun x => (b (f x)).length) ∧
    ∃ (P : Block) (t : α → ℕ), Bound (length a) t ∧
      ∀ x h, Runs P (store (a x) h [] []) (store (b (f x)) h [] []) (t x)

namespace Fast

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {f : α → β} {g : β → γ}

theorem machine (h : Fast a b f) : Nonempty (TM2ComputableInPolyTime a b f) := by
  obtain ⟨_, P, t, ⟨p, hp⟩, he⟩ := h
  exact polynomial_machine P p (fun x => (he x []).mono (hp x))

theorem size (h : Fast a b f) : Bound (length a) (fun x => (b (f x)).length) :=
  h.1

theorem of_eq {g : α → β} (h : Fast a b f) (he : ∀ x, f x = g x) :
    Fast a b g :=
  funext he ▸ h

theorem comp (hg : Fast b c g) (hf : Fast a b f) : Fast a c fun x => g (f x) := by
  obtain ⟨hl, A, s, hs, ha⟩ := hf
  obtain ⟨hm, B, t, ht, hb⟩ := hg
  exact ⟨hl.trans (hm.pull f), A.seq B, _, hs.add (hl.trans (ht.pull f)),
    fun x y => (ha x y).seq (hb (f x) y)⟩

end Fast

section

open Lane Block

variable {x y z h u v : Bits}

/-!
## Reading a single bit and scanning a stack
-/

section

@[simp] theorem store_main (x h u v : Bits) : store x h u v main = x := rfl

@[simp] theorem set_main (x h u v y : Bits) :
    Function.update (store x h u v) main y = store y h u v := by
  funext i
  cases i <;> rfl

@[simp] theorem store_keep (x h u v : Bits) : store x h u v keep = h := rfl

@[simp] theorem set_keep (x h u v y : Bits) :
    Function.update (store x h u v) keep y = store x y u v := by
  funext i
  cases i <;> rfl

@[simp] theorem store_tmp (x h u v : Bits) : store x h u v tmp = u := rfl

@[simp] theorem set_tmp (x h u v y : Bits) :
    Function.update (store x h u v) tmp y = store x h y v := by
  funext i
  cases i <;> rfl

@[simp] theorem store_aux (x h u v : Bits) : store x h u v aux = v := rfl

@[simp] theorem set_aux (x h u v y : Bits) :
    Function.update (store x h u v) aux y = store x h u y := by
  funext i
  cases i <;> rfl

def top (v : Option Bool) := v.getD false

def Block.takeBit (i : Lane) (f : Bool → Block) :=
  branch i top ((pop i).seq (f true)) ((pop i).seq (f false))

def Block.scan (i : Lane) (f : Bool → Block) := loop i Option.isSome (takeBit i f)

variable {s r t : Store} {i : Lane} {b : Bool} {f : Bool → Block}

theorem Runs.read (he : (s i).head? = some b)
    (hf : Runs (f b) (Function.update s i (s i).tail) t n) :
    Runs (takeBit i f) s t (1 + (1 + n)) := by
  cases b
  · exact Runs.right (by rw [he]; rfl) ((Runs.pop _ _).seq hf)
  · exact Runs.left (by rw [he]; rfl) ((Runs.pop _ _).seq hf)

theorem Runs.scan_nil (he : s i = []) : Runs (scan i f) s s 1 :=
  Runs.stop (by rw [he]; rfl)

theorem Runs.scan_cons (he : (s i).head? = some b)
    (hf : Runs (f b) (Function.update s i (s i).tail) r n)
    (hh : Runs (scan i f) r t m) :
    Runs (scan i f) s t (1 + (1 + (1 + n) + m)) :=
  Runs.more (by rw [he]; rfl) (Runs.read he hf) hh

end

/-!
## Moving a bit string to a second stack in linear time
-/

theorem Runs.write_main (x h u v : Bits) (b : Bool) :
    Runs (Block.push main b) (store x h u v) (store (b :: x) h u v) 1 := by
  simpa only [store_main, set_main] using Runs.push (store x h u v) main b

theorem Runs.write_keep (x h u v : Bits) (b : Bool) :
    Runs (Block.push keep b) (store x h u v) (store x (b :: h) u v) 1 := by
  simpa only [store_keep, set_keep] using Runs.push (store x h u v) keep b

theorem Runs.write_tmp (x h u v : Bits) (b : Bool) :
    Runs (Block.push tmp b) (store x h u v) (store x h (b :: u) v) 1 := by
  simpa only [store_tmp, set_tmp] using Runs.push (store x h u v) tmp b

theorem Runs.write_aux (x h u v : Bits) (b : Bool) :
    Runs (Block.push aux b) (store x h u v) (store x h u (b :: v)) 1 := by
  simpa only [store_aux, set_aux] using Runs.push (store x h u v) aux b

theorem Runs.drop_main (x h u v : Bits) (b : Bool) :
    Runs (Block.pop main) (store (b :: x) h u v) (store x h u v) 1 := by
  simpa only [store_main, set_main, List.tail_cons]
    using Runs.pop (store (b :: x) h u v) main

theorem Runs.drop_keep (x h u v : Bits) (b : Bool) :
    Runs (Block.pop keep) (store x (b :: h) u v) (store x h u v) 1 := by
  simpa only [store_keep, set_keep, List.tail_cons]
    using Runs.pop (store x (b :: h) u v) keep

def Block.move (i j : Lane) := scan i (Block.push j)

theorem Runs.transfer {i j : Lane} (hne : i ≠ j) (s : Store) :
    Runs (Block.move i j) s
      (Function.update (Function.update s i []) j ((s i).reverse ++ s j))
      (4 * (s i).length + 1) := by
  generalize he : s i = x
  induction x generalizing s with
  | nil =>
    have hs : Function.update s i [] = s := by rw [← he, Function.update_eq_self]
    rw [List.reverse_nil, List.nil_append, hs, Function.update_eq_self]
    exact Runs.scan_nil he
  | cons b x ih =>
    let r := Function.update s i x
    let t := Function.update r j (b :: r j)
    have ht : t i = x := by simp [t, r, hne]
    have hp : Runs (Block.push j b) (Function.update s i (s i).tail) t 1 := by
      rw [he, List.tail_cons]
      exact Runs.push r j b
    have h := Runs.scan_cons (i := i) (f := Block.push j) (s := s)
      (b := b) (by rw [he]; rfl) hp (ih t ht)
    have hr : Function.update t i [] =
        Function.update (Function.update s i []) j (b :: r j) := by
      unfold t r
      rw [Function.update_comm hne.symm, Function.update_idem]
    apply Runs.mono _ (by
      simp only [List.length_cons]
      omega : 1 + (1 + (1 + 1) + (4 * x.length + 1)) ≤ 4 * (b :: x).length + 1)
    simpa only [Block.move, hr, Function.update_idem, show t j = b :: s j by simp [t, r, hne.symm],
      List.reverse_cons, List.append_assoc, List.singleton_append] using h

/-!
## Tagged fields and parsing a delimited sequence
-/

section

def tag (x : Bits) : Bits := x.flatMap (fun b => [true, b])

def pair (x y : Bits) : Bits := tag x ++ false :: y

def both (a : α → Bits) (b : β → Bits) (p : α × β) := pair (a p.1) (b p.2)

@[simp] theorem pair_empty (y : Bits) : pair [] y = false :: y := rfl

@[simp] theorem pair_cons (b : Bool) (x y : Bits) :
    pair (b :: x) y = true :: b :: pair x y := rfl

@[simp] theorem pair_length (x y : Bits) :
    (pair x y).length = 2 * x.length + 1 + y.length := by
  induction x with
  | nil => simp [Nat.add_comm]
  | cons b x ih => simp only [pair_cons, List.length_cons, ih]; omega

theorem tag_rev_cons (b : Bool) (x h : Bits) :
    tag (b :: x).reverse ++ h = tag x.reverse ++ true :: b :: h := by
  simp [tag, List.flatMap_append]

def Block.each (i : Lane) (f : Bool → Block) :=
  loop i top ((pop i).seq (takeBit i f))

def Block.decode (i : Lane) (f : Bool → Block) := (each i f).seq (pop i)

variable {s r t : Store} {i : Lane} {b : Bool} {f : Bool → Block}

theorem Runs.decode_nil (he : s i = false :: h) :
    Runs (decode i f) s (Function.update s i h) (1 + 1) := by
  refine Runs.seq (u := s) (Runs.stop (by rw [he]; rfl)) ?_
  simpa only [he, List.tail_cons] using Runs.pop s i

theorem Runs.each_cons (he : s i = true :: b :: h)
    (hf : Runs (f b) (Function.update s i h) r n) (hh : Runs (each i f) r t m) :
    Runs (each i f) s t (4 + n + m) := by
  have hr : Runs (takeBit i f) (Function.update s i (s i).tail) r (1 + (1 + n)) := by
    apply Runs.read (b := b)
    · rw [Function.update_self, he]
      rfl
    · simpa only [Function.update_self, Function.update_idem, he, List.tail_cons] using hf
  rw [show 4 + n + m = 1 + (1 + (1 + (1 + n)) + m) by omega]
  exact Runs.more (by rw [he]; rfl) ((Runs.pop _ _).seq hr) hh

end

/-!
## Fixed strings, clearing, identity and constants
-/

def Block.nop := loop main (fun _ => false) (pop main)

theorem Runs.nop (s : Store) : Runs Block.nop s s 1 :=
  Runs.stop rfl

def Block.write : Bits → Block
  | [] => nop
  | b :: x => (write x).seq (push main b)

theorem Runs.prepend (y x h u v : Bits) :
    Runs (Block.write y) (store x h u v) (store (y ++ x) h u v) (y.length + 1) := by
  induction y with
  | nil => exact Runs.nop _
  | cons b y ih => exact ih.seq (Runs.write_main _ _ _ _ b)

def Block.clear := loop main Option.isSome (pop main)

theorem Runs.clear (x h u v : Bits) :
    Runs Block.clear (store x h u v) (store [] h u v) (2 * x.length + 1) := by
  induction x with
  | nil => exact Runs.stop rfl
  | cons b x ih =>
    rw [List.length_cons, show 2 * (x.length + 1) + 1 = 1 + (1 + (2 * x.length + 1)) by omega]
    exact Runs.more rfl (Runs.drop_main _ _ _ _ _) ih

theorem Fast.identity (a : α → Bits) : Fast a a id :=
  ⟨Bound.same _, Block.nop, _, Bound.const _ 1, fun _ _ => Runs.nop _⟩

theorem Fast.const {a : α → Bits} {b : β → Bits} (v : β) : Fast a b fun _ => v := by
  refine ⟨Bound.const _ _, Block.clear.seq (Block.write (b v)), _,
    (Bound.affine (length a) 2 1).add (Bound.const _ ((b v).length + 1)), ?_⟩
  intro x h
  have hh := (Runs.clear (a x) h [] []).seq (Runs.prepend (b v) _ _ _ _)
  simpa only [List.append_nil, length] using hh

/-!
## Saving one copy of the argument for each branch of a pair
-/

def Block.stamp (b : Bool) := (push keep b).seq (push keep true)

theorem Runs.stamp (x h u v : Bits) (b : Bool) :
    Runs (Block.stamp b) (store x h u v) (store x (true :: b :: h) u v) 2 :=
  (Runs.write_keep _ _ _ _ b).seq (Runs.write_keep _ _ _ _ true)

def Block.cloneBit (b : Bool) := (stamp b).seq (push tmp b)

theorem Runs.clone_aux (x h u : Bits) :
    Runs (scan main cloneBit) (store x h u [])
      (store [] (tag x.reverse ++ h) (x.reverse ++ u) []) (6 * x.length + 1) := by
  induction x generalizing h u with
  | nil => exact Runs.scan_nil rfl
  | cons b x ih =>
    rw [tag_rev_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    have hs : Runs (cloneBit b)
        (Function.update (store (b :: x) h u []) main x)
        (store x (true :: b :: h) (b :: u) []) 3 := by
      rw [set_main]
      exact (Runs.stamp _ _ _ _ _).seq (Runs.write_tmp _ _ _ _ _)
    have ht := ih (true :: b :: h) (b :: u)
    apply (Runs.scan_cons (i := main) (s := store (b :: x) h u [])
      (b := b) (f := cloneBit) rfl hs ht).mono
    rw [List.length_cons]
    omega

theorem Runs.save_aux (v x h : Bits) :
    Runs (scan aux Block.stamp) (store x h [] v)
      (store x (tag v.reverse ++ h) [] []) (5 * v.length + 1) := by
  induction v generalizing h with
  | nil => exact Runs.scan_nil rfl
  | cons b v ih =>
    rw [tag_rev_cons]
    have hs : Runs (Block.stamp b)
        (Function.update (store x h [] (b :: v)) aux v)
        (store x (true :: b :: h) [] v) 2 := by
      rw [set_aux]
      exact Runs.stamp _ _ _ _ _
    apply (Runs.scan_cons (i := aux) (s := store x h [] (b :: v))
      (b := b) (f := Block.stamp) rfl hs (ih (true :: b :: h))).mono
    rw [List.length_cons]
    omega

def Block.copy :=
  ((push keep false).seq (scan main cloneBit)).seq (move tmp main)

theorem Runs.copy (x h : Bits) :
    Runs Block.copy (store x h [] []) (store x (pair x.reverse h) [] [])
      (10 * x.length + 3) := by
  have hc := Runs.clone_aux x (false :: h) []
  rw [List.append_nil] at hc
  have hm := Runs.transfer (by decide : tmp ≠ main)
    (store [] (tag x.reverse ++ false :: h) x.reverse [])
  simp only [set_tmp, set_main, store_tmp, store_main, List.reverse_reverse,
    List.append_nil, List.length_reverse] at hm
  apply (((Runs.write_keep _ _ _ _ _).seq hc).seq hm).mono
  omega

/-!
## Reconstructing the saved field, with or without delimiters
-/

def Block.restore (g : Bool → Bits) := decode keep (fun b => Block.write (g b))

theorem Runs.restore_aux (g : Bool → Bits) (hg : ∀ b, (g b).length ≤ 2)
    (y x h u v : Bits) :
    Runs (each keep (fun b => Block.write (g b))) (store x (pair y h) u v)
      (store (y.reverse.flatMap g ++ x) (false :: h) u v) (7 * y.length + 1) := by
  induction y generalizing x with
  | nil => exact Runs.stop rfl
  | cons b y ih =>
    have hh := ih (g b ++ x)
    rw [List.reverse_cons, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    have hm : Runs (Block.write (g b))
        (Function.update (store x (pair (b :: y) h) u v) keep (pair y h))
        (store (g b ++ x) (pair y h) u v) ((g b).length + 1) := by
      rw [set_keep]
      exact Runs.prepend _ _ _ _ _
    apply (Runs.each_cons (i := keep) (s := store x (pair (b :: y) h) u v)
      (f := fun b => Block.write (g b)) (b := b) rfl hm hh).mono
    rw [List.length_cons]
    have := hg b
    omega

theorem Runs.restore (g : Bool → Bits) (hg : ∀ b, (g b).length ≤ 2)
    (y x h u v : Bits) :
    Runs (Block.restore g) (store x (pair y.reverse h) u v)
      (store (y.flatMap g ++ x) h u v) (7 * y.length + 2) := by
  have hh := Runs.restore_aux g hg y.reverse x h u v
  rw [List.reverse_reverse, List.length_reverse] at hh
  exact hh.seq (Runs.drop_keep _ _ _ _ _)

def Block.restoreRaw := restore (fun b => [b])

theorem Runs.restore_raw (y h u v : Bits) :
    Runs restoreRaw (store [] (pair y.reverse h) u v) (store y h u v)
      (7 * y.length + 2) := by
  simpa [Block.restoreRaw] using Runs.restore (fun b => [b]) (by simp) y [] h u v

def Block.join := (push main false).seq (restore (fun b => [true, b]))

theorem Runs.join (y x h : Bits) :
    Runs Block.join (store x (pair y.reverse h) [] []) (store (pair y x) h [] [])
      (1 + (7 * y.length + 2)) :=
  (Runs.write_main _ _ _ _ false).seq
    (Runs.restore (fun b => [true, b]) (by simp) y (false :: x) _ [] [])

/-!
## Polynomial-time closure under pairing
-/

def Block.exchange :=
  (((move main tmp).seq restoreRaw).seq (move tmp aux)).seq
    ((push keep false).seq (scan aux stamp))

theorem Runs.exchange (y x h : Bits) :
    Runs Block.exchange (store y (pair x.reverse h) [] []) (store x (pair y.reverse h) [] [])
      (13 * y.length + 7 * x.length + 6) := by
  have h₁ := Runs.transfer (by decide : main ≠ tmp) (store y (pair x.reverse h) [] [])
  have h₂ := Runs.transfer (by decide : tmp ≠ aux) (store x h y.reverse [])
  simp only [set_main, set_tmp, set_aux, store_main, store_tmp, store_aux,
    List.append_nil, List.reverse_reverse, List.length_reverse] at h₁ h₂
  have h₃ := (Runs.write_keep x h [] y false).seq (Runs.save_aux y x (false :: h))
  apply (((h₁.seq (Runs.restore_raw x h _ _)).seq h₂).seq h₃).mono
  omega

def Block.splitApply (P Q : Block) :=
  (((copy.seq P).seq exchange).seq Q).seq join

theorem Runs.splitApply {P Q : Block}
    (hf : ∀ h, Runs P (store x h [] []) (store y h [] []) n)
    (hg : ∀ h, Runs Q (store x h [] []) (store z h [] []) m) (h : Bits) :
    Runs (Block.splitApply P Q) (store x h [] []) (store (pair y z) h [] [])
      (17 * x.length + 20 * y.length + n + m + 12) := by
  apply (((((Runs.copy x h).seq (hf _)).seq (Runs.exchange y x h)).seq
    (hg _)).seq (Runs.join y z h)).mono
  omega

theorem Fast.pair {a : α → Bits} {b : β → Bits} {c : γ → Bits}
    {f : α → β} {g : α → γ} (hf : Fast a b f) (hg : Fast a c g) :
    Fast a (both b c) fun x => (f x, g x) := by
  obtain ⟨hl, P, s, hs, hp⟩ := hf
  obtain ⟨hm, Q, t, ht, hq⟩ := hg
  refine ⟨?_, Block.splitApply P Q, _,
    (((((Bound.const _ 17).mul (Bound.same _)).add
      ((Bound.const _ 20).mul hl)).add hs).add ht).add (Bound.const _ 12),
    fun x h => Runs.splitApply (hp x) (hq x) h⟩
  simp only [both, pair_length]
  exact (((Bound.const _ 2).mul hl).succ).add hm

end

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
