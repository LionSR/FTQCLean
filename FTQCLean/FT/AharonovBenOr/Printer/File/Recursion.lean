/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Format
import FTQCLean.FT.AharonovBenOr.Numbers.Printing.TheoremSeven

/-!
# Recursive substitution on files

Elementary list operations, replacement of gates in a file, and one full level of protection as a
polynomial-time program.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

/-!
## Widening a register in a layer, including both panels

These equations use only the syntax of replacement by a circuit
and transport of the fault labels. The two applications are
rectangles and digit expansion.
-/

section

structure Widen {Q T : Ports} (G : Alphabet Q) (K : Alphabet T) (S : Ports)
    (Z : Type → Type) where
  net : {J : Type} → {A B : Ports} → Net G J A B → Net K (Z J) (grid A S) (grid B S)
  label : {I J : Type} → (I → J) → Z I → Z J
  index : ∀ {I J A B} (u : Net G I A B) (f : I → J), net (u.index f) = (net u).index (label f)
  serial : ∀ {J A B C} (u : Net G J A B) (v : Net G J B C),
    net (u.thenDo v) = (net u).thenDo (net v)
  parallel : ∀ {J} {A B C D : Ports} (u : Net G J A B) (v : Net G J C D),
    net (u.both v) = ((net u).both (net v)).wires (splitGrid A C S) (splitGrid B D S)
  wires : ∀ {J} {A B C D : Ports} (u : Net G J A B) (i : C ≃ A) (o : D ≃ B),
    net (u.wires i o) = (net u).wires (gridMove S i) (gridMove S o)

variable {Z : Type → Type}

theorem raise_left (S : Ports) (a : C → X × A) (b : D → X × A) :
    Sum.elim (raiseTile (C := C) (X := X) (A := A) S a)
      (raiseTile (C := D) (X := X) (A := A) S b) ∘ splitGrid C D S =
    raiseTile (C := side C D) (X := X) (A := A) S (Sum.elim a b) := by
  funext i
  rcases i with ⟨j | j, k⟩ <;> rfl

theorem Widen.tiles (W : Widen G K S Z) {u : Net G I A B} {v : Net G J C D}
    {s : Finset X} {a : C → X × A} {b : D → X × B} (h : Tiling u X s v a b) :
    Tiling (W.net u) X s (W.net v)
      (raiseTile (C := C) (X := X) (A := A) S a) (raiseTile (C := D) (X := X) (A := B) S b) := by
  induction h with
  | leaf i f => rw [W.index]; exact .leaf _ _
  | side _ _ e h k =>
    rw [W.parallel]
    have hr := (h.side k e).wires (splitGrid _ _ S) (splitGrid _ _ S)
    rw [← raise_left, ← raise_left]
    exact hr
  | wires _ i o h =>
    rw [W.wires]
    exact h.wires (gridMove S i) (gridMove S o)

end

/-!
## A uniform substitution on physical circuit files
-/

section

def change (c : E → List (Token F)) (s : ℕ) : Token E → List (Token F)
  | .inl g => c g
  | .inr (i, p, q) => [.inr (i, stretch s p, stretch s q)]

def replace (c : E → List (Token F)) (s : ℕ) (l : List (Token E)) :=
  l.flatMap (change c s)

variable (c : E → List (Token F)) (s : ℕ) (l r : List (Token E))

theorem replace_gate (g : E) : replace c s [.inl g] = c g := by
  simp [replace, change]

theorem replace_serial : replace c s (l ++ r ++ [serial]) =
    replace c s l ++ replace c s r ++ [serial] := by
  simp only [replace, List.flatMap_append]
  rfl

theorem replace_adjacent : replace c s (l ++ r ++ [adjacent]) =
    replace c s l ++ replace c s r ++ [adjacent] := by
  simp only [replace, List.flatMap_append]
  rfl

theorem replace_route (p q : List ℕ) : replace c s (l ++ [permute p q]) =
    replace c s l ++ [permute (stretch s p) (stretch s q)] := by
  rw [replace, List.flatMap_append]
  rfl

theorem replace_tiles (n : ℕ) :
    replace c s (repeatFile n l) = repeatFile n (replace c s l) := by
  have h (k : ℕ) : replace c s (List.replicate k l).flatten =
      (List.replicate k (replace c s l)).flatten := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, replace, List.flatMap_append,
        ← replace, ← replace, ih, List.replicate_succ, List.flatten_cons]
  have g (k : ℕ) : replace c s (List.replicate k adjacent) = List.replicate k adjacent := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, replace, List.flatMap_cons, ← replace, ih,
        List.replicate_succ]
      rfl
  rw [repeatFile, replace, List.flatMap_append, ← replace, ← replace, h, g]
  rfl

theorem stretch_one (p : List ℕ) : stretch 1 p = p := by
  induction p with
  | nil => rfl
  | cons i p h =>
    rw [stretch, List.flatMap_cons, ← stretch, h]
    simp [digitRow]

end

/-!
## Correctness of bit-file expansion at a grid boundary
-/

section

variable {Z : Type → Type}

theorem Widen.spells (W : Widen G K S Z) (c : G.Symbol → List (Token K.Symbol))
    (hc : ∀ (J : Type) (j : J) (g : G.Symbol),
      Spells (W.net (Net.gate (G := G) j g))
        (blocksOf S (position (G.input g))) (blocksOf S (position (G.output g))) (c g))
    {u : Net G J A B} {x y l} (h : Spells u x y l) :
    Spells (W.net u) (blocksOf S x) (blocksOf S y) (replace c (Fintype.card S) l) := by
  induction h with
  | gate j g => rw [replace_gate]; exact hc _ j g
  | seq _ _ h k =>
    rw [W.serial, replace_serial]
    exact h.seq k
  | par _ _ h k =>
    rw [W.parallel, replace_adjacent]
    have hr := (h.par k).wires (splitGrid _ _ S) (splitGrid _ _ S)
    rw [← concatenate_blocks, ← concatenate_blocks]
    exact hr
  | wires _ i o h =>
    rw [W.wires]
    exact h.wires (gridMove S i) (gridMove S o)
  | numbers _ i o h =>
    rw [replace_route]
    exact h.numbers (i.stretch _) (o.stretch _)
  | tiles _ p z i o h =>
    rw [replace_tiles]
    have h₁ := i.blocks S
    have h₂ := o.blocks S
    rw [← product_blocks] at h₁ h₂
    have hr := h.tiles (W.tiles p) z h₁ h₂
    rw [product_blocks, product_blocks] at hr
    exact hr

end

/-!
## Printing every rectangle of a book
-/

section

variable (P : Book G S m)

theorem index_grow (u : Net G I A B) (f : I → J) :
    P.grow (u.index f) = (P.grow u).index (Prod.map f id) := by
  induction u with
  | gate j g =>
    rw [Net.index, Book.grow, Book.grow, indexed]
    rfl
  | thenDo u v hu hv =>
    rw [Net.index, Book.grow, Book.grow, Net.index, hu, hv]
  | both u v hu hv =>
    rw [Net.index, Book.grow, Book.grow, Net.index, Net.index, hu, hv]
  | wires u i o hu =>
    rw [Net.index, Book.grow, Book.grow, Net.index, hu]

def rectangles : Widen G G S (fun I => I × Fin m) where
  net := P.grow
  label f := Prod.map f id
  index := index_grow P
  serial _ _ := rfl
  parallel _ _ := rfl
  wires _ _ _ := rfl

def recipe (g : G.Symbol) :=
  specify (P.recipe g) ((natural_order (G.input g)).blocks S)
    ((natural_order (G.output g)).blocks S)

def growFile := replace (recipe P) (Fintype.card S)

theorem grow_file {u : Net G J A B} {x y l} (h : Spells u x y l) :
    Spells (P.grow u) (blocksOf S x) (blocksOf S y) (growFile P l) := by
  apply (rectangles P).spells (recipe P) _ h
  intro J j g
  exact (specified (P.recipe g) ((natural_order _).blocks S)
    ((natural_order _).blocks S)).index (Prod.mk j)

end

/-!
## No hidden occurrences in the output format

Copies contribute precisely one token per actual gate in each
addressed row. The other visible tokens are purely structural.
-/

theorem Tiling.length {u : Net G I A B} {v : Net G J C D} {s : Finset X}
    {a : C → X × A} {b : D → X × B} (h : Tiling u X s v a b) :
    v.events.length = s.card * u.events.length := by
  induction h with
  | leaf i t =>
    rw [Net.events_index, List.length_map, card_singleton, one_mul]
  | side _ _ e h k =>
    rw [Net.events, List.length_append, h, k, Finset.card_union_of_disjoint e, Nat.add_mul]
  | wires _ _ _ h => exact h

theorem count_replicate (n : ℕ) (l : List (Token E)) :
    count (List.replicate n l).flatten = n * count l := by
  induction n with
  | zero => rw [zero_mul]; rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, count_append, ih, Nat.succ_mul, Nat.add_comm]

theorem count_repeat (n : ℕ) (l : List (Token E)) :
    count (repeatFile n l) = n * count l := by
  have hz (k : ℕ) : count (List.replicate k (adjacent (E := E))) = 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, ← List.singleton_append, count_append, ih]
      rfl
  rw [repeatFile, count_append, count_replicate, hz, Nat.add_zero]

theorem Spells.occurrences {u : Net G J A B} {x y l} (h : Spells u x y l) :
    count l = u.events.length := by
  induction h with
  | gate => rfl
  | seq _ _ h k | par _ _ h k =>
    simp only [count_append, h, k, Net.events, List.length_append, serial, adjacent,
      count_routing, Nat.add_zero]
  | wires _ _ _ h => exact h
  | numbers _ _ _ h => rw [count_append, h, permute, count_routing, Nat.add_zero]
  | tiles _ p _ _ _ h => rw [p.length, card_univ, count_repeat, h]

theorem Spells.nonempty {u : Net G J A B} {x y l} (h : Spells u x y l) :
    l.isEmpty = false := by
  have hp := u.events_pos
  rw [← h.occurrences] at hp
  cases l
  · exact (Nat.lt_irrefl 0 hp).elim
  rfl

/-!
## Printing the loaders, the reader tail and their serial connection
-/

section

def panelFile (R : Reader G S m) (n : ℕ) :=
  repeatFile n (normalize (encode R.body))

theorem panel_file (R : Reader G S m) [Nonempty A] (e : A ↪ J)
    {x : A → ℕ} (h : Numbering (A := A) x) :
    Spells (R.panel e).net (blocksOf S x) (blocksOf S x) (panelFile R (Fintype.card A)) :=
  (ordered_file R.body).tiles (Tiling.panel R.body (fun i => Prod.mk (e i))) h
    (h.blocks _) (h.blocks _)

def tailFile (v : Terminal G J B) (y : B → ℕ) (l : List (Token G.Symbol)) : Prop :=
  match v.body with
  | none => l = []
  | some w => Spells w y y l

def endFile (P : Book G S m) (R : Reader G S m) (n : ℕ) (l : List (Token G.Symbol)) :=
  if l.isEmpty then panelFile R n else growFile P l ++ panelFile R n ++ [serial]

def finishFile (l r : List (Token E)) := if r.isEmpty then l else l ++ r ++ [serial]

variable {v : Terminal G J B} {y : B → ℕ} {l : List (Token G.Symbol)}

theorem tailFile.more [Nonempty B] (h : tailFile v y l)
    (P : Book G S m) (R : Reader G S m) (hy : Numbering (A := B) y) :
    tailFile (v.expand P R) (blocksOf S y) (endFile P R (Fintype.card B) l) := by
  rcases v with ⟨_ | w, e⟩
  · change l = [] at h
    subst l
    exact panel_file R e hy
  change Spells w y y l at h
  rw [endFile, h.nonempty, ite_eq_right (by decide : ¬ false = true)]
  exact (grow_file P h).seq (panel_file R e hy)

theorem tailFile.close {u : Net G J A B} {x a} (h : tailFile v y l) (hu : Spells u x y a) :
    Spells (v.finish u) x y (finishFile a l) := by
  rcases v with ⟨_ | w, e⟩
  · change l = [] at h
    subst l
    exact hu
  change Spells w y y l at h
  rw [finishFile, h.nonempty, ite_eq_right (by decide : ¬ false = true)]
  exact hu.seq h

end

/-!
## The protected computation as a finite recursion on files

Maintain the input and output widths, the whole front including
all input panels, and the decoder suffix. One pass updates both
halves and pays for a complete copy of each new panel.
-/

section

abbrev Buffer (E : Type) := (ℕ × ℕ) × List (Token E) × List (Token E)

def regionOrder (S : Ports) : (r : ℕ) → {A : Ports} → (A → ℕ) → (region S r A → ℕ)
  | 0, _, x => x
  | r + 1, _, x => regionOrder S r (blocksOf S x)

theorem Numbering.region {x : A → ℕ} (h : Numbering (A := A) x) (S : Ports) (r : ℕ) :
    Numbering (A := LevelReduction.region S r A) (regionOrder S r x) := by
  induction r generalizing A with
  | zero => exact h
  | succ r ih => exact ih (h.blocks S)

variable (P : Book G S m) (F R : Reader G S m)

def pass (b : Buffer G.Symbol) : Buffer G.Symbol :=
  ((b.1.1 * Fintype.card S, b.1.2 * Fintype.card S),
    panelFile F b.1.1 ++ growFile P b.2.1 ++ [serial], endFile P R b.1.2 b.2.2)

def completeBuffer (b : Buffer E) := finishFile b.2.1 b.2.2

def protect (r n k : ℕ) (l : List (Token G.Symbol)) :=
  completeBuffer ((pass P F R)^[r] ((n, k), l, []))

variable [Nonempty S] [Nonempty A] [Nonempty B]

theorem execute_file {u : Net G J A B} {v : Terminal G J B} {x y l k}
    (e : A ↪ J) (h : Spells u x y l) (g : tailFile v y k) (r : ℕ) :
    Spells ((v.compile P R r).finish (Entrance.compile P F r e u))
      (regionOrder S r x) (regionOrder S r y)
      (completeBuffer ((pass P F R)^[r] ((Fintype.card A, Fintype.card B), l, k))) := by
  induction r generalizing J A B l k with
  | zero => exact g.close h
  | succ r ih =>
    have ht := (panel_file F e h.numbered.1).seq (grow_file P h)
    have hu := ih (F.below e) ht (g.more P R h.numbered.2)
    rw [grid_card, grid_card] at hu
    rw [Function.iterate_succ_apply]
    exact hu

theorem protect_file {u : Net G J A B} {x y l} [DecidableEq J]
    (h : Spells u x y l) (r : ℕ) :
    Spells (Entrance.physical P F R r u)
      (regionOrder S r x) (regionOrder S r y)
      (protect P F R r (Fintype.card A) (Fintype.card B) l) := by
  have hu : Spells (Entrance.front u) x y l := h.index _
  have ht : tailFile (Terminal.root G (Entrance.final J A B)) y [] := rfl
  have he := execute_file P F R (Entrance.initial J A B) hu ht r
  have he' := he.index (address m r ((J ⊕ A) ⊕ B))
  exact he'.index (Entrance.addressed P F R r u).enumerate

end

section

variable {a : E → Bits} {b : F → Bits}

/-!
## Elementary list operations on the four Boolean stacks
-/

theorem single_fast {f : E → F} (hf : Fast a b f) :
    Fast a (lists b) fun x => [f x] :=
  Fast₂.cons.comp hf (Fast.const [])

theorem empty_fast (a : E → Bits) : Fast (lists a) flag List.isEmpty := by
  apply (Fast.isZero.comp (Fast.list_length a)).of_eq
  intro l
  cases l <;> rfl

theorem concat_size (a : E → Bits) (l : List E) (n : ℕ) :
    (lists a (List.replicate n l).flatten).length ≤ n * (lists a l).length + 1 := by
  induction n with
  | zero => rw [Nat.zero_mul]; exact le_rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, Nat.succ_mul]
    refine (append_size _ _ _).trans ?_
    omega

theorem concat_fast (a : E → Bits) (l : List E) :
    Fast unary (lists a) fun n => (List.replicate n l).flatten := by
  have h := Fast.identity unary
  have ht := (h.unary_bound.mul (Bound.const _ (lists a l).length)).succ
  have hf : Fast (lists a) (lists a) (fun k => l ++ k) :=
    Fast₂.append.comp (Fast.const l) (Fast.identity _)
  refine Fast.iterate (s := fun _ i => (List.replicate i l).flatten)
    h (Fast.const []) hf ?_ ht ?_
  · intro _ i _
    rw [List.replicate_succ, List.flatten_cons]
  exact fun _ i hi => (concat_size _ _ i).trans
    (Nat.succ_le_succ (Nat.mul_le_mul_right _ hi))

theorem fixed_copies (a : E → Bits) (x : E) :
    Fast unary (lists a) (fun n => List.replicate n x) := by
  apply (concat_fast a [x]).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, List.replicate_succ]
    rfl

theorem repeat_fast (a : E → Bits) (l : List (Token E)) :
    Fast unary (file a) fun n => repeatFile n l :=
  Fast₂.append.comp (concat_fast _ l) ((fixed_copies _ adjacent).comp Fast.pred)

theorem serial_fast (a : E → Bits) :
    Fast₂ (file a) (file a) (file a) (fun x y => x ++ y ++ [serial]) :=
  Fast₂.append.comp (Fast₂.append.comp Fast.fst Fast.snd) (Fast.const _)

theorem normalize_fast (a : E → Bits) : Fast (file a) (file a) normalize := by
  have h : Fast routeCode flag (fun r => decide (r.1 = 1)) :=
    Fast₂.eq.comp Fast.fst (Fast.const 1)
  have hp : Fast routeCode (file a) (fun r => [adjacent, permute r.2.1 r.2.2]) :=
    Fast₂.cons.comp (Fast.const _)
      (single_fast ((Fast.inr routeCode).comp ((Fast.const 2).pair Fast.snd)))
  have hq : Fast routeCode (file a) (fun r => [.inr r]) := single_fast (Fast.inr routeCode)
  have ht : Fast (tokenCode a) (file a) normalizeToken := by
    apply ((single_fast (Fast.inl a)).sum (h.cond hp hq)).of_eq
    rintro (g | ⟨i, p, q⟩)
    · rfl
    simp [normalizeToken]
  exact (Fast.identity (file a)).flatMap (ht.comp Fast.snd)

/-!
## Polynomial bit time for changing every route and every gate
-/

theorem row_fast (s : ℕ) : Fast unary (lists unary) (digitRow s) := by
  have h : Fast₂ unary unary unary fun i j => i * s + j :=
    Fast₂.add.comp (Fast₂.mul.comp Fast.fst (Fast.const s)) Fast.snd
  exact (Fast.const (List.range s)).map h

theorem stretch_fast (s : ℕ) : Fast (lists unary) (lists unary) (stretch s) :=
  (Fast.identity _).flatMap ((row_fast s).comp Fast.snd)

theorem route_fast (b : F → Bits) (s : ℕ) :
    Fast routeCode (file b) fun p => [.inr (p.1, stretch s p.2.1, stretch s p.2.2)] := by
  have hp := stretch_fast s
  have hr : Fast routeCode routeCode fun p => (p.1, stretch s p.2.1, stretch s p.2.2) :=
    Fast.fst.pair ((hp.comp (Fast.fst.comp Fast.snd)).pair (hp.comp (Fast.snd.comp Fast.snd)))
  exact single_fast ((Fast.inr routeCode).comp hr)

theorem replace_fast {c : E → List (Token F)} (h : Fast a (file b) c) (s : ℕ) :
    Fast (file a) (file b) (replace c s) := by
  have ht : Fast (tokenCode a) (file b) (change c s) := by
    apply (h.sum (route_fast _ s)).of_eq
    rintro (g | ⟨i, p, q⟩) <;> rfl
  exact (Fast.identity (file a)).flatMap (ht.comp Fast.snd)

theorem replace_time {c : E → ℕ → List (Token F)} (h : Fast₂ a unary (file b) c) (s : ℕ) :
    Fast₂ unary (file a) (file b) (fun k => replace (fun g => c g k) s) := by
  have hr : Fast₂ routeCode unary (file b)
      (fun p _ => [.inr (p.1, stretch s p.2.1, stretch s p.2.2)]) :=
    (route_fast b s).comp Fast.fst
  have ht : Fast₂ (tokenCode a) unary (file b)
      (fun t k => change (fun g => c g k) s t) := by
    apply (Fast₂.cases h hr).of_eq
    rintro (g | ⟨i, p, q⟩) k <;> rfl
  apply Fast₂.mk
  exact Fast.snd.flatMap (ht.comp Fast.snd (Fast.fst.comp Fast.fst))

theorem fixed_gate (e : E ≃ Fin n) (b : F → Bits) (c : E → List (Token F)) :
    Fast (symbol e) (file b) c := by
  have h := Fast.fixed (fun i => c (e.symm i)) (file b)
  apply (h.change_input (g := e) (c := symbol e) (fun _ => rfl)).of_eq
  intro i
  rw [Equiv.symm_apply_apply]

end

/-!
## The full level transition is implemented by a fixed finite program
-/

section

def memory (a : E → Bits) := both (both unary unary) (both (file a) (file a))

theorem buffer_inj {a : E → Bits} (h : Function.Injective a) :
    Function.Injective (memory a) :=
  both_inj (both_inj unary_inj unary_inj) (both_inj (file_inj h) (file_inj h))

theorem complete_fast (a : E → Bits) : Fast (memory a) (file a) completeBuffer :=
  ((empty_fast _).comp (Fast.snd.comp Fast.snd)).cond
    (Fast.fst.comp Fast.snd)
    ((serial_fast a).comp (Fast.fst.comp Fast.snd) (Fast.snd.comp Fast.snd))

variable (P : Book G S m) (F R : Reader G S m) (e : G.Symbol ≃ Fin n)

theorem panel_fast (R : Reader G S m) (a : G.Symbol → Bits) :
    Fast unary (file a) (panelFile R) :=
  repeat_fast _ _

theorem grow_fast :
    Fast (file (symbol e)) (file (symbol e)) (growFile P) :=
  replace_fast (fixed_gate e _ (recipe P)) _

theorem end_fast :
    Fast₂ unary (file (symbol e)) (file (symbol e)) (endFile P R) := by
  have h := panel_fast R (symbol e)
  exact ((empty_fast _).comp Fast.snd).cond (h.comp Fast.fst)
    ((serial_fast _).comp ((grow_fast P e).comp Fast.snd) (h.comp Fast.fst))

theorem pass_fast : Fast (memory (symbol e)) (memory (symbol e)) (pass P F R) := by
  let a := symbol e
  have hl : Fast (memory a) unary (fun b => b.1.1) := Fast.fst.comp Fast.fst
  have hr : Fast (memory a) unary (fun b => b.1.2) := Fast.snd.comp Fast.fst
  have ht : Fast (memory a) unary (fun _ => Fintype.card S) := Fast.const _
  have hp := ((Fast₂.mul.comp hl ht).pair (Fast₂.mul.comp hr ht))
  have hu := (serial_fast a).comp ((panel_fast F a).comp hl)
    ((grow_fast P e).comp (Fast.fst.comp Fast.snd))
  have hv := (end_fast P R e).comp hr (Fast.snd.comp Fast.snd)
  exact hp.pair (hu.pair hv)

end

/-!
## Preserving the ordered file under substitution of timed hardware
-/

section

variable (Y : Implementation G H m)

theorem index_expand (u : Net G I A B) (f : I → J) :
    Y.expand (u.index f) = (Y.expand u).index (Prod.map f id) := by
  induction u with
  | gate j g =>
    rw [Net.index, Implementation.expand, Implementation.expand, indexed]
    rfl
  | thenDo u v hu hv | both u v hu hv =>
    rw [Net.index, Implementation.expand, Implementation.expand, Net.index, hu, hv]
  | wires u i o hu =>
    rw [Net.index, Implementation.expand, Implementation.expand, Net.index, hu]

theorem Tiling.expand {u : Net G I A B} {v : Net G J C D} {s : Finset X}
    {a : C → X × A} {b : D → X × B} (h : Tiling u X s v a b) :
    Tiling (Y.expand u) X s (Y.expand v) a b := by
  induction h with
  | leaf i t => rw [index_expand]; exact .leaf _ _
  | side _ _ e h k => exact h.side k e
  | wires _ i o h => exact h.wires i o

def bodyFile (g : G.Symbol) := normalize (encode (Y.body g))

def expandFile := replace (bodyFile Y) 1

theorem expand_file {u : Net G J A B} {x y l} (h : Spells u x y l) :
    Spells (Y.expand u) x y (expandFile Y l) := by
  unfold expandFile
  induction h with
  | gate j g =>
    rw [replace_gate]
    exact (ordered_file (Y.body g)).index (Prod.mk j)
  | seq _ _ h k =>
    rw [replace_serial]
    exact h.seq k
  | par _ _ h k =>
    rw [replace_adjacent]
    exact h.par k
  | wires _ i o h => exact h.wires i o
  | numbers _ i o h =>
    rw [replace_route, stretch_one, stretch_one]
    exact h.numbers i o
  | tiles _ p z i o h =>
    rw [replace_tiles]
    exact h.tiles (p.expand Y) z i o

end

/-!
## Printing digit adapters on the two circuit boundaries
-/

section

theorem index_unroll {N : Alphabet (words S T)} (u : Net N I A B) (f : I → J) :
    (u.index f).unroll = u.unroll.index f := by
  induction u with
  | gate => rfl
  | thenDo u v hu hv =>
    rw [Net.index, Net.unroll, Net.unroll, Net.index, hu, hv]
  | both u v hu hv =>
    rw [Net.index, Net.unroll, Net.unroll, Net.index, Net.index, hu, hv]
  | wires u i o hu =>
    rw [Net.index, Net.unroll, Net.unroll, Net.index, hu]

variable (a : Adapter Q (words S T))

def digits (G : Alphabet Q) : Widen G (a.gates G) S id where
  net := a.expand
  label f := f
  index u f := by
    rw [Adapter.expand, Adapter.expand, Net.guard_index, index_unroll]
    rfl
  serial _ _ := rfl
  parallel _ _ := rfl
  wires _ _ _ := rfl

def digitGate (G : Alphabet Q) (g : G.Symbol) :=
  specify (Net.gate (G := a.gates G) () g) ((natural_order (G.input g)).blocks S)
    ((natural_order (G.output g)).blocks S)

def digitFile (G : Alphabet Q) := replace (digitGate a G) (Fintype.card S)

theorem digit_file {u : Net G J A B} {x y l} (h : Spells u x y l) :
    Spells (a.expand u) (blocksOf S x) (blocksOf S y) (digitFile a G l) := by
  apply (digits a G).spells (digitGate a G) _ h
  intro J j g
  exact specified (Net.gate (G := a.gates G) j g) ((natural_order (G.input g)).blocks S)
    ((natural_order (G.output g)).blocks S)

end

/-!
## Finite bit programs for the installation and the approximation steps
-/

theorem digits_fast (a : Adapter Q (words S T)) (G : Alphabet Q)
    (e : G.Symbol ≃ Fin n) :
    Fast (file (symbol e)) (file (symbol e)) (digitFile a G) :=
  replace_fast (fixed_gate e (symbol e) (digitGate a G)) _

theorem expand_fast (Y : Implementation G H m) (e : G.Symbol ≃ Fin n)
    (b : H.Symbol → Bits) : Fast (file (symbol e)) (file b) (expandFile Y) :=
  replace_fast (fixed_gate e b (bodyFile Y)) _

theorem Bank.expand_fast (R : Bank G H w d) (e : G.Symbol ≃ Fin n) (b : H.Symbol → Bits) :
    Fast₂ unary (file (symbol e)) (file b) (fun k => expandFile (R.impl k)) := by
  have h : Fast₂ (symbol e) unary (file b) (fun g k => bodyFile (R.impl k) g) :=
    (normalize_fast _).comp (R.body_fast e b)
  exact replace_time h 1

abbrev Request (E : Type) := (ℕ × ℕ × ℕ) × List (Token E)

def input (a : E → Bits) : Request E → Bits :=
  both (both unary (both unary unary)) (file a)

def query (u : Net G J A B) (k : ℕ) : Request G.Symbol :=
  ((k, Fintype.card A, Fintype.card B), encode u)

theorem input_inj {a : E → Bits} (h : Function.Injective a) :
    Function.Injective (input a) :=
  both_inj (both_inj unary_inj (both_inj unary_inj unary_inj)) (file_inj h)

theorem query_length (u : Net G J A B) (k : ℕ) (a : G.Symbol → Bits) :
    (input a (query u k)).length =
      4 * k + 4 * Fintype.card A + 2 * Fintype.card B + (file a (encode u)).length + 5 := by
  simp only [input, query, both, pair_length, unary_length]
  omega

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
