/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.BlossomPotential
import FTQCLean.ForMathlib.Computability.Costed

/-!
# Edmonds' algorithm with explicit data structures: the state

The step relation `Edmonds.Blossom.Step` of Algorithm 17.6 (Gottesman, *Surviving as a Quantum
Computer in a Classical World*, 2026 draft, §17.2.2) leaves every choice open and stores no
search structure. This file sets up the state of an implementation of it with the data
structures of the standard cubic implementation (Lawler, *Combinatorial Optimization*, Ch. 6;
Gabow's thesis): the matching as a partner array, for every vertex the stack of blossoms
containing it, for every tree node the edge to its parent, and the slack arrays — for every
vertex outside the outer part a least-slack edge to it, for every outer node and outer vertex a
least-slack edge between them, and for every outer node a least-slack edge to another outer
node.

## Main definitions

* `Edmonds.Blossom.Impl.IsArg`, `pick`, `argminL`: least elements, maintained by folds.
* `Edmonds.Blossom.Impl.Conc`: the state of the implementation; `Conc.abs` is the state of
  Algorithm 17.6 it represents.
* `Edmonds.Blossom.Impl.Rel`: the invariants relating the arrays to the represented state.
* `Edmonds.Blossom.Impl.pickC`, `argminLC`, `foldOptC`, `lminC`, `mateOfC`, `Conc.slkC`: the
  least elements and slacks computed with their operation count (see the cost model below).

## Cost model

The operations of the implementation are written in `Costed`, from elementary operations
(`Costed.op`, one operation each) and passes over lists, in which each element costs one
operation besides the computation done on it (`Costed.foldlC`, `Costed.findC`,
`Costed.filterC`, `Costed.tab`). The elementary operations are: a read or a write of an entry of
one of the arrays of `Conc` (a vertex-indexed array has a slot for each vertex, a node-indexed
array one for each node, and the arrays of a cycle one for each position on it); a read of the
label of a node (whether it is a blossom, a surface, outer or inner node); a read of the
adjacency or the weight matrix of the graph, or of the `n × n` membership matrix of a matching
built in a step; an arithmetic operation or a comparison of numbers; and an equality test of
vertices or of nodes. A node is named by an identifier; here the identifier is its vertex set.
Updating an array in place at a finite set of entries costs one write for each besides the
computation of the new entries (`Costed.patch`), and changing the labels of a finite set of nodes
costs one write for each (`Costed.union`, `Costed.sdiff`). A test whether a vertex lies in a node
scans the node (`Costed.mem`). The cost of an operation is the count its code produces.
-/

namespace Edmonds

namespace Blossom

namespace Impl

open Finset

/-! ### Least elements -/

section Arg

variable {α β γ : Type*}

/-- `o` is a least element of `P` for `f`, or `none` when `P` is empty. -/
def IsArg (o : Option α) (P : α → Prop) (f : α → ℚ) : Prop :=
  match o with
  | none => ∀ a, ¬ P a
  | some a => P a ∧ ∀ b, P b → f a ≤ f b

/-- The better of a current least element and a new candidate (two comparisons). -/
def pick (f : α → ℚ) (o : Option α) (a : α) : Option α :=
  match o with
  | none => some a
  | some b => if f a < f b then some a else some b

/-- Fold the candidates of `l` satisfying `Q` into a current least element. -/
def argminL (l : List α) (Q : α → Prop) [DecidablePred Q] (f : α → ℚ) (o : Option α) :
    Option α :=
  l.foldl (fun o a => if Q a then pick f o a else o) o

theorem isArg_none {P : α → Prop} {f : α → ℚ} : IsArg none P f ↔ ∀ a, ¬ P a := Iff.rfl

theorem isArg_some {P : α → Prop} {f : α → ℚ} {a : α} :
    IsArg (some a) P f ↔ P a ∧ ∀ b, P b → f a ≤ f b := Iff.rfl

theorem IsArg.congr {o : Option α} {P P' : α → Prop} {f : α → ℚ} (h : IsArg o P f)
    (hP : ∀ a, P a ↔ P' a) : IsArg o P' f := by
  cases o with
  | none => exact fun a ha => h a ((hP a).mpr ha)
  | some a => exact ⟨(hP a).mp h.1, fun b hb => h.2 b ((hP b).mpr hb)⟩

theorem IsArg.shift {o : Option α} {P : α → Prop} {f g : α → ℚ} (h : IsArg o P f) (δ : ℚ)
    (hg : ∀ a, P a → g a = f a + δ) : IsArg o P g := by
  cases o with
  | none => exact h
  | some a =>
    refine ⟨h.1, fun b hb => ?_⟩
    rw [hg a h.1, hg b hb]
    linarith [h.2 b hb]

theorem IsArg.congr_fun {o : Option α} {P : α → Prop} {f g : α → ℚ} (h : IsArg o P f)
    (hg : ∀ a, P a → g a = f a) : IsArg o P g :=
  h.shift 0 fun a ha => by rw [hg a ha, add_zero]

theorem IsArg.mem {o : Option α} {P : α → Prop} {f : α → ℚ} (h : IsArg o P f) {a : α}
    (ha : o = some a) : P a := by
  subst ha; exact h.1

theorem IsArg.le {o : Option α} {P : α → Prop} {f : α → ℚ} (h : IsArg o P f) {a : α}
    (ha : o = some a) {b : α} (hb : P b) : f a ≤ f b := by
  subst ha; exact h.2 b hb

theorem IsArg.isSome {o : Option α} {P : α → Prop} {f : α → ℚ} (h : IsArg o P f) {b : α}
    (hb : P b) : ∃ a, o = some a := by
  cases o with
  | none => exact absurd hb (h b)
  | some a => exact ⟨a, rfl⟩

theorem isArg_pick {o : Option α} {P : α → Prop} {f : α → ℚ} (h : IsArg o P f) (a : α) :
    IsArg (pick f o a) (fun b => P b ∨ b = a) f := by
  cases o with
  | none =>
    refine ⟨Or.inr rfl, fun b hb => ?_⟩
    rcases hb with hb | rfl
    · exact absurd hb (h b)
    · exact le_rfl
  | some c =>
    simp only [pick]
    split_ifs with hlt
    · refine ⟨Or.inr rfl, fun b hb => ?_⟩
      rcases hb with hb | rfl
      · linarith [h.2 b hb]
      · exact le_rfl
    · refine ⟨Or.inl h.1, fun b hb => ?_⟩
      rcases hb with hb | rfl
      · exact h.2 b hb
      · linarith

theorem isArg_argminL {o : Option α} {P : α → Prop} {f : α → ℚ} (h : IsArg o P f)
    (l : List α) (Q : α → Prop) [DecidablePred Q] :
    IsArg (argminL l Q f o) (fun b => P b ∨ (b ∈ l ∧ Q b)) f := by
  induction l generalizing o P with
  | nil => exact h.congr fun b => by simp
  | cons a l ih =>
    simp only [argminL, List.foldl_cons]
    split_ifs with hQ
    · refine (ih (isArg_pick h a)).congr fun b => ?_
      simp only [List.mem_cons]
      constructor
      · rintro ((hb | rfl) | ⟨hb, hQb⟩)
        · exact Or.inl hb
        · exact Or.inr ⟨Or.inl rfl, hQ⟩
        · exact Or.inr ⟨Or.inr hb, hQb⟩
      · rintro (hb | ⟨rfl | hb, hQb⟩)
        · exact Or.inl (Or.inl hb)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨hb, hQb⟩
    · refine (ih h).congr fun b => ?_
      simp only [List.mem_cons]
      constructor
      · rintro (hb | ⟨hb, hQb⟩)
        · exact Or.inl hb
        · exact Or.inr ⟨Or.inr hb, hQb⟩
      · rintro (hb | ⟨rfl | hb, hQb⟩)
        · exact Or.inl hb
        · exact absurd hQb hQ
        · exact Or.inr ⟨hb, hQb⟩

/-- A least element over a list, from scratch. -/
theorem isArg_argminL_none {f : α → ℚ} (l : List α) (Q : α → Prop) [DecidablePred Q]
    {P : α → Prop} (hP : ∀ b, P b ↔ b ∈ l ∧ Q b) : IsArg (argminL l Q f none) P f :=
  (isArg_argminL (o := none) (P := fun _ => False) (f := f) (isArg_none.mpr fun _ h => h) l
    Q).congr fun b => by simp [hP]

/-- Extending the candidate set by elements each dominated by an old candidate keeps a least
element. -/
theorem IsArg.mono {o : Option α} {P P' : α → Prop} {f : α → ℚ} (h : IsArg o P f)
    (hPP : ∀ a, P a → P' a) (hdom : ∀ b, P' b → ∃ a, P a ∧ f a ≤ f b) : IsArg o P' f := by
  cases o with
  | none =>
    intro b hb
    obtain ⟨a, ha, -⟩ := hdom b hb
    exact h a ha
  | some a =>
    refine ⟨hPP a h.1, fun b hb => ?_⟩
    obtain ⟨a', ha', hle⟩ := hdom b hb
    exact (h.2 a' ha').trans hle

/-- Fold the least elements `g k` of a family of candidate sets, transported by `h k`, into a
current least element. -/
def foldOpt {κ : Type*} (l : List κ) (R : κ → Prop) [DecidablePred R] (g : κ → Option α)
    (h : κ → α → β) (f : β → ℚ) (o : Option β) : Option β :=
  l.foldl (fun o k => if R k then (match g k with
    | none => o
    | some a => pick f o (h k a)) else o) o

theorem isArg_foldOpt {κ : Type*} {o : Option β} {P : β → Prop} {f : β → ℚ}
    (hP : IsArg o P f) (l : List κ) (R : κ → Prop) [DecidablePred R] {g : κ → Option α}
    {h : κ → α → β} {Q : κ → α → Prop}
    (hg : ∀ k ∈ l, R k → IsArg (g k) (Q k) fun a => f (h k a)) :
    IsArg (foldOpt l R g h f o) (fun p => P p ∨ ∃ k ∈ l, R k ∧ ∃ a, Q k a ∧ h k a = p) f := by
  induction l generalizing o P with
  | nil => exact hP.congr fun p => by simp
  | cons k l ih =>
    simp only [foldOpt, List.foldl_cons]
    have hg' : ∀ k' ∈ l, R k' → IsArg (g k') (Q k') fun a => f (h k' a) :=
      fun k' hk' => hg k' (List.mem_cons_of_mem _ hk')
    split_ifs with hR
    · have hk := hg k List.mem_cons_self hR
      cases hgk : g k with
      | none =>
        rw [hgk] at hk
        refine (ih hP hg').congr fun p => ?_
        constructor
        · rintro (hp | ⟨k', hk', hR', a, hQ, rfl⟩)
          · exact Or.inl hp
          · exact Or.inr ⟨k', List.mem_cons_of_mem _ hk', hR', a, hQ, rfl⟩
        · rintro (hp | ⟨k', hk', hR', a, hQ, rfl⟩)
          · exact Or.inl hp
          · rcases List.mem_cons.mp hk' with rfl | hk'
            · exact absurd hQ (hk a)
            · exact Or.inr ⟨k', hk', hR', a, hQ, rfl⟩
      | some a =>
        rw [hgk] at hk
        have h1 := isArg_pick hP (h k a)
        have h2 : IsArg (pick f o (h k a)) (fun p => P p ∨ ∃ a', Q k a' ∧ h k a' = p) f :=
          h1.mono (fun p hp => by
            rcases hp with hp | rfl
            · exact Or.inl hp
            · exact Or.inr ⟨a, hk.1, rfl⟩) fun p hp => by
            rcases hp with hp | ⟨a', hQ, rfl⟩
            · exact ⟨p, Or.inl hp, le_rfl⟩
            · exact ⟨h k a, Or.inr rfl, hk.2 a' hQ⟩
        refine ((ih h2 hg').congr fun p => ?_)
        constructor
        · rintro ((hp | ⟨a', hQ, rfl⟩) | ⟨k', hk', hR', a', hQ, rfl⟩)
          · exact Or.inl hp
          · exact Or.inr ⟨k, List.mem_cons_self, hR, a', hQ, rfl⟩
          · exact Or.inr ⟨k', List.mem_cons_of_mem _ hk', hR', a', hQ, rfl⟩
        · rintro (hp | ⟨k', hk', hR', a', hQ, rfl⟩)
          · exact Or.inl (Or.inl hp)
          · rcases List.mem_cons.mp hk' with rfl | hk'
            · exact Or.inl (Or.inr ⟨a', hQ, rfl⟩)
            · exact Or.inr ⟨k', hk', hR', a', hQ, rfl⟩
    · refine (ih hP hg').congr fun p => ?_
      constructor
      · rintro (hp | ⟨k', hk', hR', a, hQ, rfl⟩)
        · exact Or.inl hp
        · exact Or.inr ⟨k', List.mem_cons_of_mem _ hk', hR', a, hQ, rfl⟩
      · rintro (hp | ⟨k', hk', hR', a, hQ, rfl⟩)
        · exact Or.inl hp
        · rcases List.mem_cons.mp hk' with rfl | hk'
          · exact absurd hR' hR
          · exact Or.inr ⟨k', hk', hR', a, hQ, rfl⟩

/-- A fold that overwrites its accumulator at the elements satisfying `P`, all equal to `a₀`,
keeps the value at `a₀`. -/
theorem foldl_ite_const (l : List α) (P : α → Prop) [DecidablePred P] (g : α → γ) {a₀ : α}
    (huniq : ∀ a ∈ l, P a → a = a₀) :
    l.foldl (fun acc a => if P a then g a else acc) (g a₀) = g a₀ := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    have : (if P a then g a else g a₀) = g a₀ := by
      split_ifs with h
      · rw [huniq a List.mem_cons_self h]
      · rfl
    rw [this]
    exact ih fun a' ha' => huniq a' (List.mem_cons_of_mem _ ha')

/-- A fold that overwrites its accumulator at the elements satisfying `P` ends with the value at
the only such element. -/
theorem foldl_ite_unique (l : List α) (P : α → Prop) [DecidablePred P] (g : α → γ) (b : γ)
    {a₀ : α} (ha₀ : a₀ ∈ l) (hP : P a₀) (huniq : ∀ a ∈ l, P a → a = a₀) :
    l.foldl (fun acc a => if P a then g a else acc) b = g a₀ := by
  induction l generalizing b with
  | nil => simp at ha₀
  | cons a l ih =>
    simp only [List.foldl_cons]
    have huniq' : ∀ a' ∈ l, P a' → a' = a₀ := fun a' ha' => huniq a' (List.mem_cons_of_mem _ ha')
    by_cases ha : P a
    · have := huniq a List.mem_cons_self ha
      subst this
      simp only [ha, ite_true]
      exact foldl_ite_const l P g huniq'
    · simp only [ha, ite_false]
      have hal : a₀ ∈ l := by
        rcases List.mem_cons.mp ha₀ with h | h
        · exact absurd (h ▸ hP) ha
        · exact h
      exact ih b hal huniq'

/-- A fold that overwrites its accumulator at the elements satisfying `P` leaves it unchanged
when there is none. -/
theorem foldl_ite_none (l : List α) (P : α → Prop) [DecidablePred P] (g : α → γ) (b : γ)
    (hP : ∀ a ∈ l, ¬ P a) : l.foldl (fun acc a => if P a then g a else acc) b = b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons, hP a List.mem_cons_self, ite_false]
    exact ih b fun a' ha' => hP a' (List.mem_cons_of_mem _ ha')

/-- Sequential writes into an array, read at one index: the entry at `x` sees exactly the writes
addressed to `x`. -/
theorem foldl_update_apply [DecidableEq β] (l : List α) (Q : α → Prop) [DecidablePred Q]
    (k : α → β) (h : γ → α → γ) (g : β → γ) (x : β) :
    (l.foldl (fun g a => if Q a then Function.update g (k a) (h (g (k a)) a) else g) g) x =
      l.foldl (fun acc a => if Q a ∧ k a = x then h acc a else acc) (g x) := by
  induction l generalizing g with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [ih]
    congr 1
    by_cases hQ : Q a
    · by_cases hk : k a = x
      · subst hk; simp [hQ]
      · simp [hQ, hk, Function.update_of_ne (Ne.symm hk)]
    · simp [hQ]

/-- One step of a running minimum of a partial function (one comparison). -/
def ominStep (f : α → Option ℚ) (o : Option ℚ) (a : α) : Option ℚ :=
  match o, f a with
  | none, q => q
  | some p, none => some p
  | some p, some q => some (min p q)

/-- The least value of a partial function over a list. -/
def lmin (l : List α) (f : α → Option ℚ) (o : Option ℚ) : Option ℚ := l.foldl (ominStep f) o

theorem ominStep_spec (f : α → Option ℚ) (o : Option ℚ) (a : α) :
    (∀ m, ominStep f o a = some m → o = some m ∨ f a = some m) ∧
      (∀ p, o = some p → ∃ m, ominStep f o a = some m ∧ m ≤ p) ∧
      ∀ q, f a = some q → ∃ m, ominStep f o a = some m ∧ m ≤ q := by
  unfold ominStep
  cases o with
  | none =>
    cases f a with
    | none => simp
    | some q => simp
  | some p =>
    cases f a with
    | none => simp
    | some q =>
      refine ⟨fun m hm => ?_, fun p' hp => ?_, fun q' hq => ?_⟩
      · simp only [Option.some.injEq] at hm ⊢
        rcases min_choice p q with h | h <;> rw [h] at hm <;> simp [hm]
      · simp only [Option.some.injEq] at hp ⊢; subst hp; exact ⟨_, rfl, min_le_left _ _⟩
      · simp only [Option.some.injEq] at hq ⊢; subst hq; exact ⟨_, rfl, min_le_right _ _⟩

theorem lmin_spec (l : List α) (f : α → Option ℚ) (o : Option ℚ) :
    (∀ m, lmin l f o = some m → o = some m ∨ ∃ a ∈ l, f a = some m) ∧
      (∀ p, o = some p → ∃ m, lmin l f o = some m ∧ m ≤ p) ∧
      ∀ a ∈ l, ∀ q, f a = some q → ∃ m, lmin l f o = some m ∧ m ≤ q := by
  induction l generalizing o with
  | nil =>
    refine ⟨fun m h => Or.inl h, fun p h => ⟨p, h, le_rfl⟩, fun a ha => absurd ha (by simp)⟩
  | cons a l ih =>
    obtain ⟨h1, h2, h3⟩ := ih (ominStep f o a)
    obtain ⟨s1, s2, s3⟩ := ominStep_spec f o a
    simp only [lmin, List.foldl_cons] at h1 h2 h3 ⊢
    refine ⟨fun m hm => ?_, fun p hp => ?_, fun b hb q hq => ?_⟩
    · rcases h1 m hm with h | ⟨b, hb, hfb⟩
      · rcases s1 m h with h' | h'
        · exact Or.inl h'
        · exact Or.inr ⟨a, List.mem_cons_self, h'⟩
      · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hfb⟩
    · obtain ⟨m, hm, hle⟩ := s2 p hp
      obtain ⟨m', hm', hle'⟩ := h2 m hm
      exact ⟨m', hm', hle'.trans hle⟩
    · rcases List.mem_cons.mp hb with rfl | hb
      · obtain ⟨m, hm, hle⟩ := s3 q hq
        obtain ⟨m', hm', hle'⟩ := h2 m hm
        exact ⟨m', hm', hle'.trans hle⟩
      · exact h3 b hb q hq

end Arg

/-! ### The state of the implementation -/

variable {V : Type} [DecidableEq V]

/-- The state of the implementation of Algorithm 17.6: the arrays of the standard cubic
implementation. The fields `x`, `Ω`, `z`, `cyc`, `S`, `r`, `O`, `I` are those of
`Edmonds.Blossom.State`; the matching is stored as the partner array `mate`. -/
structure Conc (V : Type*) where
  /-- The partner of each vertex in the matching. -/
  mate : V → Option V
  /-- The vertex weights. -/
  x : V → ℚ
  /-- The collapsed blossoms. -/
  Ω : Finset (Finset V)
  /-- The blossom weights. -/
  z : Finset V → ℚ
  /-- The cycle of each blossom. -/
  cyc : Finset V → Cyc V
  /-- The surface nodes. -/
  S : Finset (Finset V)
  /-- The root. -/
  r : V
  /-- The outer nodes. -/
  O : Finset (Finset V)
  /-- The inner nodes. -/
  I : Finset (Finset V)
  /-- The blossoms containing each vertex, outermost first. -/
  stk : V → List (Finset V)
  /-- The edge from each tree node to its parent: an end in the parent, an end in the node. -/
  par : Finset V → V × V
  /-- For a vertex outside the outer part, an outer vertex joined to it by an edge of least
  slack. -/
  best2 : V → Option V
  /-- For an outer node and an outer vertex outside it, a vertex of the node joined to the vertex
  by an edge of least slack. -/
  row : Finset V → V → Option V
  /-- For an outer node, an edge of least slack to another outer node. -/
  best3 : Finset V → Option (V × V)

namespace Conc

/-- The surface node containing `v`: the outermost blossom containing it, or `{v}`. -/
def top (c : Conc V) (v : V) : Finset V := (c.stk v).headD {v}

/-- The slack `xₐ + x_b - w(ab)` of an edge between two surface nodes. -/
def slk (w : Sym2 V → ℚ) (c : Conc V) (a b : V) : ℚ := c.x a + c.x b - w s(a, b)

variable [Fintype V]

/-- The matching stored in a partner array. -/
def Medges (mate : V → Option V) : Finset (Sym2 V) :=
  univ.biUnion fun u => (mate u).elim ∅ fun v => {s(u, v)}

/-- The state of Algorithm 17.6 represented by the arrays. -/
def abs (c : Conc V) : State V :=
  ⟨Medges c.mate, c.x, c.Ω, c.z, c.cyc, c.S, c.r, c.O, c.I⟩

@[simp] theorem abs_M (c : Conc V) : c.abs.M = Medges c.mate := rfl
@[simp] theorem abs_x (c : Conc V) : c.abs.x = c.x := rfl
@[simp] theorem abs_Ω (c : Conc V) : c.abs.Ω = c.Ω := rfl
@[simp] theorem abs_z (c : Conc V) : c.abs.z = c.z := rfl
@[simp] theorem abs_cyc (c : Conc V) : c.abs.cyc = c.cyc := rfl
@[simp] theorem abs_S (c : Conc V) : c.abs.S = c.S := rfl
@[simp] theorem abs_r (c : Conc V) : c.abs.r = c.r := rfl
@[simp] theorem abs_O (c : Conc V) : c.abs.O = c.O := rfl
@[simp] theorem abs_I (c : Conc V) : c.abs.I = c.I := rfl

theorem mem_Medges {mate : V → Option V} {e : Sym2 V} :
    e ∈ Medges mate ↔ ∃ u v, mate u = some v ∧ e = s(u, v) := by
  simp only [Medges, mem_biUnion, mem_univ, true_and]
  constructor
  · rintro ⟨u, hu⟩
    cases h : mate u with
    | none => simp [h] at hu
    | some v => simp only [h, Option.elim, mem_singleton] at hu; exact ⟨u, v, h, hu⟩
  · rintro ⟨u, v, h, rfl⟩
    exact ⟨u, by simp [h]⟩

theorem mk_mem_Medges {mate : V → Option V}
    (hsymm : ∀ u v, mate u = some v → mate v = some u) {u v : V} :
    s(u, v) ∈ Medges mate ↔ mate u = some v := by
  rw [mem_Medges]
  constructor
  · rintro ⟨u', v', h, he⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact hsymm _ _ h
  · exact fun h => ⟨u, v, h, rfl⟩

end Conc

/-- The partner of `u` in a matching `M`: the first `v` in the vertex list with `uv ∈ M`. -/
def mateOf (vs : List V) (M : Finset (Sym2 V)) (u : V) : Option V :=
  vs.find? fun v => s(u, v) ∈ M

theorem mateOf_eq_some {vs : List V} (hvs : ∀ v, v ∈ vs) {E M : Finset (Sym2 V)}
    (hM : IsMatching E M) (hE : Loopless E) {u v : V} :
    mateOf vs M u = some v ↔ s(u, v) ∈ M := by
  constructor
  · intro h
    simpa using List.find?_some h
  · intro h
    cases hf : mateOf vs M u with
    | none =>
      rw [mateOf, List.find?_eq_none] at hf
      exact absurd h (by simpa using hf v (hvs v))
    | some v' =>
      have h' : s(u, v') ∈ M := by simpa using List.find?_some hf
      have huv : u ≠ v := fun h'' => hE _ (hM.subset h) (Sym2.mk_isDiag_iff.mpr h'')
      have := hM.disjoint _ h' _ h u (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
      rcases Sym2.eq_iff.mp this with ⟨-, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd rfl huv

theorem Medges_mateOf [Fintype V] {vs : List V} (hvs : ∀ v, v ∈ vs) {E M : Finset (Sym2 V)}
    (hM : IsMatching E M) (hE : Loopless E) : Conc.Medges (mateOf vs M) = M := by
  ext e
  induction e using Sym2.ind with
  | mk a b =>
    rw [Conc.mem_Medges]
    constructor
    · rintro ⟨u, v, h, he⟩
      rw [he]; exact (mateOf_eq_some hvs hM hE).mp h
    · intro h
      exact ⟨a, b, (mateOf_eq_some hvs hM hE).mpr h, rfl⟩

theorem mateOf_symm {vs : List V} (hvs : ∀ v, v ∈ vs) {E M : Finset (Sym2 V)}
    (hM : IsMatching E M) (hE : Loopless E) {u v : V} (h : mateOf vs M u = some v) :
    mateOf vs M v = some u := by
  rw [mateOf_eq_some hvs hM hE] at h ⊢
  rwa [Sym2.eq_swap]

/-! ### The invariants -/

section Invariants

variable [Fintype V] (E : Finset (Sym2 V)) (w : Sym2 V → ℚ)

/-- The blossom stacks list the blossoms containing each vertex, outermost first. -/
structure StackOK (c : Conc V) : Prop where
  mem : ∀ v B, B ∈ c.stk v ↔ B ∈ c.Ω ∧ v ∈ B
  chain : ∀ v, (c.stk v).Pairwise fun A B => B ⊂ A

/-- The parent edges form an alternating tree of tight edges rooted at the node of `r`, with a
rank decreasing towards the root. -/
structure TreeOK (c : Conc V) (rk : Finset V → ℕ) : Prop where
  root : c.top c.r ∈ c.O
  mem : ∀ X, X ∈ c.O ∨ X ∈ c.I → X ≠ c.top c.r → (c.par X).2 ∈ X
  lab : ∀ X, X ∈ c.O ∨ X ∈ c.I → X ≠ c.top c.r →
    c.top (c.par X).1 ∈ c.O ∨ c.top (c.par X).1 ∈ c.I
  rank : ∀ X, X ∈ c.O ∨ X ∈ c.I → X ≠ c.top c.r → rk (c.top (c.par X).1) < rk X
  edge : ∀ X, X ∈ c.O ∨ X ∈ c.I → X ≠ c.top c.r → s((c.par X).1, (c.par X).2) ∈ E
  tight : ∀ X, X ∈ c.O ∨ X ∈ c.I → X ≠ c.top c.r →
    c.x (c.par X).1 + c.x (c.par X).2 = w s((c.par X).1, (c.par X).2)
  outer : ∀ X ∈ c.O, X ≠ c.top c.r →
    c.top (c.par X).1 ∈ c.I ∧ c.mate (c.par X).2 = some (c.par X).1
  inner : ∀ X ∈ c.I, c.top (c.par X).1 ∈ c.O ∧ c.mate (c.par X).2 ≠ some (c.par X).1

/-- The slack arrays hold least-slack edges. -/
structure SlackOK (c : Conc V) : Prop where
  best2 : ∀ v, c.top v ∉ c.O →
    IsArg (c.best2 v) (fun u => s(u, v) ∈ E ∧ c.top u ∈ c.O) fun u => c.slk w u v
  row : ∀ X ∈ c.O, ∀ v, c.top v ∈ c.O → c.top v ≠ X →
    IsArg (c.row X v) (fun a => s(a, v) ∈ E ∧ c.top a = X) fun a => c.slk w a v
  best3 : ∀ X ∈ c.O, IsArg (c.best3 X)
    (fun p => s(p.1, p.2) ∈ E ∧ c.top p.1 = X ∧ c.top p.2 ∈ c.O ∧ c.top p.2 ≠ X)
    fun p => c.slk w p.1 p.2

/-- The invariants of the implementation: the represented state satisfies the invariants of
Algorithm 17.6, and the arrays are consistent with it. -/
structure Rel (c : Conc V) : Prop where
  inv : Inv E w c.abs
  mate_symm : ∀ u v, c.mate u = some v → c.mate v = some u
  stack : StackOK c
  tree : c.O.Nonempty → ∃ rk, TreeOK E w c rk
  slack : c.O.Nonempty → SlackOK E w c

end Invariants

/-! ### Consequences of the invariants -/

section Consequences

variable [Fintype V] {E : Finset (Sym2 V)} {w : Sym2 V → ℚ}

omit [Fintype V] in
/-- An edge between two different surface nodes is in no blossom, so its load is the sum of its
two vertex weights. -/
theorem _root_.Edmonds.Blossom.Inv.load_diff {σ : State V} (hinv : Inv E w σ) {X Y : Finset V}
    (hX : X ∈ σ.S) (hY : Y ∈ σ.S) (hXY : X ≠ Y) {a b : V} (ha : a ∈ X) (hb : b ∈ Y) :
    σ.dual.load s(a, b) = σ.x a + σ.x b := by
  have hab : a ≠ b := fun h => hXY (hinv.node_eq hX hY ha (h ▸ hb))
  unfold Dual.load
  rw [pot_mk _ hab, Finset.sum_eq_zero, add_zero]
  · rfl
  · intro B hB
    obtain ⟨hBΩ, hsub⟩ := mem_filter.mp hB
    obtain ⟨Z, hZ, hBZ⟩ := hinv.inS B hBΩ
    have haZ := hBZ (hsub (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left a b)))
    have hbZ := hBZ (hsub (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right a b)))
    exact absurd ((hinv.node_eq hX hZ ha haZ).trans (hinv.node_eq hZ hY hbZ hb)) hXY

/-- The surface nodes are disjoint and nonempty, so there are at most `|V|` of them. -/
theorem _root_.Edmonds.Blossom.Inv.card_S_le {σ : State V} (hinv : Inv E w σ) :
    σ.S.card ≤ Fintype.card V := by
  refine (card_le_card_biUnion (f := id) (fun X hX Y hY hXY => ?_) fun X hX => ?_).trans
    (card_le_univ _)
  · exact disjoint_left.mpr fun v hvX hvY => hXY (hinv.node_eq hX hY hvX hvY)
  · exact hinv.wf.node_nonempty (hinv.S_node X hX)

namespace StackOK

variable {c : Conc V}

omit [DecidableEq V] [Fintype V] in
theorem mem_top (hs : StackOK c) (v : V) : v ∈ c.top v := by
  unfold Conc.top
  cases h : c.stk v with
  | nil => simp
  | cons B l =>
    have hB : B ∈ c.stk v := by rw [h]; exact List.mem_cons_self
    exact ((hs.mem v B).mp hB).2

theorem top_mem_S (hs : StackOK c) (hinv : Inv E w c.abs) (v : V) : c.top v ∈ c.S := by
  unfold Conc.top
  cases h : c.stk v with
  | nil =>
    obtain ⟨X, hX, hvX⟩ := hinv.S_cover v
    rcases hinv.S_node X hX with hXΩ | ⟨u, rfl⟩
    · have : X ∈ c.stk v := (hs.mem v X).mpr ⟨hXΩ, hvX⟩
      rw [h] at this; simp at this
    · rw [mem_singleton] at hvX; subst hvX; simpa using hX
  | cons B l =>
    simp only [List.headD_cons]
    have hB : B ∈ c.stk v := by rw [h]; exact List.mem_cons_self
    obtain ⟨hBΩ, hvB⟩ := (hs.mem v B).mp hB
    obtain ⟨X, hX, hBX⟩ := hinv.inS B hBΩ
    rcases hinv.S_node X hX with hXΩ | ⟨u, rfl⟩
    · have hXs : X ∈ c.stk v := (hs.mem v X).mpr ⟨hXΩ, hBX hvB⟩
      rw [h] at hXs
      rcases List.mem_cons.mp hXs with rfl | hXl
      · exact hX
      · have hc := hs.chain v
        rw [h] at hc
        exact absurd ((List.pairwise_cons.mp hc).1 X hXl |>.trans_subset hBX)
          (ssubset_irrefl X)
    · have h1 := hinv.wf.card_C_lt hBΩ (hinv.wf.n_pos hBΩ)
      have h2 := card_pos.mpr (hinv.wf.C_nonempty hBΩ (hinv.wf.n_pos hBΩ))
      have h3 := card_le_card hBX
      rw [card_singleton] at h3
      omega

theorem top_eq (hs : StackOK c) (hinv : Inv E w c.abs) {X : Finset V} (hX : X ∈ c.S) {v : V}
    (hv : v ∈ X) : c.top v = X :=
  hinv.node_eq (hs.top_mem_S hinv v) hX (hs.mem_top v) hv

theorem mem_Overt (hs : StackOK c) (hinv : Inv E w c.abs) {v : V} :
    v ∈ c.abs.Overt ↔ c.top v ∈ c.O :=
  hinv.mem_Overt_iff (hs.top_mem_S hinv v) (hs.mem_top v)

theorem mem_Ivert (hs : StackOK c) (hinv : Inv E w c.abs) {v : V} :
    v ∈ c.abs.Ivert ↔ c.top v ∈ c.I :=
  hinv.mem_Ivert_iff (hs.top_mem_S hinv v) (hs.mem_top v)

theorem top_top (hs : StackOK c) (hinv : Inv E w c.abs) {u v : V} (h : u ∈ c.top v) :
    c.top u = c.top v :=
  hs.top_eq hinv (hs.top_mem_S hinv v) h

end StackOK

namespace Rel

variable {c : Conc V}

theorem mk_mem_M (h : Rel E w c) {u v : V} : s(u, v) ∈ c.abs.M ↔ c.mate u = some v :=
  Conc.mk_mem_Medges h.mate_symm

theorem mem_top (h : Rel E w c) (v : V) : v ∈ c.top v := h.stack.mem_top v

theorem top_mem_S (h : Rel E w c) (v : V) : c.top v ∈ c.S := h.stack.top_mem_S h.inv v

theorem top_eq (h : Rel E w c) {X : Finset V} (hX : X ∈ c.S) {v : V} (hv : v ∈ X) :
    c.top v = X := h.stack.top_eq h.inv hX hv

theorem mem_Overt (h : Rel E w c) {v : V} : v ∈ c.abs.Overt ↔ c.top v ∈ c.O :=
  h.stack.mem_Overt h.inv

theorem mem_Ivert (h : Rel E w c) {v : V} : v ∈ c.abs.Ivert ↔ c.top v ∈ c.I :=
  h.stack.mem_Ivert h.inv

/-- The load of an edge between different surface nodes. -/
theorem load_eq (h : Rel E w c) {a b : V} (hab : c.top a ≠ c.top b) :
    c.abs.dual.load s(a, b) = c.x a + c.x b :=
  h.inv.load_diff (h.top_mem_S a) (h.top_mem_S b) hab (h.mem_top a) (h.mem_top b)

theorem tight_iff (h : Rel E w c) {a b : V} (hab : c.top a ≠ c.top b) :
    Tight w c.abs s(a, b) ↔ c.slk w a b = 0 := by
  rw [Tight, h.load_eq hab, Conc.slk]
  constructor <;> intro h' <;> linarith

theorem slack_eq (h : Rel E w c) {a b : V} (hab : c.top a ≠ c.top b) :
    Blossom.slack w c.abs s(a, b) = c.slk w a b := by
  rw [Blossom.slack, h.load_eq hab, Conc.slk]

theorem slk_nonneg (h : Rel E w c) {a b : V} (he : s(a, b) ∈ E) (hab : c.top a ≠ c.top b) :
    0 ≤ c.slk w a b := by
  have := h.inv.feasible _ he
  rw [h.load_eq hab] at this
  rw [Conc.slk]; linarith

theorem valid (h : Rel E w c) (hr : c.top c.r ∈ c.O) (hx : 0 < c.x c.r) : Valid c.abs :=
  ⟨h.mem_Overt.mpr hr, hx⟩

theorem mem_cover_iff (h : Rel E w c) {v : V} : v ∈ cover c.abs.M ↔ c.mate v ≠ none := by
  rw [mem_cover]
  constructor
  · rintro ⟨e, he, hv⟩ hn
    obtain ⟨a, b, hab, rfl⟩ := Conc.mem_Medges.mp he
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · rw [hn] at hab; exact absurd hab (by simp)
    · rw [h.mate_symm _ _ hab] at hn; exact absurd hn (by simp)
  · intro hn
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hn
    exact ⟨s(v, u), h.mk_mem_M.mpr hu, Sym2.mem_mk_left _ _⟩

/-- A matched edge between two surface nodes is tight: its slack is `0`. -/
theorem slk_of_mate (h : Rel E w c) {a b : V} (hab : c.mate a = some b)
    (hne : c.top a ≠ c.top b) : c.slk w a b = 0 :=
  (h.tight_iff hne).mp (h.inv.tight _ (h.mk_mem_M.mpr hab))

theorem edge_of_mate (h : Rel E w c) {a b : V} (hab : c.mate a = some b) : s(a, b) ∈ E :=
  h.inv.matching.subset (h.mk_mem_M.mpr hab)

/-- The two ends of a matched edge between different surface nodes are labelled alike: an outer
node is matched to an inner one, an unlabelled node to an unlabelled one. -/
theorem lab_of_mate (h : Rel E w c) {a b : V} (hab : c.mate a = some b)
    (hne : c.top a ≠ c.top b) :
    (c.top a ∈ c.O → c.top b ∈ c.I) ∧ (c.top a ∈ c.I → c.top b ∈ c.O) :=
  h.inv.medge _ (h.mk_mem_M.mpr hab) _ (h.top_mem_S a) _ (h.top_mem_S b) a
    (Sym2.mem_mk_left a b) b (Sym2.mem_mk_right a b) (h.mem_top a) (h.mem_top b) hne

end Rel

end Consequences

/-! ### Least elements and slacks with their operation count -/

section Costed

open Costed

variable {α β κ : Type}

/-- `pick` with the values computed: the two values and a comparison. -/
def pickC (f : α → Costed ℚ) (o : Option α) (a : α) : Costed (Option α) :=
  match o with
  | none => op (some a)
  | some b => do
    let fa ← f a
    let fb ← f b
    let lt ← op (decide (fa < fb))
    op (if lt then some a else some b)

theorem pickC_val (f : α → Costed ℚ) (o : Option α) (a : α) :
    (pickC f o a).val = pick (fun a => (f a).val) o a := by
  cases o <;> simp [pickC, pick]

theorem pickC_cost_le (f : α → Costed ℚ) (o : Option α) (a : α) {k : ℕ}
    (hf : ∀ a, (f a).cost ≤ k) : (pickC f o a).cost ≤ 2 * k + 2 := by
  cases o with
  | none => simp [pickC]
  | some b =>
    have h1 := hf a
    have h2 := hf b
    simp only [pickC, bind_cost, op_cost]
    omega

/-- `argminL` with the test and the values computed, in one pass over the list. -/
def argminLC (l : List α) (Q : α → Costed Bool) (f : α → Costed ℚ) (o : Option α) :
    Costed (Option α) :=
  foldlC (fun o a => do
    let q ← Q a
    if q then pickC f o a else pure o) l o

theorem argminLC_val (l : List α) (Q : α → Costed Bool) (f : α → Costed ℚ) (o : Option α)
    (Q' : α → Prop) [DecidablePred Q'] (hQ : ∀ a, (Q a).val = decide (Q' a)) :
    (argminLC l Q f o).val = argminL l Q' (fun a => (f a).val) o := by
  simp only [argminLC, foldlC_val, argminL]
  congr 1
  funext o a
  simp only [bind_val, hQ]
  by_cases h : Q' a <;> simp [h, pickC_val]

theorem argminLC_cost_le (l : List α) (Q : α → Costed Bool) (f : α → Costed ℚ) (o : Option α)
    {kq kf : ℕ} (hQ : ∀ a ∈ l, (Q a).cost ≤ kq) (hf : ∀ a, (f a).cost ≤ kf) :
    (argminLC l Q f o).cost ≤ l.length * (kq + 2 * kf + 3) := by
  refine foldlC_cost_le _ (k := kq + 2 * kf + 2) (fun o a ha => ?_) o
  simp only [bind_cost]
  have h1 := hQ a ha
  have h2 := pickC_cost_le f o a hf
  rw [Costed.ite_cost]
  split_ifs
  · omega
  · simp only [pure_cost]; omega

/-- `foldOpt` with the test, the least elements and the values computed, in one pass over the
list. -/
def foldOptC (l : List κ) (R : κ → Costed Bool) (g : κ → Costed (Option α)) (h : κ → α → β)
    (f : β → Costed ℚ) (o : Option β) : Costed (Option β) :=
  foldlC (fun o k => do
    let r ← R k
    if r then do
      let ga ← g k
      match ga with
      | none => pure o
      | some a => pickC f o (h k a)
    else pure o) l o

theorem foldOptC_val (l : List κ) (R : κ → Costed Bool) (g : κ → Costed (Option α))
    (h : κ → α → β) (f : β → Costed ℚ) (o : Option β) (R' : κ → Prop) [DecidablePred R']
    (hR : ∀ k, (R k).val = decide (R' k)) :
    (foldOptC l R g h f o).val = foldOpt l R' (fun k => (g k).val) h (fun b => (f b).val) o := by
  simp only [foldOptC, foldlC_val, foldOpt]
  congr 1
  funext o k
  simp only [bind_val, hR]
  by_cases hk : R' k
  · simp only [hk, decide_true, ↓reduceIte, bind_val]
    cases (g k).val <;> simp [pickC_val]
  · simp [hk]

theorem foldOptC_cost_le (l : List κ) (R : κ → Costed Bool) (g : κ → Costed (Option α))
    (h : κ → α → β) (f : β → Costed ℚ) (o : Option β) {kr kg kf : ℕ}
    (hR : ∀ k ∈ l, (R k).cost ≤ kr) (hg : ∀ k ∈ l, (g k).cost ≤ kg) (hf : ∀ b, (f b).cost ≤ kf) :
    (foldOptC l R g h f o).cost ≤ l.length * (kr + kg + 2 * kf + 3) := by
  refine foldlC_cost_le _ (k := kr + kg + 2 * kf + 2) (fun o k hk => ?_) o
  simp only [bind_cost]
  have h1 := hR k hk
  have h2 := hg k hk
  rw [Costed.ite_cost]
  split_ifs
  · simp only [bind_cost]
    cases hgk : (g k).val with
    | none => simp only [pure_cost]; omega
    | some a =>
      have h3 := pickC_cost_le f o (h k a) hf
      simp only
      omega
  · simp only [pure_cost]; omega

/-- `lmin` with the values computed, in one pass over the list: one comparison an element. -/
def lminC (l : List α) (f : α → Costed (Option ℚ)) (o : Option ℚ) : Costed (Option ℚ) :=
  foldlC (fun o a => do
    let q ← f a
    op (ominStep (fun _ : Unit => q) o ())) l o

theorem lminC_val (l : List α) (f : α → Costed (Option ℚ)) (o : Option ℚ) :
    (lminC l f o).val = lmin l (fun a => (f a).val) o := by
  simp only [lminC, foldlC_val, bind_val, op_val]
  rfl

theorem lminC_cost_le (l : List α) (f : α → Costed (Option ℚ)) (o : Option ℚ) {k : ℕ}
    (hf : ∀ a ∈ l, (f a).cost ≤ k) : (lminC l f o).cost ≤ l.length * (k + 2) := by
  refine foldlC_cost_le _ (k := k + 1) (fun o a ha => ?_) o
  have := hf a ha
  simp only [bind_cost, op_cost]
  omega

/-- `mateOf` with one read of the membership matrix of `M` for each vertex scanned. -/
def mateOfC (vs : List V) (M : Finset (Sym2 V)) (u : V) : Costed (Option V) :=
  findC (fun v => op (decide (s(u, v) ∈ M))) vs

theorem mateOfC_val (vs : List V) (M : Finset (Sym2 V)) (u : V) :
    (mateOfC vs M u).val = mateOf vs M u := by
  simp [mateOfC, mateOf]

theorem mateOfC_cost_le (vs : List V) (M : Finset (Sym2 V)) (u : V) :
    (mateOfC vs M u).cost ≤ vs.length * 2 :=
  findC_cost_le _ fun _ _ => le_refl 1

namespace Conc

variable (w : Sym2 V → ℚ) (c : Conc V)

/-- The slack of an edge: three reads and two arithmetic operations. -/
def slkC (a b : V) : Costed ℚ := do
  let xa ← op (c.x a)
  let xb ← op (c.x b)
  let we ← op (w s(a, b))
  let t ← op (xa + xb)
  op (t - we)

omit [DecidableEq V] in
@[simp] theorem slkC_val (a b : V) : (c.slkC w a b).val = c.slk w a b := rfl

omit [DecidableEq V] in
@[simp] theorem slkC_cost (a b : V) : (c.slkC w a b).cost = 5 := rfl

end Conc

omit [DecidableEq V] in
theorem card_le_length [Fintype V] {vs : List V} (hvs : ∀ v, v ∈ vs) :
    Fintype.card V ≤ vs.length := by
  classical
  rw [← card_univ]
  exact (card_le_card fun v _ => List.mem_toFinset.mpr (hvs v)).trans (List.toFinset_card_le vs)

theorem Rel.card_I_le [Fintype V] {E : Finset (Sym2 V)} {w : Sym2 V → ℚ} {c : Conc V}
    (hR : Rel E w c) {vs : List V} (hvs : ∀ v, v ∈ vs) : c.I.card ≤ vs.length :=
  (card_le_card hR.inv.I_sub).trans (hR.inv.card_S_le.trans (card_le_length hvs))

/-- The sub-nodes of a blossom partition its vertices. -/
theorem sum_card_C {E : Finset (Sym2 V)} {T : Sym2 V → Prop}
    {Ω : Finset (Finset V)} {cyc : Finset V → Cyc V} (h : WF E T Ω cyc) {B : Finset V}
    (hB : B ∈ Ω) : ∑ i ∈ range (cyc B).n, ((cyc B).C i).card = B.card := by
  conv_rhs => rw [h.union B hB]
  rw [card_biUnion]
  intro i hi i' hi' hne
  exact disjoint_left.mpr fun v hv hv' => hne (h.disj B hB i (mem_range.mp hi) i'
    (mem_range.mp hi') v hv hv')

/-- A blossom has at least as many vertices as sub-nodes. -/
theorem n_le_card {E : Finset (Sym2 V)} {T : Sym2 V → Prop}
    {Ω : Finset (Finset V)} {cyc : Finset V → Cyc V} (h : WF E T Ω cyc) {B : Finset V}
    (hB : B ∈ Ω) : (cyc B).n ≤ B.card := by
  have := sum_le_sum fun i (hi : i ∈ range (cyc B).n) => Nat.one_le_iff_ne_zero.mpr
    (card_pos.mpr (h.node_nonempty (h.node B hB i (mem_range.mp hi)))).ne'
  rw [sum_card_C h hB] at this
  simpa using this

theorem Rel.exists_top_eq [Fintype V] {E : Finset (Sym2 V)} {w : Sym2 V → ℚ} {c : Conc V}
    (hR : Rel E w c) {X : Finset V} (hX : X ∈ c.S) : ∃ a, c.top a = X := by
  obtain ⟨a, ha⟩ := hR.inv.wf.node_nonempty (hR.inv.S_node X hX)
  exact ⟨a, hR.top_eq hX ha⟩

theorem Rel.card_O_le [Fintype V] {E : Finset (Sym2 V)} {w : Sym2 V → ℚ} {c : Conc V}
    (hR : Rel E w c) {vs : List V} (hvs : ∀ v, v ∈ vs) : c.O.card ≤ vs.length :=
  (card_le_card hR.inv.O_sub).trans (hR.inv.card_S_le.trans (card_le_length hvs))

end Costed

end Impl

end Blossom

end Edmonds
