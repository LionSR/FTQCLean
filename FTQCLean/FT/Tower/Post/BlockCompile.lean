/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Post.DecodeLocality

/-!
# Compiling a block on fresh qubits

Let the circuit `Y` be a block of the circuit `X` on fresh qubits (`FTQCLean.Tower.Frag.Block`).
One level of encoding replaces every location by its rectangle, acting on the blocks of the
qubits of the location and on ancillas of its own (Gottesman, Section 10.1.3). The rectangles of
the locations of the block then form a block of the encoded circuit `G.compile X` on fresh
qubits, which is the encoded circuit `G.compile Y` (`Gadgets.Block.compile`):

* a rectangle location of `y` sits at the same rectangle location of the image of `y` (the two
  locations have the same kind);
* the blocks of a qubit of `Y` sit at the blocks of its image, and the ancillas of a rectangle
  of `Y` at the ancillas of the image rectangle;
* the rectangles of `Y` occur in the time order of `G.compile Y`;
* a rectangle location of `X` outside the block before a rectangle location of the block belongs
  to a location of `X` outside the block before a location of the block, so it acts on blocks of
  qubits away from the block and on ancillas of its own.

Iterating (`Gadgets.Block.iter`), the attempt of a preparation inside a circuit compiled `n`
times is the standalone attempt compiled `n` times. The decoded records through `n` levels then
agree on the block (`Gadgets.Block.decIter_loc`), by the locality of the decoder
(`Gadgets.Block.decode_loc`).

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 10.1.3 and
Section 14.3; Aliferis–Gottesman–Preskill, quant-ph/0504218, §3 and §5 (level reduction applied
to the rectangles of a sub-circuit).

## Main definitions

* `FTQCLean.Tower.Gadgets.Block.compile`: the encoded block.
* `FTQCLean.Tower.Gadgets.Block.iter`: the block compiled `n` times.
* `FTQCLean.Tower.Gadgets.decN`: the record decoded through `n` levels.

## Main statements

* `FTQCLean.Tower.Gadgets.Block.decode_comp`: the decoder on the block, for records restricted to
  the encoded block.
* `FTQCLean.Tower.Gadgets.Block.decN_loc`: the record decoded through `n` levels on the block.
-/

open Finset

/-- Selecting by the first coordinate commutes with forming the dependent product of lists. -/
theorem List.filter_sigma_fst {α : Type*} {σ : α → Type*} (p : α → Bool) (l : List α)
    (f : (a : α) → List (σ a)) :
    (l.sigma f).filter (fun z => p z.1) = (l.filter p).sigma f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.sigma_cons, List.filter_append, ih, List.filter_cons]
    by_cases ha : p a = true
    · rw [ite_eq_left ha, List.sigma_cons, List.filter_eq_self.2 fun z hz => ?_]
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hz
      exact ha
    · rw [ite_eq_right ha, List.filter_eq_nil_iff.2 fun z hz => ?_, List.nil_append]
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hz
      exact ha

/-- Pairs of elements of a dependent product of lists, in order. -/
theorem List.pairwise_sigma {α : Type*} {σ : α → Type*} (R : Sigma σ → Sigma σ → Prop)
    (l : List α) (f : (a : α) → List (σ a))
    (h₁ : ∀ a ∈ l, (f a).Pairwise fun x x' => R ⟨a, x⟩ ⟨a, x'⟩)
    (h₂ : l.Pairwise fun a a' => ∀ x ∈ f a, ∀ x' ∈ f a', R ⟨a, x⟩ ⟨a', x'⟩) :
    (l.sigma f).Pairwise R := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    rw [List.pairwise_cons] at h₂
    rw [List.sigma_cons, List.pairwise_append, List.pairwise_map]
    refine ⟨h₁ a List.mem_cons_self, ih (fun b hb => h₁ b (List.mem_cons_of_mem _ hb)) h₂.2,
      fun z hz z' hz' => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
    obtain ⟨a', x'⟩ := z'
    obtain ⟨ha', hx'⟩ := List.mem_sigma.1 hz'
    exact h₂.1 a' ha' x hx x' hx'

namespace FTQCLean.Tower

namespace Gadgets

variable (G : Gadgets)

/-! ### Rectangles of an operation -/

section RectOf

variable {Out : Type} (C : Circ Out)

/-- The qubits of the gate fragment of a location `L` with operation `o`. -/
def embGateOf (o : Op C.Q) (L : C.Loc) : Fin o.kind.arity × G.B ⊕ G.GAnc ↪ G.EncQ C where
  toFun
    | .inl (j, b) => .inl (o.qubit j, b)
    | .inr a => .inr (L, .inl a)
  inj' := by
    rintro (⟨j, b⟩ | a) (⟨j', b'⟩ | a') h <;> simp only [Sum.inl.injEq, Sum.inr.injEq,
      Prod.mk.injEq, reduceCtorEq] at h ⊢
    · exact ⟨o.qubit.injective h.1, h.2⟩
    · exact h.2

/-- The qubits of the `j`-th error correction of a location `L` with operation `o`. -/
def embECOf (o : Op C.Q) (L : C.Loc) (j : Fin o.kind.outArity) : G.B ⊕ G.EAnc ↪ G.EncQ C where
  toFun
    | .inl b => .inl (o.qubit (Fin.castLE (Kind.outArity_le_arity _) j), b)
    | .inr e => .inr (L, .inr (Fin.castLE
        ((Kind.outArity_le_arity _).trans (Kind.arity_le_two _)) j, e))
  inj' := by
    rintro (b | e) (b' | e') h <;> simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
      reduceCtorEq] at h ⊢
    · exact h.2
    · exact h.2.2

/-- The operation at a rectangle location of a location `L` with operation `o`. -/
def rectOpOf (o : Op C.Q) (L : C.Loc) : G.RectLoc o.kind → Op (G.EncQ C)
  | .inl g => ((G.gate _).op g).map (G.embGateOf C o L)
  | .inr (j, e) => (G.ec.op e).map (G.embECOf C o L j)

theorem encOp_eq_rectOpOf (L : C.Loc) (x : G.RectLoc (C.frag.op L).kind) :
    G.encOp C ⟨L, x⟩ = G.rectOpOf C (C.frag.op L) L x := by
  rcases x with g | ⟨j, e⟩
  · change ((G.gate _).op g).map (G.embGate C L) =
      ((G.gate _).op g).map (G.embGateOf C (C.frag.op L) L)
    exact congrArg (fun e => Op.map e _)
      (Function.Embedding.ext fun p => by rcases p with ⟨j, b⟩ | a <;> rfl)
  · rfl

/-- The qubits of a rectangle location: blocks of the qubits of the location and ancillas of the
location. -/
theorem mem_support_rectOpOf {o : Op C.Q} {L : C.Loc} {x : G.RectLoc o.kind} {q : G.EncQ C}
    (hq : q ∈ (G.rectOpOf C o L x).support) :
    (∃ q₀ ∈ o.support, ∃ b, q = .inl (q₀, b)) ∨ ∃ a, q = .inr (L, a) := by
  have hmem : ∀ j, o.qubit j ∈ o.support := fun j => mem_map_of_mem _ (mem_univ j)
  rcases x with g | ⟨j, e⟩
  · rw [rectOpOf, Op.support_map] at hq
    obtain ⟨p, -, rfl⟩ := mem_map.1 hq
    rcases p with ⟨j, b⟩ | a
    · exact .inl ⟨_, hmem j, b, rfl⟩
    · exact .inr ⟨_, rfl⟩
  · rw [rectOpOf, Op.support_map] at hq
    obtain ⟨p, -, rfl⟩ := mem_map.1 hq
    rcases p with b | a
    · exact .inl ⟨_, hmem _, b, rfl⟩
    · exact .inr ⟨_, rfl⟩

end RectOf

/-- The rectangle locations of equal kinds. -/
theorem rectOrder_cast {k k' : Kind} (h : k = k') :
    G.rectOrder k' = (G.rectOrder k).map (cast (congrArg G.RectLoc h)) := by
  subst h
  exact (List.map_id _).symm

namespace Block

variable {Out Out' : Type} {X : Circ Out} {Y : Circ Out'} (H : X.frag.Block Y.frag)

theorem kind_eq (y : Y.Loc) : (Y.frag.op y).kind = (X.frag.op (H.loc y)).kind := by
  rw [H.op_loc]
  rfl

/-- The rectangle location of the image of `y` at a rectangle location of `y`. -/
def rc (y : Y.Loc) (x : G.RectLoc (Y.frag.op y).kind) : G.RectLoc (X.frag.op (H.loc y)).kind :=
  cast (congrArg G.RectLoc (Block.kind_eq H y)) x

theorem rc_heq (y : Y.Loc) (x : G.RectLoc (Y.frag.op y).kind) : HEq (rc G H y x) x :=
  cast_heq _ _

theorem rc_injective (y : Y.Loc) : Function.Injective (rc G H y) :=
  fun _ _ h => (cast_inj _).1 h

theorem exists_rc (y : Y.Loc) (x' : G.RectLoc (X.frag.op (H.loc y)).kind) :
    ∃ x, rc G H y x = x' :=
  ⟨cast (congrArg G.RectLoc (Block.kind_eq H y)).symm x', cast_cast _ _ _⟩

/-- The qubits of the encoded block in the encoded circuit. -/
def encQubit : G.EncQ Y ↪ G.EncQ X where
  toFun
    | .inl (q, b) => .inl (H.qubit q, b)
    | .inr (y, a) => .inr (H.loc y, a)
  inj' := by
    rintro (⟨q, b⟩ | ⟨y, a⟩) (⟨q', b'⟩ | ⟨y', a'⟩) h <;> simp only [Sum.inl.injEq, Sum.inr.injEq,
      Prod.mk.injEq, reduceCtorEq] at h ⊢
    · exact ⟨H.qubit.injective h.1, h.2⟩
    · exact ⟨H.loc.injective h.1, h.2⟩

/-- The rectangle locations of the encoded block in the encoded circuit. -/
def encLoc : G.EncLoc Y ↪ G.EncLoc X where
  toFun z := ⟨H.loc z.1, rc G H z.1 z.2⟩
  inj' := by
    rintro ⟨y, x⟩ ⟨y', x'⟩ h
    have h1 : H.loc y = H.loc y' := congrArg Sigma.fst h
    obtain rfl := H.loc.injective h1
    have h2 : HEq (rc G H y x) (rc G H y x') := (Sigma.mk.inj_iff.1 h).2
    rw [rc_injective G H y (eq_of_heq h2)]

theorem mem_range_encLoc (z : G.EncLoc X) : (∃ w, encLoc G H w = z) ↔ ∃ y, H.loc y = z.1 := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w.1, rfl⟩
  · rcases z with ⟨L, x'⟩
    rintro ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := exists_rc G H y x'
    exact ⟨⟨y, x⟩, rfl⟩

theorem rectOpOf_map (y : Y.Loc) (x : G.RectLoc (Y.frag.op y).kind) :
    G.rectOpOf X ((Y.frag.op y).map H.qubit) (H.loc y) x =
      (G.rectOpOf Y (Y.frag.op y) y x).map (encQubit G H) := by
  rcases x with g | ⟨j, e⟩
  · change ((G.gate _).op g).map (G.embGateOf X ((Y.frag.op y).map H.qubit) (H.loc y)) =
      ((G.gate _).op g).map ((G.embGateOf Y (Y.frag.op y) y).trans (encQubit G H))
    exact congrArg (fun e => Op.map e _)
      (Function.Embedding.ext fun p => by rcases p with ⟨j, b⟩ | a <;> rfl)
  · change (G.ec.op e).map (G.embECOf X ((Y.frag.op y).map H.qubit) (H.loc y) j) =
      (G.ec.op e).map ((G.embECOf Y (Y.frag.op y) y j).trans (encQubit G H))
    exact congrArg (fun e => Op.map e _)
      (Function.Embedding.ext fun p => by rcases p with b | a <;> rfl)

theorem encOp_encLoc (w : G.EncLoc Y) :
    G.encOp X (encLoc G H w) = (G.encOp Y w).map (encQubit G H) := by
  rcases w with ⟨y, x⟩
  change G.encOp X ⟨H.loc y, rc G H y x⟩ = _
  rw [encOp_eq_rectOpOf, encOp_eq_rectOpOf]
  have hh := rc_heq G H y x
  generalize rc G H y x = x' at hh ⊢
  revert x'
  rw [H.op_loc y]
  intro x' hx'
  cases eq_of_heq hx'
  exact rectOpOf_map G H y _

theorem order_filter_compile :
    (G.compile X).frag.order.filter (fun z => decide (∃ w, encLoc G H w = z)) =
      (G.compile Y).frag.order.map (encLoc G H) := by
  change (X.frag.order.sigma fun L => G.rectOrder (X.frag.op L).kind).filter _ =
    (Y.frag.order.sigma fun y => G.rectOrder (Y.frag.op y).kind).map _
  simp only [mem_range_encLoc]
  rw [List.filter_sigma_fst (fun L => decide (∃ y, H.loc y = L)), H.order_filter]
  generalize Y.frag.order = l
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [List.map_cons, List.sigma_cons, List.sigma_cons, List.map_append, ih, List.map_map]
    congr 1
    rw [G.rectOrder_cast (Block.kind_eq H y), List.map_map]
    rfl

theorem fresh_compile :
    (G.compile X).frag.order.Pairwise fun l l' => (∀ b, encLoc G H b ≠ l) →
      (∃ b, encLoc G H b = l') →
      Disjoint ((G.compile X).frag.op l).support (univ.map (encQubit G H)) := by
  have key : ∀ z : G.EncLoc X, (∀ b, encLoc G H b ≠ z) → (∀ y, H.loc y ≠ z.1) := by
    intro z hz y hy
    obtain ⟨w, hw⟩ := (mem_range_encLoc G H z).2 ⟨y, hy⟩
    exact hz w hw
  change (X.frag.order.sigma fun L => G.rectOrder (X.frag.op L).kind).Pairwise _
  refine List.pairwise_sigma _ _ _ (fun L _ => List.Pairwise.imp ?_ (G.nodup_rectOrder _))
    (H.fresh.imp fun {L L'} hLL' x _ x' _ hz hz' => ?_)
  · intro x x' _ hz hz'
    obtain ⟨y, hy⟩ := (mem_range_encLoc G H _).1 hz'
    exact absurd hy (key _ hz y)
  · obtain ⟨y, hy⟩ := (mem_range_encLoc G H _).1 hz'
    have hL := key _ hz
    have hd := hLL' hL ⟨y, hy⟩
    rw [Finset.disjoint_left]
    intro q hq hq'
    change q ∈ (G.encOp X ⟨L, x⟩).support at hq
    rw [encOp_eq_rectOpOf] at hq
    obtain ⟨u, -, rfl⟩ := mem_map.1 hq'
    rcases G.mem_support_rectOpOf X hq with ⟨q₀, hq₀, b, hb⟩ | ⟨a, ha⟩
    · rcases u with ⟨u, b'⟩ | ⟨y', a⟩
      · change Sum.inl (H.qubit u, b') = Sum.inl (q₀, b) at hb
        simp only [Sum.inl.injEq, Prod.mk.injEq] at hb
        exact Finset.disjoint_left.1 hd (hb.1 ▸ hq₀) (mem_map_of_mem _ (mem_univ u))
      · change Sum.inr (H.loc y', a) = Sum.inl (q₀, b) at hb
        exact absurd hb Sum.inr_ne_inl
    · rcases u with ⟨u, b'⟩ | ⟨y', a'⟩
      · change Sum.inl (H.qubit u, b') = Sum.inr (L, a) at ha
        exact absurd ha Sum.inl_ne_inr
      · change Sum.inr (H.loc y', a') = Sum.inr (L, a) at ha
        simp only [Sum.inr.injEq, Prod.mk.injEq] at ha
        exact hL y' ha.1

/-- **The encoded block** (Gottesman, Section 10.1.3): the rectangles of the locations of a block
on fresh qubits form a block of the encoded circuit on fresh qubits, the encoded block. -/
noncomputable def compile : (G.compile X).frag.Block (G.compile Y).frag where
  loc := encLoc G H
  qubit := encQubit G H
  op_loc := encOp_encLoc G H
  order_filter := order_filter_compile G H
  fresh := fresh_compile G H

/-- **The decoder on the block**, for records restricted to the encoded block. -/
theorem decode_comp (s : G.EncLoc X → F2) :
    G.decode X s ∘ H.loc = G.decode Y (s ∘ (compile G H).loc) := by
  funext y
  exact decode_loc G H s _ (fun y => by
    refine Function.hfunext (congrArg G.RectLoc (Block.kind_eq H y)).symm fun x' x hx => ?_
    obtain ⟨x₀, rfl⟩ := exists_rc G H y x'
    have := (rc_heq G H y x₀).symm.trans hx
    cases eq_of_heq this
    rfl) y

/-- **The block compiled `n` times.** -/
noncomputable def iter : (n : ℕ) → {X : Circ Out} → {Y : Circ Out'} → X.frag.Block Y.frag →
    (G.compile^[n] X).frag.Block (G.compile^[n] Y).frag
  | 0, _, _, H => H
  | n + 1, _, _, H => iter n (compile G H)

end Block

/-- The record decoded through `n` levels of encoding. -/
noncomputable def decN {Out : Type} : (n : ℕ) → (X : Circ Out) → ((G.compile^[n] X).Loc → F2) →
    X.Loc → F2
  | 0, _, r => r
  | n + 1, X, r => G.decode X (decN n (G.compile X) r)

namespace Block

/-- **The record decoded through `n` levels on the block** is the record of the block compiled `n`
times, restricted, decoded through `n` levels. -/
theorem decN_loc {Out Out' : Type} :
    ∀ (n : ℕ) {X : Circ Out} {Y : Circ Out'} (H : X.frag.Block Y.frag)
      (r : (G.compile^[n] X).Loc → F2),
      G.decN n X r ∘ H.loc = G.decN n Y (r ∘ (iter G n H).loc)
  | 0, _, _, _, _ => rfl
  | n + 1, X, Y, H, r => by
    change G.decode X (G.decN n (G.compile X) r) ∘ H.loc =
      G.decode Y (G.decN n (G.compile Y) (r ∘ (iter G n (compile G H)).loc))
    exact (decode_comp G H _).trans (congrArg (G.decode Y) (decN_loc n (compile G H) r))

end Block

end Gadgets

end FTQCLean.Tower
