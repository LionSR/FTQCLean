/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Printing

/-!
# An ordered file format for circuits

Files with ordered ports, normalization of a circuit with explicit port maps, and the predecessor
graph of a timed circuit.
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
## Order the external ports independently of internal choices

An input or output has one number for each port, starting at zero.
Parallel composition concatenates the orders. A replacement by blocks
uses the site as the low digit.
-/

section

structure Numbering {A : Ports} (x : A → ℕ) : Prop where
  lt : ∀ i, x i < Fintype.card A
  inj : Function.Injective x

def concatenate {A B : Ports} (x : A → ℕ) (y : B → ℕ) : side A B → ℕ :=
  Sum.elim x fun j => Fintype.card A + y j

def productOrder {A B : Ports} (x : A → ℕ) (y : B → ℕ) (j : grid A B) : ℕ :=
  x j.1 * Fintype.card B + y j.2

def blocksOf {A : Ports} (S : Ports) (x : A → ℕ) : grid A S → ℕ :=
  productOrder x (position S)

theorem natural_order (A : Ports) : Numbering (A := A) (position A) :=
  ⟨fun i => (Fintype.equivFin A i).isLt,
    fun _ _ h => (Fintype.equivFin A).injective (Fin.ext h)⟩

variable {x : A → ℕ} {y : B → ℕ}

theorem Numbering.along (h : Numbering (A := A) x) (e : C ≃ A) :
    Numbering (A := C) (x ∘ e) := by
  refine ⟨fun i => ?_, h.inj.comp e.injective⟩
  rw [Fintype.card_congr e]
  exact h.lt _

theorem Numbering.side (h : Numbering (A := A) x) (g : Numbering (A := B) y) :
    Numbering (A := LevelReduction.side A B) (concatenate x y) := by
  constructor
  · rw [show Fintype.card (LevelReduction.side A B) =
      Fintype.card A + Fintype.card B from Fintype.card_sum]
    rintro (i | j)
    · exact lt_of_lt_of_le (h.lt i) (Nat.le_add_right _ _)
    exact Nat.add_lt_add_left (g.lt j) _
  rintro (i | i) (j | j) he
  · exact congrArg Sum.inl (h.inj he)
  · change x i = Fintype.card A + y j at he
    exact (((h.lt i).trans_le (Nat.le_add_right _ (y j))).ne he).elim
  · change Fintype.card A + y i = x j at he
    exact (((h.lt j).trans_le (Nat.le_add_right _ (y i))).ne he.symm).elim
  exact congrArg Sum.inr (g.inj (Nat.add_left_cancel he))

theorem digit_inj {a b c e : ℕ} (ha : a < n) (hb : b < n)
    (h : c * n + a = e * n + b) : c = e ∧ a = b := by
  have aux (u v i j : ℕ) (hi : i < n) (hl : u < v) :
      u * n + i < v * n + j := by
    have := Nat.mul_le_mul_right n (show u + 1 ≤ v from hl)
    rw [Nat.add_mul, one_mul] at this
    omega
  rcases lt_trichotomy c e with hc | rfl | hc
  · exact ((aux _ _ _ b ha hc).ne h).elim
  · exact ⟨rfl, Nat.add_left_cancel h⟩
  exact ((aux _ _ _ a hb hc).ne h.symm).elim

theorem Numbering.product (h : Numbering (A := A) x) (g : Numbering (A := B) y) :
    Numbering (A := grid A B) (productOrder x y) := by
  constructor
  · intro i
    rw [grid_card]
    have he := Nat.mul_le_mul_right (Fintype.card B) (h.lt i.1)
    rw [Nat.succ_mul] at he
    exact (Nat.add_lt_add_left (g.lt i.2) _).trans_le he
  intro i j he
  have hh := digit_inj (g.lt i.2) (g.lt j.2) he
  exact Prod.ext (h.inj hh.1) (g.inj hh.2)

theorem Numbering.blocks (h : Numbering (A := A) x) (S : Ports) :
    Numbering (A := grid A S) (blocksOf S x) :=
  h.product (natural_order _)

def Numbering.rank (h : Numbering (A := A) x) : A ≃ Fin (Fintype.card A) :=
  Equiv.ofBijective (fun i => ⟨x i, h.lt i⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ e => h.inj (congrArg Fin.val e), (Fintype.card_fin _).symm⟩)

end

/-!
## A disjoint family of copies of an actual network

The arbitrary order chosen when assembling the physical loading
and readout panels has no influence on the file. Each leaf has
a distinct external row and the same circuit on that row.
-/

inductive Tiling (u : Net G I A B) (X : Ports) {J : Type} :
    {C D : Ports} → Finset X → Net G J C D → (C → X × A) → (D → X × B) → Prop
  | leaf (i : X) (tag : I → J) :
      Tiling u X {i} (u.index tag) (Prod.mk i) (Prod.mk i)
  | side {C D U V : Ports} {s t : Finset X}
      {v : Net G J C D} {w : Net G J U V}
      {a : C → X × A} {b : D → X × B} {c : U → X × A} {d : V → X × B}
      (h : Tiling u X s v a b) (k : Tiling u X t w c d) (e : Disjoint s t) :
      Tiling u X (s ∪ t) (v.both w) (Sum.elim a c) (Sum.elim b d)
  | wires {C D U V : Ports} {s : Finset X} {v : Net G J C D}
      {a : C → X × A} {b : D → X × B} (h : Tiling u X s v a b)
      (i : U ≃ C) (o : V ≃ D) :
      Tiling u X s (v.wires i o) (a ∘ i) (b ∘ o)

theorem indexed (u : Net G I A B) (a : I → J) (b : J → L) :
    (u.index a).index b = u.index (b ∘ a) := by
  induction u <;> simp_all only [Net.index, Function.comp_apply]

theorem Tiling.index {u : Net G I A B} {v : Net G J C D} {s : Finset X}
    {a : C → X × A} {b : D → X × B} (h : Tiling u X s v a b) (f : J → L) :
    Tiling u X s (v.index f) a b := by
  induction h with
  | leaf i t => rw [indexed]; exact .leaf _ _
  | side _ _ e hv hw => exact hv.side hw e
  | wires _ i o h => exact h.wires i o

/-!
## Actual loader and decoder panels are parallel copies
-/

namespace Tiling

def rowMap (S : Ports) (f : B → X) (x : grid B S) : X × S := (f x.1, x.2)

theorem unit_tile (R : Net G (Fin m) S S) (tag : one → Fin m → J) (f : one → X) :
    Tiling R X {f ()} (Panel.single R tag).net
      (rowMap S (B := one) (X := X) f) (rowMap S (B := one) (X := X) f) :=
  (Tiling.leaf (X := X) (u := R) (f ()) (tag ())).wires (Panel.oneRow S) (Panel.oneRow S)

theorem tile_rows (R : Net G (Fin m) S S) (n : ℕ) (tag : stripe n → Fin m → J)
    (f : stripe n → X) (hf : Function.Injective f) :
    Tiling R X (univ.image f) (Panel.stripes R n tag).net
      (rowMap S (B := stripe n) (X := X) f) (rowMap S (B := stripe n) (X := X) f) := by
  induction n with
  | zero =>
    have he : univ.image f = {f ()} := by
      ext i
      simp only [mem_image, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨⟨⟩, rfl⟩
        rfl
      exact fun h => ⟨(), h.symm⟩
    rw [he]
    exact unit_tile _ _ _
  | succ n ih =>
    let l := fun i : stripe n => f (.inl i)
    let r := fun i : one => f (.inr i)
    have hd : Disjoint (univ.image l) {r ()} := by
      rw [disjoint_singleton_right]
      rintro hj
      obtain ⟨i, _, h⟩ := mem_image.mp hj
      cases hf h
    have he : univ.image f = univ.image l ∪ {r ()} := by
      ext i
      simp only [mem_union, mem_image, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨j | ⟨⟩, rfl⟩
        · exact Or.inl ⟨j, rfl⟩
        exact Or.inr rfl
      rintro (⟨j, rfl⟩ | rfl)
      · exact ⟨.inl j, rfl⟩
      exact ⟨.inr (), rfl⟩
    have hp := ih (fun i => tag (.inl i)) l (fun _ _ h => Sum.inl.inj (hf h))
    have hq := unit_tile R (fun i => tag (.inr i)) (X := X) r
    have hu := (hp.side hq hd).wires (splitGrid (stripe n) one S) (splitGrid (stripe n) one S)
    have hz : Sum.elim (rowMap S (B := stripe n) (X := X) l) (rowMap S (B := one) (X := X) r) ∘
        splitGrid (stripe n) one S = rowMap S (B := stripe (n + 1)) (X := X) f := by
      funext x
      rcases x with ⟨j | j, i⟩ <;> rfl
    rw [he, ← hz]
    exact hu

theorem panel (R : Net G (Fin m) S S) [Nonempty B] (tag : B → Fin m → J) :
    Tiling R B univ (Panel.assemble R tag).net id id := by
  let e := stripeOrder B
  have h := tile_rows R _ (tag ∘ e.symm) (X := B) e.symm e.symm.injective
  have hu := h.wires (gridMove S e) (gridMove S e)
  have he : univ.image e.symm = univ := by
    ext i
    exact iff_of_true (mem_image.mpr ⟨e i, mem_univ _, e.symm_apply_apply i⟩) (mem_univ _)
  have ho : rowMap S (B := stripe _) (X := B) e.symm ∘ gridMove S e = id := by
    funext x
    exact Prod.ext (e.symm_apply_apply x.1) rfl
  rw [he, ho] at hu
  exact hu

end Tiling

/-!
## A port-ordered physical circuit file

Use the same bit and token codes as the algebraic compiler. Normalize
parallel tokens into concatenation and a separate permutation. Copies
are written in full, one gate token per physical occurrence.
-/

def adjacent : Token E := .inr (1, [], [])

def permute (p q : List ℕ) : Token E := .inr (2, p, q)

def repeatFile (n : ℕ) (l : List (Token E)) :=
  (List.replicate n l).flatten ++ List.replicate (n - 1) adjacent

def routeList (x : A → ℕ) (h : Numbering (A := A) x) (y : A → ℕ) :=
  List.ofFn (fun i => y (h.rank.symm i))

structure RouteFor {A : Ports} (outer inner : A → ℕ) (p : List ℕ) : Prop where
  order : Numbering (A := A) outer
  size : p.length = Fintype.card A
  atPort : ∀ i, p[outer i]? = some (inner i)

theorem route_spec {x : A → ℕ} (h : Numbering (A := A) x) (y : A → ℕ) :
    RouteFor (A := A) x y (routeList x h y) := by
  refine ⟨h, List.length_ofFn, fun i => ?_⟩
  have hi := h.lt i
  rw [routeList, List.getElem?_eq_getElem (by simpa using hi), List.getElem_ofFn]
  change some (y (h.rank.symm (h.rank i))) = _
  rw [Equiv.symm_apply_apply]

inductive Spells {Q : Ports} {G : Alphabet Q} :
    {J : Type} → {A B : Ports} → Net G J A B → (A → ℕ) → (B → ℕ) →
      List (Token G.Symbol) → Prop
  | gate {J : Type} (j : J) (g : G.Symbol) :
      Spells (Net.gate (G := G) j g) (position _) (position _) [.inl g]
  | seq {J : Type} {A B C : Ports} {u : Net G J A B} {v : Net G J B C}
      {x y z l r} (h : Spells u x y l) (k : Spells v y z r) :
      Spells (u.thenDo v) x z (l ++ r ++ [serial])
  | par {J : Type} {A B C D : Ports} {u : Net G J A B} {v : Net G J C D}
      {x y z w l r} (h : Spells u x y l) (k : Spells v z w r) :
      Spells (u.both v) (concatenate x z) (concatenate y w) (l ++ r ++ [adjacent])
  | wires {J : Type} {A B C D : Ports} {u : Net G J A B} {x y l}
      (h : Spells u x y l) (i : C ≃ A) (o : D ≃ B) :
      Spells (u.wires i o) (x ∘ i) (y ∘ o) l
  | numbers {J : Type} {A B : Ports} {u : Net G J A B} {x y a b p q l}
      (h : Spells u x y l) (i : RouteFor (A := A) a x p) (o : RouteFor (A := B) b y q) :
      Spells u a b (l ++ [permute p q])
  | tiles {I J : Type} {X A B C D : Ports} [Nonempty X] {u : Net G I A B}
      {v : Net G J C D} {x y l} {z : X → ℕ} {a : C → X × A} {b : D → X × B}
      (h : Spells u x y l) (p : Tiling u X univ v a b)
      (hz : Numbering (A := X) z)
      (i : Numbering (A := C) (productOrder (A := X) (B := A) z x ∘ a))
      (o : Numbering (A := D) (productOrder (A := X) (B := B) z y ∘ b)) :
      Spells v (productOrder (A := X) (B := A) z x ∘ a)
        (productOrder (A := X) (B := B) z y ∘ b) (repeatFile (Fintype.card X) l)

/-!
## The exact block permutation computed by expanding a port list
-/

def digitRow (s i : ℕ) := (List.range s).map fun j => i * s + j

def stretch (s : ℕ) (l : List ℕ) := l.flatMap (digitRow s)

theorem digit_length (s i : ℕ) : (digitRow s i).length = s := by
  simp only [digitRow, List.length_map, List.length_range]

theorem stretch_length (s : ℕ) (l : List ℕ) : (stretch s l).length = l.length * s := by
  induction l with
  | nil => simp [stretch]
  | cons a l h =>
    rw [stretch, List.flatMap_cons, List.length_append, digit_length,
      ← stretch, h, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem stretch_at {l : List ℕ} {i j k s : ℕ} (h : l[i]? = some k) (hj : j < s) :
    (stretch s l)[i * s + j]? = some (k * s + j) := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    rw [stretch, List.flatMap_cons]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst k
      rw [zero_mul, zero_add, List.getElem?_append_left (by rwa [digit_length]),
        digitRow, List.getElem?_eq_getElem (by simpa using hj), List.getElem_map,
        List.getElem_range]
    | succ i =>
      rw [List.getElem?_cons_succ] at h
      rw [Nat.succ_mul, List.getElem?_append_right
        (by rw [digit_length]; omega), digit_length,
        show i * s + s + j - s = i * s + j by omega]
      exact ih h

theorem RouteFor.stretch {x y : A → ℕ} {p : List ℕ}
    (h : RouteFor (A := A) x y p) (S : Ports) :
    RouteFor (A := grid A S) (blocksOf S x) (blocksOf S y)
      (CircuitCode.stretch (Fintype.card S) p) := by
  refine ⟨h.order.blocks _, ?_, fun i => stretch_at (h.atPort i.1) ((natural_order S).lt i.2)⟩
  rw [stretch_length, h.size, grid_card]

theorem concatenate_blocks (S : Ports) (x : A → ℕ) (y : B → ℕ) :
    concatenate (blocksOf S x) (blocksOf S y) ∘ splitGrid A B S =
      blocksOf S (concatenate x y) := by
  funext i
  rcases i with ⟨j | j, k⟩
  · rfl
  change Fintype.card (grid A S) + (y j * Fintype.card S + position S k) =
    (Fintype.card A + y j) * Fintype.card S + position S k
  rw [grid_card, Nat.add_mul, Nat.add_assoc]

def raiseTile (S : Ports) (a : C → X × A) (i : grid C S) : X × grid A S :=
  ((a i.1).1, (a i.1).2, i.2)

theorem product_blocks (S : Ports) (z : X → ℕ) (x : A → ℕ) (a : C → X × A) :
    productOrder z (blocksOf S x) ∘ raiseTile (C := C) (X := X) (A := A) S a =
    blocksOf (A := C) S (productOrder (A := X) (B := A) z x ∘ a) := by
  funext i
  change z (a i.1).1 * Fintype.card (grid A S) +
      (x (a i.1).2 * Fintype.card S + position S i.2) =
    (z (a i.1).1 * Fintype.card A + x (a i.1).2) * Fintype.card S + position S i.2
  rw [grid_card, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

/-!
## From a circuit with explicit port maps to normalized files
-/

def normalizeToken : Token E → List (Token E)
  | .inl g => [.inl g]
  | .inr (n, p, q) =>
    if n = 1 then [adjacent, permute p q] else [.inr (n, p, q)]

def normalize (l : List (Token E)) := l.flatMap normalizeToken

theorem port_order (x : A → ℕ) :
    RouteFor (A := A) (position A) x (order A x) := by
  refine ⟨natural_order _, List.length_ofFn, fun i => ?_⟩
  rw [order, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact (natural_order A).lt _),
    List.getElem_ofFn]
  change some (x ((Fintype.equivFin A).symm (Fintype.equivFin A i))) = _
  rw [Equiv.symm_apply_apply]

theorem ordered_file (u : Net G J A B) :
    Spells u (position _) (position _) (normalize (encode u)) := by
  induction u with
  | gate => exact .gate _ _
  | thenDo u v hu hv =>
    rw [encode, normalize, List.flatMap_append, List.flatMap_append]
    exact hu.seq hv
  | @both A B C D u v hu hv =>
    rw [encode, normalize, List.flatMap_append, List.flatMap_append]
    have hi := port_order (A := side A C) (concatenate (position A) (position C))
    have ho := port_order (A := side B D) (concatenate (position B) (position D))
    have hp := (hu.par hv).numbers hi ho
    rw [List.append_assoc _ [adjacent]] at hp
    exact hp
  | @wires A B C D u i o hu =>
    rw [encode, normalize, List.flatMap_append]
    exact (hu.wires i o).numbers
      (port_order (A := C) (position A ∘ i)) (port_order (A := D) (position B ∘ o))

theorem Spells.numbered {u : Net G J A B} {x y l} (h : Spells u x y l) :
    Numbering (A := A) x ∧ Numbering (A := B) y := by
  induction h with
  | gate => exact ⟨natural_order _, natural_order _⟩
  | seq _ _ h k => exact ⟨h.1, k.2⟩
  | par _ _ h k => exact ⟨h.1.side k.1, h.2.side k.2⟩
  | wires _ i o h => exact ⟨h.1.along i, h.2.along o⟩
  | numbers _ i o _ => exact ⟨i.order, o.order⟩
  | tiles _ _ _ i o _ => exact ⟨i, o⟩

theorem Spells.index {u : Net G J A B} {x y l} (h : Spells u x y l) (f : J → L) :
    Spells (u.index f) x y l := by
  induction h with
  | gate => exact .gate _ _
  | seq _ _ h k => exact (h f).seq (k f)
  | par _ _ h k => exact (h f).par (k f)
  | wires _ i o h => exact (h f).wires i o
  | numbers _ i o h => exact (h f).numbers i o
  | tiles h p z i o _ => exact h.tiles (p.index f) z i o

def specify (u : Net G J A B) {x : A → ℕ} {y : B → ℕ}
    (a : Numbering (A := A) x) (b : Numbering (A := B) y) :=
  normalize (encode u) ++ [permute (routeList x a (position A)) (routeList y b (position B))]

theorem specified (u : Net G J A B) {x : A → ℕ} {y : B → ℕ}
    (a : Numbering (A := A) x) (b : Numbering (A := B) y) :
    Spells u x y (specify u a b) :=
  (ordered_file u).numbers (route_spec a _) (route_spec b _)

/-!
## The physical predecessor graph of a timed network

A terminal can be an external input or a specific output port of
a numbered gate. Each node records the exact input at every pin
and the tick. Multiset order within a clock tick has no significance.
-/

abbrev Tip (G : Alphabet Q) (J E : Type) :=
  E ⊕ J × (Σ g : G.Symbol, (G.output g).Carrier)

abbrev Node (G : Alphabet Q) (J E : Type) :=
  ℕ × J × (Σ g : G.Symbol, (G.input g → Tip G J E))

def diagram : {A B : Ports} → Net G J A B → ℕ → (A → Tip G J E) →
    (B → Tip G J E) × Multiset (Node G J E)
  | _, _, .gate j g, n, x => (fun i => .inr (j, ⟨g, i⟩), {(n, j, ⟨g, x⟩)})
  | _, _, .thenDo u v, n, x =>
    let l := diagram u n x
    let r := diagram v (n + u.ticks) l.1
    (r.1, l.2 + r.2)
  | _, _, .both u v, n, x =>
    let l := diagram u n (fun i => x (.inl i))
    let r := diagram v n (fun i => x (.inr i))
    (Sum.elim l.1 r.1, l.2 + r.2)
  | _, _, .wires u i o, n, x =>
    let l := diagram u n (fun j => x (i.symm j))
    (fun j => l.1 (o j), l.2)

theorem clock_diagram {u v : Net G J A B} (e : Reorders u v) (n : ℕ) (x : A → Tip G J E) :
    diagram u n x = diagram v n x := by
  induction e generalizing n with
  | refl => rfl
  | trans _ _ h k => exact (h n x).trans (k n x)
  | seq h _ a b =>
    simp only [diagram, a, b, h.ticks]
  | par _ _ h k =>
    simp only [diagram, h, k]
  | ports _ _ _ h =>
    simp only [diagram, h]
  | assoc =>
    simp only [diagram, Net.ticks, add_assoc]
  | swap u v w z h _ =>
    simp only [diagram, Net.ticks, h, max_self, Sum.elim_inl, Sum.elim_inr]
    rw [add_add_add_comm]
  | spread => rfl

def graph (u : Net G J A B) := diagram (E := A) u 0 Sum.inl

theorem graph_preserved {u v : Net G J A B} (e : Reorders u v) : graph u = graph v :=
  clock_diagram e _ _

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
