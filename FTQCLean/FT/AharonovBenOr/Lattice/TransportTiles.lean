/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Lattice.Transport

/-!
# Substitution of circuits on tiles

Each site is replaced by a tile, and the tiles of distinct sites are disjoint. A symbol at a site
is replaced by a block whose symbols sit at fixed places of the tile. If every gate at an allowed
placement is replaced by a circuit that runs on the tiles of the sites of that gate, then a circuit
laid out on a set of sites is replaced by a circuit laid out on the union of the tiles.
-/

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q T A B C D E S : Ports} {J K : Type} {X Y : Type} {m s r : ℕ}

/-- Disjoint tiles, one for each site of `X`, and the places of the symbols of a block in them. -/
structure Tiles (X : Type) (S : Ports) (Y : Type) where
  /-- The sites of the tile. -/
  tile : X → Set Y
  /-- The site of each symbol of the block. -/
  seat : X → S → Y
  disjoint : ∀ {x y : X}, x ≠ y → Disjoint (tile x) (tile y)
  mem : ∀ x i, seat x i ∈ tile x
  injective : ∀ x, (seat x).Injective

namespace Tiles

variable (t : Tiles X S Y)

/-- The union of the tiles of the sites in `R`. -/
def cover (R : Set X) : Set Y := ⋃ x ∈ R, t.tile x

/-- The sites of the blocks that replace symbols placed at `p`. -/
def place (p : A → X) : grid A S → Y := fun i => t.seat (p i.1) i.2

variable {t}

theorem mem_cover {R : Set X} {y : Y} : y ∈ t.cover R ↔ ∃ x ∈ R, y ∈ t.tile x := by
  simp [cover]

variable (t)

theorem cover_mono {R R' : Set X} (h : R ⊆ R') : t.cover R ⊆ t.cover R' :=
  Set.biUnion_subset_biUnion_left h

theorem cover_singleton (x : X) : t.cover {x} = t.tile x := Set.biUnion_singleton _ _

theorem cover_union (R R' : Set X) : t.cover (R ∪ R') = t.cover R ∪ t.cover R' :=
  Set.biUnion_union _ _ _

theorem cover_iUnion {I : Type} (R : I → Set X) : t.cover (⋃ i, R i) = ⋃ i, t.cover (R i) := by
  ext y
  simp only [mem_cover, Set.mem_iUnion]
  constructor
  · rintro ⟨x, ⟨i, hx⟩, hy⟩
    exact ⟨i, x, hx, hy⟩
  · rintro ⟨i, x, hx, hy⟩
    exact ⟨x, ⟨i, hx⟩, hy⟩

theorem disjoint_cover {R R' : Set X} (h : Disjoint R R') :
    Disjoint (t.cover R) (t.cover R') := by
  rw [Set.disjoint_left]
  intro y hy hy'
  obtain ⟨x, hx, hxy⟩ := mem_cover.mp hy
  obtain ⟨x', hx', hxy'⟩ := mem_cover.mp hy'
  have hn : x ≠ x' := fun e => Set.disjoint_left.mp h hx (e ▸ hx')
  exact Set.disjoint_left.mp (t.disjoint hn) hxy hxy'

theorem place_mem {R : Set X} {p : A → X} (h : ∀ i, p i ∈ R) (i : grid A S) :
    t.place p i ∈ t.cover R := mem_cover.mpr ⟨_, h i.1, t.mem _ _⟩

theorem place_injective {p : A → X} (h : p.Injective) : (t.place p).Injective := by
  rintro ⟨a, i⟩ ⟨b, j⟩ e
  have e' : t.seat (p a) i = t.seat (p b) j := e
  have hab : a = b := by
    by_contra hn
    exact Set.disjoint_left.mp (t.disjoint (h.ne hn)) (t.mem _ i) (e' ▸ t.mem _ j)
  subst hab
  exact Prod.ext rfl (t.injective _ e')

/-- Tiles with one site each. -/
def points (X : Type) : Tiles X one X where
  tile x := {x}
  seat x _ := x
  disjoint h := Set.disjoint_singleton.mpr h
  mem _ _ := rfl
  injective _ _ _ _ := rfl

@[simp] theorem points_cover (R : Set X) : (points X).cover R = R := Set.biUnion_of_singleton R

end Tiles

/-!
## Substitution for each gate
-/

/-- Replace every gate by a circuit laid out on the tiles of its sites. The map `F` between
circuits is only required to respect composition, with each port replaced by a block. -/
theorem LaidOut.tiled {G : Alphabet Q} {H : Alphabet T} {σ : Shape G X} {σ' : Shape H Y}
    (t : Tiles X S Y)
    (F : ∀ {A B : Ports}, Net G J A B → Net H K (grid A S) (grid B S))
    (seq : ∀ {A B C : Ports} (u : Net G J A B) (v : Net G J B C),
      F (u.thenDo v) = (F u).thenDo (F v))
    (par : ∀ {A B C D : Ports} (u : Net G J A B) (v : Net G J C D),
      F (u.both v) = ((F u).both (F v)).wires (splitGrid _ _ S) (splitGrid _ _ S))
    (ports : ∀ {A B C D : Ports} (u : Net G J A B) (i : C ≃ A) (o : D ≃ B),
      F (u.wires i o) = (F u).wires (gridMove S i) (gridMove S o))
    (gate : ∀ (j : J) (g : G.Symbol) p q, σ g p q → p.Injective → q.Injective →
      LaidOut σ' (F (.gate j g)) (t.cover (Set.range p ∪ Set.range q)) (t.place p) (t.place q))
    {u : Net G J A B} {R : Set X} {p : A → X} {q : B → X} (h : LaidOut σ u R p q) :
    LaidOut σ' (F u) (t.cover R) (t.place p) (t.place q) := by
  induction u generalizing R with
  | gate j g =>
    obtain ⟨hg, hp, hq, h₁, h₂⟩ := h
    exact (gate j g p q hg hp hq).mono (t.cover_mono
      (Set.union_subset (Set.range_subset_iff.mpr h₁) (Set.range_subset_iff.mpr h₂)))
  | thenDo u v hu hv =>
    obtain ⟨w, h, k⟩ := h
    rw [seq]
    exact ⟨t.place w, hu h, hv k⟩
  | both u v hu hv =>
    obtain ⟨R₁, R₂, hd, h₁, h₂, h, k⟩ := h
    rw [par]
    exact ⟨t.cover R₁, t.cover R₂, t.disjoint_cover hd, t.cover_mono h₁, t.cover_mono h₂,
      hu h, hv k⟩
  | wires u i o hu =>
    rw [ports]
    exact hu (R := R) h

/-- Replace every gate by a circuit on the tiles of its sites, where a symbol is kept as one
symbol at a site of its tile and the other sites of the tile are workspace. -/
theorem LaidOut.spotted {G : Alphabet Q} {H : Alphabet T} {σ : Shape G X} {σ' : Shape H Y}
    (t : Tiles X one Y)
    (F : ∀ {A B : Ports}, Net G J A B → Net H K A B)
    (seq : ∀ {A B C : Ports} (u : Net G J A B) (v : Net G J B C),
      F (u.thenDo v) = (F u).thenDo (F v))
    (par : ∀ {A B C D : Ports} (u : Net G J A B) (v : Net G J C D),
      F (u.both v) = (F u).both (F v))
    (ports : ∀ {A B C D : Ports} (u : Net G J A B) (i : C ≃ A) (o : D ≃ B),
      F (u.wires i o) = (F u).wires i o)
    (gate : ∀ (j : J) (g : G.Symbol) p q, σ g p q → p.Injective → q.Injective →
      LaidOut σ' (F (.gate j g)) (t.cover (Set.range p ∪ Set.range q))
        (fun i => t.seat (p i) ()) (fun i => t.seat (q i) ()))
    {u : Net G J A B} {R : Set X} {p : A → X} {q : B → X} (h : LaidOut σ u R p q) :
    LaidOut σ' (F u) (t.cover R) (fun i => t.seat (p i) ()) (fun i => t.seat (q i) ()) := by
  induction u generalizing R with
  | gate j g =>
    obtain ⟨hg, hp, hq, h₁, h₂⟩ := h
    exact (gate j g p q hg hp hq).mono (t.cover_mono
      (Set.union_subset (Set.range_subset_iff.mpr h₁) (Set.range_subset_iff.mpr h₂)))
  | thenDo u v hu hv =>
    obtain ⟨w, h, k⟩ := h
    rw [seq]
    exact ⟨fun i => t.seat (w i) (), hu h, hv k⟩
  | both u v hu hv =>
    obtain ⟨R₁, R₂, hd, h₁, h₂, h, k⟩ := h
    rw [par]
    exact ⟨t.cover R₁, t.cover R₂, t.disjoint_cover hd, t.cover_mono h₁, t.cover_mono h₂,
      hu h, hv k⟩
  | wires u i o hu =>
    rw [ports]
    exact hu (R := R) h

/-!
## Books, unrolled alphabets and gate libraries
-/

/-- Every recipe of the book runs on the tiles of the sites of its gate. -/
def Book.LaidOn {G : Alphabet Q} (P : Book G S m) (t : Tiles X S Y) (σ : Shape G X)
    (σ' : Shape G Y) : Prop :=
  ∀ g p q, σ g p q → p.Injective → q.Injective →
    LaidOut σ' (P.recipe g) (t.cover (Set.range p ∪ Set.range q)) (t.place p) (t.place q)

/-- Substitution of a book in a circuit laid out on `R` gives a circuit laid out on the tiles
of `R`. -/
theorem LaidOut.grow {G : Alphabet Q} {P : Book G S m} {t : Tiles X S Y} {σ : Shape G X}
    {σ' : Shape G Y} (hP : P.LaidOn t σ σ') {u : Net G J A B} {R : Set X} {p : A → X}
    {q : B → X} (h : LaidOut σ u R p q) :
    LaidOut σ' (P.grow u) (t.cover R) (t.place p) (t.place q) :=
  h.tiled t P.grow (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    fun j g p q hg hp hq => (laidOut_index (Prod.mk j)).mpr (hP g p q hg hp hq)

/-- Reserving slots in a book does not change the placement of its recipes. -/
theorem Book.LaidOn.room {G : Alphabet Q} {P : Book G S m} {t : Tiles X S Y} {σ : Shape G X}
    {σ' : Shape G Y} (hP : P.LaidOn t σ σ') (u : Script G S S) : (P.room u).LaidOn t σ σ' :=
  fun g p q hg hp hq => (laidOut_index _).mpr (hP g p q hg hp hq)

/-- The placements of an unrolled symbol on the tiles: those of the symbol, block by block. -/
def Shape.unroll {L : Alphabet (words S Q)} (σ : Shape L X) (t : Tiles X S Y) :
    Shape L.unroll Y :=
  fun g p' q' => ∃ p q, σ g p q ∧ p' = t.place p ∧ q' = t.place q

/-- Replacing each symbol by a block of digits. -/
theorem LaidOut.unroll {L : Alphabet (words S Q)} {σ : Shape L X} (t : Tiles X S Y)
    {u : Net L J A B} {R : Set X} {p : A → X} {q : B → X} (h : LaidOut σ u R p q) :
    LaidOut (σ.unroll t) u.unroll (t.cover R) (t.place p) (t.place q) :=
  h.tiled (σ' := σ.unroll t) t Net.unroll (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    fun _ g p q hg hp hq => LaidOut.of_gate_mem (G := L.unroll) (g := g)
      (R := t.cover (Set.range p ∪ Set.range q)) ⟨p, q, hg, rfl, rfl⟩
      (t.place_injective hp) (t.place_injective hq) (t.place_mem fun i => Or.inl ⟨i, rfl⟩)
      (t.place_mem fun i => Or.inr ⟨i, rfl⟩)

/-- Replacing each symbol by its digits in an adapter. -/
theorem LaidOut.adapt {G : Alphabet Q} {σ : Shape G X} (a : Adapter Q (words S T))
    (t : Tiles X S Y) {u : Net G J A B} {R : Set X} {p : A → X} {q : B → X}
    (h : LaidOut σ u R p q) :
    LaidOut ((σ.guard a).unroll t) (a.expand u) (t.cover R) (t.place p) (t.place q) :=
  ((laidOut_guard a).mpr h).unroll t

/-- Every circuit of the library runs on the tiles of the sites of its gate, with each symbol of
the gate given by the digits of an adapter. -/
def Implementation.LaidOn {G : Alphabet Q} {H : Alphabet T} {a : Adapter Q (words S T)}
    (L : Implementation (a.gates G) H s) (t : Tiles X S Y) (σ : Shape G X) (σ' : Shape H Y) :
    Prop :=
  ∀ (g : G.Symbol) (p : G.input g → X) (q : G.output g → X), σ g p q → p.Injective →
    q.Injective → LaidOut (A := grid (G.input g) S) (B := grid (G.output g) S) σ' (L.body g)
      (t.cover (Set.range p ∪ Set.range q)) (t.place p) (t.place q)

/-- Compilation of the digits of a circuit laid out on `R` into another gate set gives a circuit
laid out on the tiles of `R`. -/
theorem LaidOut.expand {G : Alphabet Q} {H : Alphabet T} {a : Adapter Q (words S T)}
    {L : Implementation (a.gates G) H s} {t : Tiles X S Y} {σ : Shape G X} {σ' : Shape H Y}
    (hL : L.LaidOn t σ σ') {u : Net G J A B} {R : Set X} {p : A → X} {q : B → X}
    (h : LaidOut σ u R p q) :
    LaidOut σ' (L.expand (a.expand u)) (t.cover R) (t.place p) (t.place q) :=
  h.tiled t (fun u => L.expand (a.expand u)) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    fun j g p q hg hp hq => (laidOut_index (Prod.mk j)).mpr (hL g p q hg hp hq)

/-- Every circuit of the library runs on the tiles of the sites of its gate, with each symbol of
the gate at one site of its tile. -/
def Implementation.SpotOn {G H : Alphabet Q} (L : Implementation G H s) (t : Tiles X one Y)
    (σ : Shape G X) (σ' : Shape H Y) : Prop :=
  ∀ g p q, σ g p q → p.Injective → q.Injective →
    LaidOut σ' (L.body g) (t.cover (Set.range p ∪ Set.range q))
      (fun i => t.seat (p i) ()) (fun i => t.seat (q i) ())

/-- Compilation into another gate set over the same symbols, with workspace in the tiles. -/
theorem LaidOut.implement {G H : Alphabet Q} {L : Implementation G H s} {t : Tiles X one Y}
    {σ : Shape G X} {σ' : Shape H Y} (hL : L.SpotOn t σ σ') {u : Net G J A B} {R : Set X}
    {p : A → X} {q : B → X} (h : LaidOut σ u R p q) :
    LaidOut σ' (L.expand u) (t.cover R) (fun i => t.seat (p i) ()) (fun i => t.seat (q i) ()) :=
  h.spotted t L.expand (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    fun j g p q hg hp hq => (laidOut_index (Prod.mk j)).mpr (hL g p q hg hp hq)

/-- Compilation on the same sites, without workspace. -/
theorem LaidOut.implement_same {G H : Alphabet Q} {L : Implementation G H s} {σ : Shape G X}
    {σ' : Shape H X}
    (hL : ∀ g p q, σ g p q → p.Injective → q.Injective →
      LaidOut σ' (L.body g) (Set.range p ∪ Set.range q) p q)
    {u : Net G J A B} {R : Set X} {p : A → X} {q : B → X} (h : LaidOut σ u R p q) :
    LaidOut σ' (L.expand u) R p q :=
  h.map L.expand (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    fun j g p q hg hp hq => (laidOut_index (Prod.mk j)).mpr (hL g p q hg hp hq)

/-- The numbered compiled circuit has the placement of the expanded one. -/
@[simp] theorem laidOut_compile [DecidableEq J] {G H : Alphabet Q} {L : Implementation G H s}
    {σ : Shape H X} {u : Net G J A B} {R : Set X} {p : A → X} {q : B → X} :
    LaidOut σ (L.compile u) R p q ↔ LaidOut σ (L.expand u) R p q := laidOut_packed

/-!
## The schedule in time steps
-/

/-- The rows of a schedule are laid out as the expanded circuit. -/
theorem Implementation.Schedule.laidOut {G H : Alphabet Q} {L : Implementation G H s}
    {u : Net G J A B} {b : Bool} (P : L.Schedule u b) {σ : Shape H X} {R : Set X} {p : A → X}
    {q : B → X} (h : LaidOut σ (L.expand u) R p q) : LaidOut σ P.rows.net R p q :=
  h.reorder P.orders

/-- The rows of the schedule of the compiled digits of a circuit laid out on `R` are laid out on
the tiles of `R`. -/
theorem Implementation.Schedule.laidOn {G : Alphabet Q} {H : Alphabet T}
    {a : Adapter Q (words S T)} {L : Implementation (a.gates G) H s} {u : Net G J A B} {b : Bool}
    (P : L.Schedule (a.expand u) b) {t : Tiles X S Y} {σ : Shape G X} {σ' : Shape H Y}
    (hL : L.LaidOn t σ σ') {R : Set X} {p : A → X} {q : B → X} (h : LaidOut σ u R p q) :
    LaidOut σ' P.rows.net (t.cover R) (t.place p) (t.place q) := P.laidOut (h.expand hL)

end

end FTQCLean.AharonovBenOr.LevelReduction
