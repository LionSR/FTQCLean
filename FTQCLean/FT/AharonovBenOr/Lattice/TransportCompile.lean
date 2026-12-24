/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Lattice.TransportTiles

/-!
# Placement of the recursively compiled circuit

The recursive simulation replaces each gate by its rectangle, puts an encoder on every input and
a decoder on every output, and repeats this `r` times. If the rectangles run on the tiles of
their sites and the encoder and the decoder run on one tile, then the simulation of a circuit laid
out on `R` is laid out on the `r`-fold tiles of `R`.
-/

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q T A B C D E F S : Ports} {G : Alphabet Q} {H : Alphabet T} {J K : Type}
  {X Y : Type} {m s r : ℕ}

/-!
## One reader for each symbol
-/

section

variable {σ : Shape G Y} {t : Tiles X S Y} {W : Net G (Fin m) S S}

/-- A panel in standard order is laid out on the tiles of its symbols. -/
theorem Panel.laidOut_stripes (n : ℕ) (tag : stripe n → Fin m → J) {p : stripe n → X}
    (hW : ∀ i, LaidOut σ W (t.tile (p i)) (t.seat (p i)) (t.seat (p i))) (hp : p.Injective) :
    LaidOut σ (Panel.stripes W n tag).net (t.cover (Set.range p)) (t.place p) (t.place p) := by
  induction n with
  | zero =>
    have h : LaidOut σ (W.index (tag ())) (t.tile (p ())) (t.seat (p ())) (t.seat (p ())) :=
      (laidOut_index _).mpr (hW ())
    exact h.mono fun y hy => Tiles.mem_cover.mpr ⟨_, ⟨(), rfl⟩, hy⟩
  | succ n ih =>
    have hl := ih (fun i => tag (.inl i)) (p := fun i => p (.inl i)) (fun i => hW (.inl i))
      (hp.comp Sum.inl_injective)
    have hr : LaidOut σ (W.index (tag (.inr ()))) (t.tile (p (.inr ()))) (t.seat (p (.inr ())))
      (t.seat (p (.inr ()))) := (laidOut_index _).mpr (hW (.inr ()))
    refine ⟨_, _, ?_, ?_, ?_, hl, hr⟩
    · rw [← t.cover_singleton]
      refine t.disjoint_cover (Set.disjoint_singleton_right.mpr ?_)
      rintro ⟨i, hi⟩
      cases hp hi
    · exact t.cover_mono (Set.range_subset_iff.mpr fun i => ⟨.inl i, rfl⟩)
    · exact fun y hy => Tiles.mem_cover.mpr ⟨_, ⟨.inr (), rfl⟩, hy⟩

/-- A panel is laid out on the tiles of its symbols. -/
theorem Panel.laidOut_assemble [Nonempty B] (tag : B → Fin m → J) {p : B → X}
    (hW : ∀ i, LaidOut σ W (t.tile (p i)) (t.seat (p i)) (t.seat (p i))) (hp : p.Injective) :
    LaidOut σ (Panel.assemble W tag).net (t.cover (Set.range p)) (t.place p) (t.place p) := by
  have h := Panel.laidOut_stripes (σ := σ) (t := t) _ (tag ∘ (stripeOrder B).symm)
    (p := p ∘ (stripeOrder B).symm) (fun i => hW _) (hp.comp (stripeOrder B).symm.injective)
  exact h.mono (t.cover_mono (Set.range_comp_subset_range _ _))

/-- The reader runs on the tile of each site, and starts and ends at the seats of the block. -/
def Reader.LaidOn (L : Reader G S m) (t : Tiles X S Y) (σ : Shape G Y) : Prop :=
  ∀ x, LaidOut σ L.body (t.tile x) (t.seat x) (t.seat x)

/-- Reserving slots for a reader does not change its placement. -/
theorem Reader.laidOn_install {u : Script G S S} (ht : u.Timed) (x : Q)
    (h : ∀ x, LaidOut σ u (t.tile x) (t.seat x) (t.seat x)) :
    (Reader.install u m ht x).LaidOn t σ := fun x =>
  (laidOut_index _).mpr ((laidOut_place (Nat.le_add_left _ m)).mpr (h x))

/-- One reader for each symbol, on the tile of the symbol. -/
theorem Reader.LaidOn.panel [Nonempty B] {L : Reader G S m} (hL : L.LaidOn t σ) (e : B ↪ J)
    {p : B → X} (hp : p.Injective) :
    LaidOut σ (L.panel e).net (t.cover (Set.range p)) (t.place p) (t.place p) :=
  Panel.laidOut_assemble _ (fun _ => hL _) hp

end

/-!
## One level of the simulation
-/

section

variable {σ : Shape G X} {σ' : Shape G Y} {t : Tiles X S Y} {P : Book G S m}
  {L : Reader G S m} {R : Set X} {p : A → X} {q : B → X}

/-- Encoders on the inputs followed by the rectangles run on the tiles. -/
theorem LaidOut.step [Nonempty A] (hP : P.LaidOn t σ σ') (hL : L.LaidOn t σ') (e : A ↪ J)
    {u : Net G J A B} (h : LaidOut σ u R p q) :
    LaidOut σ' (Entrance.step P L e u) (t.cover R) (t.place p) (t.place q) :=
  ⟨t.place p, (hL.panel e h.input_injective).mono
    (t.cover_mono (Set.range_subset_iff.mpr h.input_mem)), h.grow hP⟩

/-- The circuit after the last gate, if there is one, starts and ends at the sites `q`. -/
def Terminal.LaidAt (v : Terminal G J B) (σ : Shape G X) (R : Set X) (q : B → X) : Prop :=
  ∀ w, v.body = some w → LaidOut σ w R q q

/-- Without decoders there is nothing to place. -/
theorem Terminal.laidAt_root (e : B ↪ J) : (Terminal.root G e).LaidAt σ R q :=
  fun _ h => by cases h

/-- Adding the final circuit. -/
theorem LaidOut.finish {v : Terminal G J B} (hv : v.LaidAt σ R q) {u : Net G J A B}
    (h : LaidOut σ u R p q) : LaidOut σ (v.finish u) R p q := by
  rcases v with ⟨_ | w, e⟩
  · exact h
  · exact ⟨q, h, hv w rfl⟩

/-- Another level of decoders runs on the tiles. -/
theorem Terminal.LaidAt.expand [Nonempty B] {v : Terminal G J B} (hP : P.LaidOn t σ σ')
    (hL : L.LaidOn t σ') (hv : v.LaidAt σ R q) (hq : q.Injective) (hR : ∀ i, q i ∈ R) :
    (v.expand P L).LaidAt σ' (t.cover R) (t.place q) := by
  have h := (hL.panel v.marks hq).mono (t.cover_mono (Set.range_subset_iff.mpr hR))
  rcases v with ⟨_ | w, e⟩
  · rintro _ ⟨⟩
    exact h
  · rintro _ ⟨⟩
    exact ⟨t.place q, (hv w rfl).grow hP, h⟩

end

/-!
## Iterated tiles
-/

/-- The symbol of the original circuit to which a physical symbol belongs. -/
def region.owner : (r : ℕ) → {A : Ports} → region S r A → A
  | 0, _, i => i
  | r + 1, _, i => (region.owner r i).1

namespace Tiles

variable (t : Tiles X S X)

/-- The sites after `r` replacements of each site by its tile. -/
def covers : ℕ → Set X → Set X
  | 0, R => R
  | r + 1, R => covers r (t.cover R)

/-- The sites of the symbols after `r` replacements of each symbol by a block. -/
def places : (r : ℕ) → {A : Ports} → (A → X) → region S r A → X
  | 0, _, p => p
  | r + 1, _, p => places r (t.place p)

theorem covers_mono (r : ℕ) {R R' : Set X} (h : R ⊆ R') : t.covers r R ⊆ t.covers r R' := by
  induction r generalizing R R' with
  | zero => exact h
  | succ r ih => exact ih (t.cover_mono h)

theorem disjoint_covers (r : ℕ) {R R' : Set X} (h : Disjoint R R') :
    Disjoint (t.covers r R) (t.covers r R') := by
  induction r generalizing R R' with
  | zero => exact h
  | succ r ih => exact ih (t.disjoint_cover h)

theorem places_mem (r : ℕ) {A : Ports} {R : Set X} {p : A → X} (h : ∀ i, p i ∈ R)
    (i : region S r A) : t.places r p i ∈ t.covers r R := by
  induction r generalizing A R with
  | zero => exact h i
  | succ r ih => exact ih (t.place_mem h) i

theorem places_injective (r : ℕ) {A : Ports} {p : A → X} (h : p.Injective) :
    (t.places r p).Injective := by
  induction r generalizing A with
  | zero => exact h
  | succ r ih => exact ih (t.place_injective h)

/-- The block of a symbol sits on the iterated tile of the site of that symbol. -/
theorem places_mem_owner (r : ℕ) {A : Ports} (p : A → X) (i : region S r A) :
    t.places r p i ∈ t.covers r {p (region.owner r i)} := by
  induction r generalizing A with
  | zero => rfl
  | succ r ih =>
    refine t.covers_mono r (Set.singleton_subset_iff.mpr ?_) (ih (t.place p) i)
    exact mem_cover.mpr ⟨_, rfl, t.mem _ _⟩

end Tiles

/-!
## All levels of the simulation
-/

section

variable {σ : Shape G X} {t : Tiles X S X} {P : Book G S m} {L W : Reader G S m}
  {R : Set X} {p : A → X} {q : B → X}

/-- Iterated substitution of rectangles runs on the iterated tiles. -/
theorem LaidOut.book_compile (hP : P.LaidOn t σ σ) (r : ℕ) {u : Net G J A B}
    (h : LaidOut σ u R p q) :
    LaidOut σ (P.compile r u) (t.covers r R) (t.places r p) (t.places r q) := by
  induction r generalizing A B J R with
  | zero => exact h
  | succ r ih => exact ih (h.grow hP)

variable [Nonempty S]

/-- The simulation with its encoders runs on the iterated tiles. -/
theorem LaidOut.entrance_compile [Nonempty A] (hP : P.LaidOn t σ σ) (hL : L.LaidOn t σ) (r : ℕ)
    (e : A ↪ J) {u : Net G J A B} (h : LaidOut σ u R p q) :
    LaidOut σ (Entrance.compile P L r e u) (t.covers r R) (t.places r p) (t.places r q) := by
  induction r generalizing A B J R with
  | zero => exact h
  | succ r ih => exact ih (L.below e) (h.step hP hL e)

/-- The decoders of all levels run on the iterated tiles. -/
theorem Terminal.LaidAt.compile [Nonempty B] {v : Terminal G J B} (hP : P.LaidOn t σ σ)
    (hW : W.LaidOn t σ) (r : ℕ) (hv : v.LaidAt σ R q) (hq : q.Injective) (hR : ∀ i, q i ∈ R) :
    (v.compile P W r).LaidAt σ (t.covers r R) (t.places r q) := by
  induction r generalizing B J R with
  | zero => exact hv
  | succ r ih => exact ih (hv.expand hP hW hq hR) (t.place_injective hq) (t.place_mem hR)

variable [Nonempty A] [Nonempty B] {u : Net G J A B}

/-- The complete simulation, with encoders and decoders, runs on the iterated tiles. -/
theorem LaidOut.executed (hP : P.LaidOn t σ σ) (hL : L.LaidOn t σ) (hW : W.LaidOn t σ) (r : ℕ)
    (h : LaidOut σ u R p q) :
    LaidOut σ (Entrance.executed P L W r u) (t.covers r R) (t.places r p) (t.places r q) :=
  ((laidOut_front.mpr h).entrance_compile hP hL r _).finish
    ((Terminal.laidAt_root _).compile hP hW r h.output_injective h.output_mem)

/-- The time steps of the complete simulation run on the iterated tiles. -/
theorem LaidOut.fullTimeline (hP : P.LaidOn t σ σ) (hL : L.LaidOn t σ) (hW : W.LaidOn t σ)
    (r : ℕ) (h : LaidOut σ u R p q) (ht : (Entrance.executed P L W r u).Timed) :
    LaidOut σ (Entrance.fullTimeline P L W r u ht).net (t.covers r R) (t.places r p)
      (t.places r q) := (h.executed hP hL hW r).reorder (Entrance.fullTimeline_spec P L W r u ht)

/-- The simulation with numbered locations runs on the iterated tiles. -/
theorem LaidOut.physical [DecidableEq J] (hP : P.LaidOn t σ σ) (hL : L.LaidOn t σ)
    (hW : W.LaidOn t σ) (r : ℕ) (h : LaidOut σ u R p q) :
    LaidOut σ (Entrance.physical P L W r u) (t.covers r R) (t.places r p) (t.places r q) :=
  laidOut_packed.mpr ((laidOut_index _).mpr (h.executed hP hL hW r))

/-- The time steps of the physical circuit: the simulation of a circuit laid out on `R`, with each
symbol written in digits and each gate compiled into the hardware, runs on the tiles of the
iterated tiles of `R`. -/
theorem LaidOut.schedule [DecidableEq J] {b : Bool} {a : Adapter Q (words F T)}
    {U : Implementation (a.gates G) H s} {t' : Tiles X F Y} {σ' : Shape H Y}
    (hP : P.LaidOn t σ σ) (hL : L.LaidOn t σ) (hW : W.LaidOn t σ) (hU : U.LaidOn t' σ σ')
    (r : ℕ) (h : LaidOut σ u R p q)
    (Z : U.Schedule (a.expand (Entrance.physical P L W r u)) b) :
    LaidOut σ' Z.rows.net (t'.cover (t.covers r R)) (t'.place (t.places r p))
      (t'.place (t.places r q)) := Z.laidOn hU (h.physical hP hL hW r)

end

end

end FTQCLean.AharonovBenOr.LevelReduction
