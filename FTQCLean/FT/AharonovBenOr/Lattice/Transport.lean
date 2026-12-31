/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Layout.Sites
import FTQCLean.FT.AharonovBenOr.Network.Basis.Threshold
import FTQCLean.FT.AharonovBenOr.Threshold.Replay.ReplayedNoise

/-!
# Placements under relabelling, reordering and maps of the sites

A circuit laid out on a set of sites stays laid out when its locations are renamed, when its
gates are grouped into time steps, when the sites are moved by an injective map, and when each
symbol is replaced by a circuit on the same sites.
-/

namespace FTQCLean.AharonovBenOr.Network

noncomputable section

variable {Q T A B C D E S : Ports} {G : Alphabet Q} {H : Alphabet T} {J K : Type} {X Y : Type}
  {m s : ℕ}

/-- The number of wires that one faulty gate of a routed circuit can touch. -/
def Lattice.reach {Q : Ports} (W : Target.SetUp Q) : ℕ := max (Fintype.card W.arity) 2

/-!
## Elementary properties
-/

namespace LaidOut

variable {σ : Shape G X} {σ' : Shape H Y} {u : Net G J A B} {R R' : Set X} {p : A → X}
  {q : B → X}

/-- A circuit laid out on a set of sites is laid out on every larger set. -/
theorem mono (h : LaidOut σ u R p q) (hR : R ⊆ R') : LaidOut σ u R' p q := by
  induction u with
  | gate => exact ⟨h.1, h.2.1, h.2.2.1, fun i => hR (h.2.2.2.1 i), fun i => hR (h.2.2.2.2 i)⟩
  | thenDo u v hu hv =>
    obtain ⟨w, h, k⟩ := h
    exact ⟨w, hu h, hv k⟩
  | both u v _ _ =>
    obtain ⟨R₁, R₂, hd, h₁, h₂, h, k⟩ := h
    exact ⟨R₁, R₂, hd, h₁.trans hR, h₂.trans hR, h, k⟩
  | wires u i o hu => exact hu h

/-- The placement can be rewritten along equalities. -/
theorem congr {p' : A → X} {q' : B → X} (h : LaidOut σ u R p q) (hp : p = p') (hq : q = q') :
    LaidOut σ u R p' q' := hp ▸ hq ▸ h

/-- The inputs lie in the region. -/
theorem input_mem (h : LaidOut σ u R p q) (i : A) : p i ∈ R := by
  induction u generalizing R with
  | gate => exact h.2.2.2.1 i
  | thenDo u v hu _ =>
    obtain ⟨w, h, _⟩ := h
    exact hu h i
  | both u v hu hv =>
    obtain ⟨R₁, R₂, _, h₁, h₂, h, k⟩ := h
    rcases i with i | i
    · exact h₁ (hu h i)
    · exact h₂ (hv k i)
  | wires u d e hu => simpa using hu h (d i)

/-- The outputs lie in the region. -/
theorem output_mem (h : LaidOut σ u R p q) (i : B) : q i ∈ R := by
  induction u generalizing R with
  | gate => exact h.2.2.2.2 i
  | thenDo u v _ hv =>
    obtain ⟨w, _, h⟩ := h
    exact hv h i
  | both u v hu hv =>
    obtain ⟨R₁, R₂, _, h₁, h₂, h, k⟩ := h
    rcases i with i | i
    · exact h₁ (hu h i)
    · exact h₂ (hv k i)
  | wires u d e hu => simpa using hu h (e i)

private theorem injective_sum {A B : Type} {R₁ R₂ : Set X} {p : A ⊕ B → X}
    (hd : Disjoint R₁ R₂) (h₁ : ∀ i, p (.inl i) ∈ R₁) (h₂ : ∀ i, p (.inr i) ∈ R₂)
    (i₁ : Function.Injective fun i => p (.inl i)) (i₂ : Function.Injective fun i => p (.inr i)) :
    p.Injective := by
  rintro (i | i) (j | j) h
  · exact congrArg Sum.inl (i₁ h)
  · exact (Set.disjoint_left.mp hd (h₁ i) (h ▸ h₂ j)).elim
  · exact (Set.disjoint_left.mp hd (h₁ j) (h ▸ h₂ i)).elim
  · exact congrArg Sum.inr (i₂ h)

/-- Distinct inputs are at distinct sites. -/
theorem input_injective (h : LaidOut σ u R p q) : p.Injective := by
  induction u generalizing R with
  | gate => exact h.2.1
  | thenDo u v hu _ =>
    obtain ⟨w, h, _⟩ := h
    exact hu h
  | both u v hu hv =>
    obtain ⟨R₁, R₂, hd, _, _, h, k⟩ := h
    exact injective_sum hd h.input_mem k.input_mem (hu h) (hv k)
  | wires u d e hu => simpa [Function.comp_assoc] using (hu h).comp d.injective

/-- Distinct outputs are at distinct sites. -/
theorem output_injective (h : LaidOut σ u R p q) : q.Injective := by
  induction u generalizing R with
  | gate => exact h.2.2.1
  | thenDo u v _ hv =>
    obtain ⟨w, _, h⟩ := h
    exact hv h
  | both u v hu hv =>
    obtain ⟨R₁, R₂, hd, _, _, h, k⟩ := h
    exact injective_sum hd h.output_mem k.output_mem (hu h) (hv k)
  | wires u d e hu => simpa [Function.comp_assoc] using (hu h).comp e.injective

/-- A gate is laid out on every set that contains the sites of its ports. -/
theorem of_gate_mem {j : J} {g : G.Symbol} {p : G.input g → X} {q : G.output g → X}
    (h : σ g p q) (hp : p.Injective) (hq : q.Injective) (h₁ : ∀ i, p i ∈ R)
    (h₂ : ∀ i, q i ∈ R) : LaidOut σ (.gate j g) R p q := ⟨h, hp, hq, h₁, h₂⟩

/-- A gate is laid out on the sites of its ports. -/
theorem of_gate {j : J} {g : G.Symbol} {p : G.input g → X} {q : G.output g → X}
    (h : σ g p q) (hp : p.Injective) (hq : q.Injective) :
    LaidOut σ (.gate j g) (Set.range p ∪ Set.range q) p q :=
  ⟨h, hp, hq, fun i => .inl ⟨i, rfl⟩, fun i => .inr ⟨i, rfl⟩⟩

end LaidOut

/-!
## Names of locations
-/

section

variable {σ : Shape G X} {R : Set X} {p : A → X} {q : B → X}

/-- Renaming the locations does not change the placement. -/
@[simp] theorem laidOut_index (f : J → K) {u : Net G J A B} :
    LaidOut σ (u.index f) R p q ↔ LaidOut σ u R p q := by
  induction u generalizing R with
  | gate => exact Iff.rfl
  | thenDo u v hu hv => exact exists_congr fun _ => and_congr hu hv
  | both u v hu hv =>
    exact exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_right fun _ => and_congr hu hv
  | wires u i o hu => exact hu

/-- Forgetting the names of the locations does not change the placement. -/
@[simp] theorem laidOut_forget {u : Net G J A B} :
    LaidOut σ u.forget R p q ↔ LaidOut σ u R p q := laidOut_index _

/-- Numbering the occupied locations does not change the placement. -/
@[simp] theorem laidOut_packed [DecidableEq J] {u : Net G J A B} :
    LaidOut σ u.packed R p q ↔ LaidOut σ u R p q := laidOut_index _

/-- Fresh names for the locations do not change the placement. -/
@[simp] theorem laidOut_tag {u : Script G A B} :
    LaidOut σ (Script.tag u).net R p q ↔ LaidOut σ u R p q := by
  rw [← laidOut_forget, (Script.tag u).erases]

/-- Placing a script in a set of slots does not change the placement on the sites. -/
@[simp] theorem laidOut_place {u : Script G A B} (h : u.events.length ≤ m) :
    LaidOut σ (Script.place u h) R p q ↔ LaidOut σ u R p q := by
  rw [← laidOut_forget, Script.place_forget]

/-- The canonical numbering does not change the placement. -/
@[simp] theorem laidOut_canonical {u : Net G J A B} :
    LaidOut σ (Entrance.canonical u) R p q ↔ LaidOut σ u R p q := by
  rw [← laidOut_forget, Entrance.canonical_forget, laidOut_forget]

/-- The names reserved for the inputs and outputs do not change the placement. -/
@[simp] theorem laidOut_front {u : Net G J A B} :
    LaidOut σ (Entrance.front u) R p q ↔ LaidOut σ u R p q := laidOut_index _

end

/-!
## Grouping into time steps
-/

section

variable {σ : Shape G X} {R : Set X} {p : A → X} {q : B → X} {u v : Net G J A B}

/-- Synchronizing a circuit keeps every gate at its sites. -/
theorem LaidOut.reorder (h : LaidOut σ u R p q) (e : Reorders u v) : LaidOut σ v R p q := by
  induction e generalizing R with
  | refl => exact h
  | trans _ _ a b => exact b (a h)
  | seq _ _ a b =>
    obtain ⟨w, h, k⟩ := h
    exact ⟨w, a h, b k⟩
  | par _ _ a b =>
    obtain ⟨R₁, R₂, hd, h₁, h₂, h, k⟩ := h
    exact ⟨R₁, R₂, hd, h₁, h₂, a h, b k⟩
  | ports _ i o a => exact a (R := R) h
  | assoc u v w =>
    obtain ⟨b, ⟨a, h, k⟩, l⟩ := h
    exact ⟨a, h, b, k, l⟩
  | swap u v w z _ _ =>
    obtain ⟨R₁, R₂, hd, h₁, h₂, ⟨a, h, k⟩, ⟨b, h', k'⟩⟩ := h
    exact ⟨Sum.elim a b, ⟨R₁, R₂, hd, h₁, h₂, h, h'⟩, ⟨R₁, R₂, hd, h₁, h₂, k, k'⟩⟩
  | spread u v i o =>
    obtain ⟨a, h, k⟩ := h
    exact ⟨a, h, k⟩

/-- The time steps of a circuit are laid out as the circuit is. -/
theorem LaidOut.timeline (h : LaidOut σ u R p q) (ht : u.Timed) :
    LaidOut σ (u.timeline ht).net R p q := h.reorder (u.timeline_spec ht)

end

/-!
## Maps of the sites and of the alphabet
-/

section

/-- A map between circuits that preserves the ports and the composition is determined by the
images of the gates. If the image of every gate at an allowed placement is laid out on the sites
of the ports of that gate, then the image of a circuit laid out on `R` is laid out on `R`. -/
theorem LaidOut.map {σ : Shape G X} {σ' : Shape H X}
    (F : ∀ {A B : Ports}, Net G J A B → Net H K A B)
    (seq : ∀ {A B C : Ports} (u : Net G J A B) (v : Net G J B C),
      F (u.thenDo v) = (F u).thenDo (F v))
    (par : ∀ {A B C D : Ports} (u : Net G J A B) (v : Net G J C D),
      F (u.both v) = (F u).both (F v))
    (ports : ∀ {A B C D : Ports} (u : Net G J A B) (i : C ≃ A) (o : D ≃ B),
      F (u.wires i o) = (F u).wires i o)
    (gate : ∀ (j : J) (g : G.Symbol) p q, σ g p q → p.Injective → q.Injective →
      LaidOut σ' (F (.gate j g)) (Set.range p ∪ Set.range q) p q)
    {u : Net G J A B} {R : Set X} {p : A → X} {q : B → X} (h : LaidOut σ u R p q) :
    LaidOut σ' (F u) R p q := by
  induction u generalizing R with
  | gate j g =>
    obtain ⟨hg, hp, hq, h₁, h₂⟩ := h
    exact (gate j g p q hg hp hq).mono
      (Set.union_subset (Set.range_subset_iff.mpr h₁) (Set.range_subset_iff.mpr h₂))
  | thenDo u v hu hv =>
    obtain ⟨w, h, k⟩ := h
    rw [seq]
    exact ⟨w, hu h, hv k⟩
  | both u v hu hv =>
    obtain ⟨R₁, R₂, hd, h₁, h₂, h, k⟩ := h
    rw [par]
    exact ⟨R₁, R₂, hd, h₁, h₂, hu h, hv k⟩
  | wires u i o hu =>
    rw [ports]
    exact hu (R := R) h

/-- Enlarging the set of allowed placements. -/
theorem LaidOut.shape {σ σ' : Shape G X} {u : Net G J A B} {R : Set X} {p : A → X} {q : B → X}
    (h : LaidOut σ u R p q) (hs : ∀ g p q, σ g p q → σ' g p q) : LaidOut σ' u R p q :=
  h.map (fun u => u) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    fun _ _ _ _ hg hp hq => .of_gate (hs _ _ _ hg) hp hq

/-- An injective map of the sites that respects the allowed placements moves a circuit. -/
theorem LaidOut.image {σ : Shape G X} {σ' : Shape G Y} {u : Net G J A B} {R : Set X} {p : A → X}
    {q : B → X} (h : LaidOut σ u R p q) (f : X → Y) (hf : Set.InjOn f R)
    (hs : ∀ g p q, σ g p q → (∀ i, p i ∈ R) → (∀ i, q i ∈ R) → σ' g (f ∘ p) (f ∘ q)) :
    LaidOut σ' u (f '' R) (f ∘ p) (f ∘ q) := by
  induction u generalizing R with
  | gate =>
    obtain ⟨hg, hp, hq, h₁, h₂⟩ := h
    exact ⟨hs _ _ _ hg h₁ h₂, fun i j e => hp (hf (h₁ i) (h₁ j) e),
      fun i j e => hq (hf (h₂ i) (h₂ j) e), fun i => ⟨_, h₁ i, rfl⟩, fun i => ⟨_, h₂ i, rfl⟩⟩
  | thenDo u v hu hv =>
    obtain ⟨w, h, k⟩ := h
    exact ⟨f ∘ w, hu h hf hs, hv k hf hs⟩
  | both u v hu hv =>
    obtain ⟨R₁, R₂, hd, h₁, h₂, h, k⟩ := h
    refine ⟨f '' R₁, f '' R₂, hd.image hf h₁ h₂, Set.image_mono h₁, Set.image_mono h₂,
      hu h (hf.mono h₁) ?_, hv k (hf.mono h₂) ?_⟩
    · exact fun g p q hg hp hq => hs g p q hg (fun i => h₁ (hp i)) fun i => h₁ (hq i)
    · exact fun g p q hg hp hq => hs g p q hg (fun i => h₂ (hp i)) fun i => h₂ (hq i)
  | wires u i o hu => exact hu h hf hs

/-- The placements of a guarded symbol are those of the symbol. -/
def Shape.guard (σ : Shape G X) (a : Adapter Q T) : Shape (G.guard a) X := σ

/-- Guarding the alphabet does not change the placement. -/
@[simp] theorem laidOut_guard {σ : Shape G X} (a : Adapter Q T) {u : Net G J A B} {R : Set X}
    {p : A → X} {q : B → X} :
    LaidOut (σ.guard a) (u.guard a) R p q ↔ LaidOut σ u R p q := by
  induction u generalizing R with
  | gate => exact Iff.rfl
  | thenDo u v hu hv => exact exists_congr fun _ => and_congr hu hv
  | both u v hu hv =>
    exact exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_right fun _ => and_congr hu hv
  | wires u i o hu => exact hu

/-- The circuit over the original alphabet, when the symbols carry a direction. -/
def Net.unface {D : Type} : {A B : Ports} → Net (G.facing D) J A B → Net G J A B
  | _, _, .gate j g => .gate (G := G) j g.1
  | _, _, .thenDo u v => .thenDo (unface u) (unface v)
  | _, _, .both u v => .both (unface u) (unface v)
  | _, _, .wires u i o => .wires (unface u) i o

/-- Forgetting the directions keeps every gate at its sites. -/
theorem LaidOut.unface {D : Type} {σ : Shape (G.facing D) X} {u : Net (G.facing D) J A B}
    {R : Set X} {p : A → X} {q : B → X} (h : LaidOut σ u R p q) :
    LaidOut (fun g p q => ∃ μ, σ (g, μ) p q) u.unface R p q :=
  h.map Net.unface (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    fun _ g _ _ hg hp hq => .of_gate (G := G) ⟨g.2, hg⟩ hp hq

end

end

end FTQCLean.AharonovBenOr.Network
