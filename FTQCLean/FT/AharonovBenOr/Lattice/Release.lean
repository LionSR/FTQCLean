/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Layout.Sites

/-!
# Discarding a block on the lattice

The procedure that discards an encoded letter is the one that keeps it, with the last wait on every
wire replaced by a discard. The two procedures use the same locations, and the discarded wires can
be retained in a comparison circuit (`Companion`). This is the lattice form of the construction in
`Computation/Book/Schedule`.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network

noncomputable section

namespace Lattice

open Target ComputationCode

variable {Q A B C S : Ports} {W : SetUp Q} {D J I Z : Type} {m k w b : ℕ}

/-- The gates of a set-up with waits, SWAP and directions. -/
abbrev Moves (W : SetUp Q) (D : Type) : Alphabet Q := (alphabet W).clocked.withSwap.facing D

/-- The wait. -/
abbrev wait (W : SetUp Q) (μ : D) : (Moves W D).Symbol := (.inl none, μ)

/-- The discard. -/
abbrev drop (W : SetUp Q) (μ : D) : (Moves W D).Symbol := (.inl (some .discard), μ)

/-- A discard corresponds to the wait in the same direction. -/
inductive DropPair (W : SetUp Q) (D : Type) : ∀ g e : (Moves W D).Symbol,
    ((Moves W D).input g → (Moves W D).input e) →
    ((Moves W D).output g → (Moves W D).output e) → Prop
  | drop (μ : D) : DropPair W D (drop W μ) (wait W μ) id emptyMap

/-- Discards and the waits that retain the wire. -/
def retained (W : SetUp Q) (D : Type) : Companion (Moves W D) where
  paired := DropPair W D
  empty := by
    intro g f i o h
    cases h
    exact ⟨fun x => Empty.elim x⟩

theorem completed (u : Net (Moves W D) J A B) : Completed (retained W D) u := by
  apply Completed.of_symbols _ u
  rintro j ⟨g, μ⟩
  let idle : Net (Moves W D) J one one := Net.gate (G := Moves W D) j (wait W μ)
  have hi : idle.Simple := single_line (1 : Act Q one one)
  have hf : (Net.gate (G := Moves W D) j (.inl (some .fresh), μ)).Simple :=
    single_line (loadWord (A := one) (Q := Q) (fun _ => W.blank))
  have hc (h : (Net.gate (G := Moves W D) j (g, μ)).Simple) :
      Spare (retained W D) (Net.gate (G := Moves W D) j (g, μ)) :=
    Spare.simple h _ hf idle hi
  rcases g with (_ | (x | _ | _ | _)) | _
  · exact hc hi
  · exact hc (single_line x.val.val)
  · exact hc hi
  · exact hc hf
  · refine ⟨one, .wires idle (Equiv.refl _) (hideAll one), hi, ?_, idle, hi⟩
    have ht : Shadow (retained W D) id emptyMap
        (Net.gate (G := Moves W D) j (drop W μ)) idle :=
      Shadow.sink (R := retained W D) j (DropPair.drop μ)
    exact ht.reroute _ _ (fun _ => rfl) (fun x => Empty.elim x)
  · exact hc (single_line (swapOperator Q))

/-- The last gate on every output wire is a wait. -/
def WaitsLast : {A B : Ports} → Net (Moves W D) J A B → Prop
  | _, _, .gate _ g => g.1 = .inl none
  | _, _, .thenDo _ v => WaitsLast v
  | _, _, .both u v => WaitsLast u ∧ WaitsLast v
  | _, _, .wires u _ _ => WaitsLast u

theorem waitsLast_index (v : Net (Moves W D) J A B) (f : J → I) :
    WaitsLast (v.index f) ↔ WaitsLast v := by
  induction v with
  | gate => rfl
  | thenDo _ _ _ h => exact h
  | both _ _ a b => exact and_congr a b
  | wires _ _ _ h => exact h

theorem waitsLast_place {v : Script (Moves W D) A B} (hn : v.events.length ≤ m) :
    WaitsLast (Script.place v hn) ↔ WaitsLast v := by
  have he : WaitsLast (Script.place v hn).forget ↔ WaitsLast (Script.place v hn) :=
    waitsLast_index _ _
  rw [Script.place_forget] at he
  exact he.symm

/-- The circuit `u` with its last waits replaced by discards. It is laid out wherever `u` is,
if a discard is allowed wherever a wait is. -/
structure Dropped (σ : Shape (Moves W D) Z) (u : Net (Moves W D) J A B) where
  ends : Ports
  empty : IsEmpty ends
  net : Net (Moves W D) J A ends
  events : net.events = u.events
  ticks : net.ticks = u.ticks
  space : net.space ≤ u.space
  timed : u.Timed → net.Timed
  shadow : ∀ o : ends → B, Shadow (retained W D) id o net u
  laid : ∀ (R : Set Z) p q (o : ends → Z), LaidOut σ u R p q → LaidOut σ net R p o

variable {σ : Shape (Moves W D) Z}

theorem exists_dropped (hσ : ∀ μ p q o, σ (wait W μ) p q → σ (drop W μ) p o)
    {u : Net (Moves W D) J A B} (h : WaitsLast u) : Nonempty (Dropped σ u) := by
  induction u with
  | gate j g =>
    obtain ⟨g, μ⟩ := g
    change g = _ at h
    subst h
    refine ⟨⟨start, ⟨fun x => Empty.elim x⟩, Net.gate (G := Moves W D) j (drop W μ), rfl, rfl,
      ?_, fun _ => trivial, fun o => ?_, fun R p q o h => ?_⟩⟩
    · change max (Fintype.card one) (Fintype.card start) ≤
        max (Fintype.card one) (Fintype.card one)
      decide
    · rw [show o = emptyMap from funext fun x => Empty.elim x]
      exact Shadow.sink (R := retained W D) j (DropPair.drop μ)
    · exact ⟨hσ μ p q o h.1, h.2.1, fun x => Empty.elim x, h.2.2.2.1, fun x => Empty.elim x⟩
  | thenDo v w _ ih =>
    obtain ⟨d⟩ := ih h
    exact ⟨⟨d.ends, d.empty, v.thenDo d.net, congrArg (v.events ++ ·) d.events,
      congrArg (v.ticks + ·) d.ticks, max_le_max le_rfl d.space, fun h => ⟨h.1, d.timed h.2⟩,
      fun o => (Shadow.same _).thenDo (d.shadow o),
      fun R p q o ⟨n, h, k⟩ => ⟨n, h, d.laid R n q o k⟩⟩⟩
  | both v w ihv ihw =>
    obtain ⟨d⟩ := ihv h.1
    obtain ⟨e⟩ := ihw h.2
    refine ⟨⟨side d.ends e.ends, ⟨Sum.elim d.empty.false e.empty.false⟩, d.net.both e.net,
      congrArg₂ List.append d.events e.events, congrArg₂ max d.ticks e.ticks,
      Nat.add_le_add d.space e.space,
      fun h => ⟨d.timed h.1, e.timed h.2.1, d.ticks.trans (h.2.2.trans e.ticks.symm)⟩,
      fun f => ?_, ?_⟩⟩
    · have h := (d.shadow fun i => (d.empty.false i).elim).both
        (e.shadow fun i => (e.empty.false i).elim)
      convert h using 1
      · funext x; cases x <;> rfl
      · funext x
        exact (Sum.elim d.empty.false e.empty.false x).elim
    · rintro R p q o ⟨R₁, R₂, hd, h₁, h₂, h, k⟩
      exact ⟨R₁, R₂, hd, h₁, h₂, d.laid _ _ _ _ h, e.laid _ _ _ _ k⟩
  | wires v i o ih =>
    obtain ⟨d⟩ := ih h
    exact ⟨⟨d.ends, d.empty, d.net.wires i (Equiv.refl d.ends), d.events, d.ticks, d.space,
      d.timed, fun f => (d.shadow (o ∘ f)).wires i (Equiv.refl d.ends) i o (fun _ => rfl)
        (fun _ => rfl), fun R p q r h => d.laid _ _ _ _ h⟩⟩

/-- Recipes for all symbols except the discards. -/
abbrev Kept (W : SetUp Q) (D : Type) (S : Ports) (m : ℕ) :=
  ∀ g : (Moves W D).Symbol, (∀ μ, g ≠ drop W μ) →
    Net (Moves W D) (Fin m) (grid ((Moves W D).input g) S) (grid ((Moves W D).output g) S)

theorem wait_ne (μ ν : D) : wait W μ ≠ drop W ν := fun h => by cases h

variable {P : Kept W D S m}

/-- The ports of a discarded block. -/
def noPorts {E : Ports} (h : IsEmpty E) : grid start S ≃ E :=
  ⟨fun x => Empty.elim x.1, fun y => (h.false y).elim, fun x => Empty.elim x.1,
    fun y => (h.false y).elim⟩

variable (d : ∀ μ, Dropped σ (P (wait W μ) (wait_ne μ)))

/-- The book in which a discard is the dropped version of the wait. -/
def dropBook : Book (Moves W D) S m where
  recipe
    | (.inl none, μ) => (P (wait W μ) (wait_ne μ)).wires (Equiv.refl _) (Equiv.refl _)
    | (.inl (some .discard), μ) => (d μ).net.wires (Equiv.refl _) (noPorts (d μ).empty)
    | (.inl (some (.apply u)), μ) => P (.inl (some (.apply u)), μ) fun _ h => by cases h
    | (.inl (some .wait), μ) => P (.inl (some .wait), μ) fun _ h => by cases h
    | (.inl (some .fresh), μ) => P (.inl (some .fresh), μ) fun _ h => by cases h
    | (.inr s, μ) => P (.inr s, μ) fun _ h => by cases h

theorem dropBook_aligned : (dropBook d).Aligned (retained W D) := by
  intro g f i o h
  change DropPair W D g f i o at h
  cases h with
  | drop μ =>
    exact ((d μ).shadow fun x => ((d μ).empty.false x).elim).wires (Equiv.refl _)
      (noPorts (d μ).empty) (Equiv.refl _) (Equiv.refl _) (fun _ => rfl) (fun x => Empty.elim x.1)

/-- A property of recipes that holds for all kept gates and is inherited by the dropped recipes
holds for the book. -/
theorem dropBook_forall
    {p : ∀ g : (Moves W D).Symbol, Net (Moves W D) (Fin m) (grid ((Moves W D).input g) S)
      (grid ((Moves W D).output g) S) → Prop}
    (h : ∀ g hg, p g (P g hg))
    (hw : ∀ μ, p (wait W μ) (P (wait W μ) (wait_ne μ)) →
      p (wait W μ) ((P (wait W μ) (wait_ne μ)).wires (Equiv.refl _) (Equiv.refl _)))
    (hd : ∀ μ, p (drop W μ) ((d μ).net.wires (Equiv.refl _) (noPorts (d μ).empty))) (g) :
    p g ((dropBook d).recipe g) := by
  rcases g with ⟨(_ | (u | _ | _ | _)) | _, μ⟩
  · exact hw μ (h _ (fun _ h => by cases h))
  · exact h _ (fun _ h => by cases h)
  · exact h _ (fun _ h => by cases h)
  · exact h _ (fun _ h => by cases h)
  · exact hd μ
  · exact h _ (fun _ h => by cases h)

theorem dropBook_schedule
    (h : ∀ g hg, (P g hg).events.Nodup ∧ (P g hg).Timed ∧
      (P g hg).ticks = w ∧ (P g hg).space ≤
        max (Fintype.card ((Moves W D).input g)) (Fintype.card ((Moves W D).output g)) * b) :
    (dropBook d).Schedule w b := by
  have h' := dropBook_forall d (p := fun g u => u.events.Nodup ∧ u.Timed ∧ u.ticks = w ∧
    u.space ≤ max (Fintype.card ((Moves W D).input g)) (Fintype.card ((Moves W D).output g)) * b)
    h (fun _ h => h) (fun μ => ?_)
  · exact ⟨fun g => (h' g).1, fun g => (h' g).2.1, fun g => (h' g).2.2.1, fun g => (h' g).2.2.2⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h (wait W μ) (fun _ h => by cases h)
  refine ⟨?_, (d μ).timed h₂, (d μ).ticks.trans h₃, ?_⟩
  · change (d μ).net.events.Nodup
    rwa [(d μ).events]
  · have he : max (Fintype.card one) (Fintype.card one) =
        max (Fintype.card one) (Fintype.card start) := by decide
    change (d μ).net.space ≤ max (Fintype.card one) (Fintype.card start) * b
    rw [← he]
    exact (d μ).space.trans h₄

/-- Every operator that removes blocks reads their letters. -/
theorem through_drop [Nonempty Q] (c : Coding Q S) (M : Act (words S Q) start A) :
    M ∈ c.cut.through (Clean A) (Clean start)
      (Submodule.span ℂ (Set.range (traceWord Q A).op)) := by
  let F := ManyBody.prodFamily (fun _ : A => c.decode)
  have he : F.effect = 1 := KrausFamily.isTP_iff_effect_eq_one.mp
    (KrausFamily.IsTP.prodFamily (fun _ : A => c.tp))
  rw [← Matrix.mul_one M, ← he, KrausFamily.effect, Matrix.mul_sum]
  refine Submodule.sum_mem _ (fun i _ => ?_)
  rw [← Matrix.mul_assoc]
  have hs := traceWord_sent c.cut (M * (F.op i)ᴴ)
  generalize M * (F.op i)ᴴ = N at hs
  refine Submodule.span_induction (p := fun T _ => T * F.op i ∈
    c.cut.through (Clean A) (Clean start) (Submodule.span ℂ (Set.range (traceWord Q A).op)))
    ?_ ?_ ?_ ?_ hs
  · rintro _ ⟨R, G, hr, hg, rfl⟩
    exact c.cut.factor (Allows.clean fun j => c.reads (i j)) (Allows.clean hr) hg
  · rw [Matrix.zero_mul]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [Matrix.add_mul]
    exact Submodule.add_mem _ hx hy
  · intro z x _ hx
    rw [Matrix.smul_mul]
    exact Submodule.smul_mem _ z hx

theorem dropBook_rule [Nonempty Q] {c : Coding Q S}
    (h : ∀ g hg, ∀ a, tally a ≤ k → ∀ M ∈ (P g hg).path a,
      blocks M ∈ c.cut.through (Clean _) (Clean _) (alphabetSpace (Moves W D) g)) :
    (dropBook d).LocalRule c.cut k := by
  have h' := dropBook_forall d (p := fun g u => ∀ a, tally a ≤ k → ∀ M ∈ u.path a,
      blocks M ∈ c.cut.through (Clean _) (Clean _) (alphabetSpace (Moves W D) g))
    h (fun μ h a ha M hm => ?_) (fun μ a ha M hm => through_drop c _)
  · rintro g a ha _ ⟨M, hm, rfl⟩
    exact h' g a ha M hm
  · rw [Net.path] at hm
    obtain ⟨N, hn, rfl⟩ := hm
    exact h a ha _ hn

theorem dropBook_laid {R : (Moves W D).Symbol → Set Z}
    {p : ∀ g, grid ((Moves W D).input g) S → Z} {q : ∀ g, grid ((Moves W D).output g) S → Z}
    (h : ∀ g hg, LaidOut σ (P g hg) (R g) (p g) (q g))
    (hr : ∀ μ, R (drop W μ) = R (wait W μ)) (hp : ∀ μ, p (drop W μ) = p (wait W μ)) (g) :
    LaidOut σ ((dropBook d).recipe g) (R g) (p g) (q g) := by
  refine dropBook_forall d (p := fun g u => LaidOut σ u (R g) (p g) (q g)) h (fun _ h => h)
    (fun μ => ?_) g
  rw [hr, hp]
  exact (d μ).laid _ _ _ _ (h (wait W μ) (fun _ h => by cases h))

end Lattice

end

end FTQCLean.AharonovBenOr.Network
