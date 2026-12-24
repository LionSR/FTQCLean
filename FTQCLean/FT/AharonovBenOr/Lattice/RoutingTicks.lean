/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Lattice.RoutingRuns

/-!
# Moving qudits by SWAP gates

On a connected finite set of sites every permutation of the qudits is a word of SWAP gates on
neighbouring sites, of a length bounded in terms of the number of sites. All sites are occupied:
the sites without a wire of the simulated circuit hold junk, and they wait. A layer of fresh qudits
at the beginning and a layer of discards at the end produce and remove the junk.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

namespace Lattice

open Target ComputationCode Behaviour

variable {Q A B C S U V Z : Ports} {W : SetUp Q} {D X : Type}

/-- Two sites on which SWAP is allowed. -/
def Near (σ : Shape (Moves W D) X) (site : V → X) (x y : V) : Prop :=
  ∃ μ, σ (.inr (), μ) (fun i : two => site (i.elim x fun _ => y))
    (fun i : two => site (i.elim x fun _ => y))

/-- A finite set of sites on which every one-site instruction is allowed at every site, every gate
of the set-up is allowed on one line, and SWAP on neighbours connects the sites. -/
structure Floor (σ : Shape (Moves W D) X) (site : V ↪ X) : Prop where
  wait : ∀ x : V, ∃ μ, σ (wait W μ) (fun _ => site x) (fun _ => site x)
  fresh : ∀ x : V, ∃ μ, σ (.inl (some .fresh), μ) (fun _ => site x) (fun _ => site x)
  drop : ∀ x : V, ∃ μ, σ (drop W μ) (fun _ => site x) (fun _ => site x)
  line : ∃ μ, ∃ e : W.arity ↪ V, ∀ g, σ (.inl (some (.apply g)), μ) (fun i => site (e i))
    (fun i => site (e i))
  near : ∀ x y : V, Relation.EqvGen (Near σ site) x y

/-- The number of wires that one faulty gate can touch. -/
def reach (W : SetUp Q) : ℕ := max (Fintype.card W.arity) 2

theorem two_le_reach : 2 ≤ reach W := le_max_right _ _

/-! ## Sites without a seat -/

open _root_.Classical in
/-- The places outside a set of seats. -/
def rest (s : S → V) : Ports := Ports.of {v // v ∉ Set.range s}

/-- The places of a register are the seats and the rest. -/
def parts (s : S ↪ V) : side (rest s) S ≃ V :=
  Equiv.ofBijective (Sum.elim Subtype.val s) (by
    refine ⟨?_, fun v => ?_⟩
    · rintro (⟨v, hv⟩ | a) (⟨w, hw⟩ | b) h
      · exact congrArg Sum.inl (Subtype.ext h)
      · exact (hv ⟨b, h.symm⟩).elim
      · exact (hw ⟨a, h⟩).elim
      exact congrArg Sum.inr (s.injective h)
    by_cases hv : v ∈ Set.range s
    · obtain ⟨a, rfl⟩ := hv
      exact ⟨.inr a, rfl⟩
    exact ⟨.inl ⟨v, hv⟩, rfl⟩)

/-- The places outside a set of seats, as places. -/
def aside (s : S → V) : rest s ↪ V := ⟨Subtype.val, Subtype.val_injective⟩

theorem aside_ne (s : S ↪ V) (x : rest s) (a : S) : aside s x ≠ s a :=
  fun h => x.property ⟨a, h.symm⟩

theorem card_parts (s : S ↪ V) : Fintype.card (rest s) + Fintype.card S = Fintype.card V := by
  rw [← Fintype.card_congr (parts s)]
  exact Fintype.card_sum.symm

theorem range_parts (site : V ↪ X) (s : S ↪ V) :
    Set.range (site ∘ aside s) ∪ Set.range (site ∘ s) ⊆ Set.range site := by
  rintro x (⟨y, rfl⟩ | ⟨y, rfl⟩) <;> exact ⟨_, rfl⟩

/-! ## One tick of waits, preparations or discards -/

section

variable {σ : Shape (Moves W D) X} {site : V ↪ X}

/-- The wires of one-wire gates. -/
def column (C : Ports) : C ≃ grid C one := (Equiv.prodPUnit C).symm

/-- No wires. -/
def noWire (C D : Ports) [hc : IsEmpty C] [hd : IsEmpty D] : C ≃ D := Equiv.equivOfIsEmpty C D

instance noStart : IsEmpty start := inferInstanceAs (IsEmpty Empty)

instance noStarts (C : Ports) : IsEmpty (grid C start) := inferInstanceAs (IsEmpty (C × Empty))

theorem any_empty (C D : Ports) [IsEmpty C] [IsEmpty D] (P : Behaviour Q A B) :
    P.wires (skip C A) (skip D B) ≤ (any Q C D).par P := by
  refine add_empty P (fun _ => Submodule.mem_top)
    (N := realign (noWire C D) (Equiv.refl D) LinearMap.id) ?_ ?_
  all_goals exact rename_one (noWire C D)

/-- A gate of the original alphabet in the direction `μ`. -/
def letterNet (μ : D) (g : (alphabet W).clocked.Symbol) :
    Script (Moves W D) ((alphabet W).clocked.input g) ((alphabet W).clocked.output g) :=
  Net.gate (G := Moves W D) () (.inl g, μ)

/-- A SWAP gate in the direction `μ`. -/
def swapNet (W : SetUp Q) (μ : D) : Script (Moves W D) two two :=
  Net.gate (G := Moves W D) () (.inr (), μ)

theorem script_any {G : Alphabet Q} (u : Script G A B) : script u ≤ any Q A B :=
  ⟨fun _ => le_top, fun L hl => by
    rw [show L = _ from hl]
    exact pull_one _ (Net.ideal_tp u)⟩

/-- A gate of the original alphabet, at an allowed placement. -/
theorem letter {μ : D} (g : (alphabet W).clocked.Symbol) {R : Set X} {c : ℕ}
    {p : (alphabet W).clocked.input g → X} {q : (alphabet W).clocked.output g → X}
    (hs : σ (.inl g, μ) p q) (hp : p.Injective) (hq : q.Injective) (hr : ∀ i, p i ∈ R)
    (hr' : ∀ i, q i ∈ R) (hc : 1 ≤ c) (hi : Fintype.card ((alphabet W).clocked.input g) ≤ c)
    (ho : Fintype.card ((alphabet W).clocked.output g) ≤ c) :
    Runs (reach W) σ (letterNet μ g) 1 c R p q
      (script (Net.gate (G := (alphabet W).clocked) () g)) :=
  Runs.gate (G := Moves W D) (.inl g, μ) hs hp hq hr hr' hc hi ho
    (fun i => script_mem le_rfl (.inl ⟨rfl, i, rfl⟩))
    (eq_top_iff.mpr fun _ _ => script_mem (m := 1) (one_le_two.trans two_le_reach) (.inr rfl)) rfl

theorem one_card : Fintype.card one = 1 := Fintype.card_unit

theorem start_card : Fintype.card start = 0 := Fintype.card_empty

theorem one_injective {Y : Type} (f : one → Y) : f.Injective := fun _ _ _ => rfl

theorem start_injective {Y : Type} (f : start → Y) : f.Injective := fun x => Empty.elim x

theorem Floor.waits (F : Floor σ site) :
    Cells (reach W) σ site (fun u => WaitsLast u) (idle Q one) fun C => idle Q (grid C one) where
  cell x := by
    obtain ⟨μ, h⟩ := F.wait x
    refine ⟨.gate () (Lattice.wait W μ), ?_, rfl⟩
    refine Runs.gate (G := Moves W D) (Lattice.wait W μ) h (one_injective _) (one_injective _)
      (fun _ => rfl) (fun _ => rfl) le_rfl one_card.le one_card.le (fun _ => one_mem_idle 0)
      (idle_top ?_) single_one_pull
    exact one_card.trans_le (one_le_two.trans two_le_reach)
  empty C _ _ _ _ P := add_empty P (fun M => by
    rw [idle_top (Fintype.card_eq_zero (α := grid C one)).le]
    exact Submodule.mem_top) rfl rfl
  step h := (wires_mono idle_par _ _).trans (idle_wires _)
  last_both h k := ⟨h, k⟩
  last_wires _ _ h := h

theorem Floor.preparations (F : Floor σ site) :
    Cells (reach W) σ site (fun _ => True) (any Q start one)
      fun C => any Q (grid C start) (grid C one) where
  cell x := by
    obtain ⟨μ, h⟩ := F.fresh x
    refine ⟨letterNet μ (some .fresh), ?_, trivial⟩
    exact (letter (some .fresh) h (start_injective _) (one_injective _) (fun _ => rfl)
      (fun _ => rfl) le_rfl (start_card.trans_le (Nat.zero_le _)) one_card.le).le
      (script_any _)
  empty C _ _ _ _ P := any_empty _ _ P
  step h := (wires_mono any_par _ _).trans (any_wires _ _)
  last_both _ _ := trivial
  last_wires _ _ _ := trivial

theorem Floor.discards (F : Floor σ site) :
    Cells (reach W) σ site (fun _ => True) (any Q one start)
      fun C => any Q (grid C one) (grid C start) where
  cell x := by
    obtain ⟨μ, h⟩ := F.drop x
    refine ⟨letterNet μ (some .discard), ?_, trivial⟩
    exact (letter (some .discard) h (one_injective _) (start_injective _) (fun _ => rfl)
      (fun _ => rfl) le_rfl one_card.le (start_card.trans_le (Nat.zero_le _))).le
      (script_any _)
  empty C _ _ _ _ P := any_empty _ _ P
  step h := (wires_mono any_par _ _).trans (any_wires _ _)
  last_both _ _ := trivial
  last_wires _ _ _ := trivial

section

variable {P : Behaviour Q A B} {z : Script (Moves W D) A B} {c : ℕ} {R : Set X} {p : A → X}
    {q : B → X}

/-- Waits at further sites are added to one tick. -/
theorem Floor.add_waits (F : Floor σ site) (h : Runs (reach W) σ z 1 c R p q P) (r : C ↪ V)
    (hr : ∀ x, site (r x) ∉ R) : ∃ z' : Script (Moves W D) (side C A) (side C B),
      Runs (reach W) σ z' 1 (Fintype.card C + c) (Set.range (site ∘ r) ∪ R)
        (Sum.elim (site ∘ r) p) (Sum.elim (site ∘ r) q) ((idle Q C).par P) ∧
      (WaitsLast z → WaitsLast z') := by
  obtain ⟨z', hz, hl⟩ := F.waits.add site.injective h rfl r hr
  refine ⟨_, ((hz.wires (sides (column C) (Equiv.refl A)) (sides (column C) (Equiv.refl B))).le
    ((wires_par _ _ _ _).trans (par_mono (idle_wires _) wires_refl))).congr ?_ ?_, hl⟩
  all_goals rintro (x | x) <;> rfl

/-- Fresh qudits at further sites are added to one tick. -/
theorem Floor.add_fresh (F : Floor σ site) (h : Runs (reach W) σ z 1 c R p q P) (r : C ↪ V)
    (hr : ∀ x, site (r x) ∉ R) : ∃ z' : Script (Moves W D) (side start A) (side C B),
      Runs (reach W) σ z' 1 (Fintype.card C + c) (Set.range (site ∘ r) ∪ R)
        (Sum.elim (fun x => Empty.elim x) p) (Sum.elim (site ∘ r) q) ((any Q start C).par P) := by
  obtain ⟨z', hz, -⟩ := F.preparations.add site.injective h rfl r hr
  refine ⟨_, ((hz.wires (sides (noWire start _) (Equiv.refl A))
    (sides (column C) (Equiv.refl B))).le
    ((wires_par _ _ _ _).trans (par_mono (any_wires _ _) wires_refl))).congr ?_ ?_⟩
  · rintro (x | x)
    · exact Empty.elim x
    rfl
  rintro (x | x) <;> rfl

/-- Discards at further sites are added to one tick. -/
theorem Floor.add_drop (F : Floor σ site) (h : Runs (reach W) σ z 1 c R p q P) (r : C ↪ V)
    (hr : ∀ x, site (r x) ∉ R) : ∃ z' : Script (Moves W D) (side C A) (side start B),
      Runs (reach W) σ z' 1 (Fintype.card C + c) (Set.range (site ∘ r) ∪ R)
        (Sum.elim (site ∘ r) p) (Sum.elim (fun x => Empty.elim x) q) ((any Q C start).par P) := by
  obtain ⟨z', hz, -⟩ := F.discards.add site.injective h rfl r hr
  refine ⟨_, ((hz.wires (sides (column C) (Equiv.refl A))
    (sides (noWire start _) (Equiv.refl B))).le
    ((wires_par _ _ _ _).trans (par_mono (any_wires _ _) wires_refl))).congr ?_ ?_⟩
  · rintro (x | x) <;> rfl
  rintro (x | x)
  · exact Empty.elim x
  rfl

end

/-- One tick of waits. -/
theorem Floor.idle (F : Floor σ site) [Nonempty C] (r : C ↪ V) :
    ∃ z : Script (Moves W D) C C, Runs (reach W) σ z 1 (Fintype.card C) (Set.range (site ∘ r))
      (site ∘ r) (site ∘ r) (Behaviour.idle Q C) ∧ WaitsLast z := by
  obtain ⟨z, hz, hl⟩ := F.waits.fill site.injective r
  exact ⟨_, (hz.wires (column C) (column C)).le (idle_wires _), hl⟩

/-- In one tick the wires `S` are kept and fresh junk is put at all other sites. -/
theorem Floor.load (F : Floor σ site) [Nonempty V] (s : S ↪ V) :
    ∃ z : Script (Moves W D) S V, Runs (reach W) σ z 1 (Fintype.card V) (Set.range site)
      (site ∘ s) site ((Behaviour.idle Q S).seat id s) := by
  rcases isEmpty_or_nonempty S with he | he
  · obtain ⟨z, hz, -⟩ := F.preparations.fill site.injective (Function.Embedding.refl V)
    refine ⟨_, ((hz.wires (noWire S _) (column V)).le
      ((any_wires _ _).trans (any_seat id s))).congr isEmptyElim fun _ => rfl⟩
  obtain ⟨w, hw, -⟩ := F.idle s
  obtain ⟨z, hz⟩ := F.add_fresh hw (aside s) fun x ⟨a, ha⟩ =>
    aside_ne s x a (site.injective ha.symm)
  refine ⟨_, ((hz.wires (skip start S).symm (parts s).symm).weaken
    ((wires_mono forget_left _ _).trans (wires_seat Sum.inr_injective Sum.inr_injective))
    (card_parts s).le
    (range_parts site s)).congr (fun _ => rfl) fun v => ?_⟩
  obtain ⟨x, rfl⟩ := (parts s).surjective v
  change Sum.elim _ _ ((parts s).symm (parts s x)) = _
  rw [Equiv.symm_apply_apply]
  rcases x with x | x <;> rfl

/-- In one tick the wires `S` are kept and the junk at all other sites is discarded. -/
theorem Floor.unload (F : Floor σ site) [Nonempty V] (s : S ↪ V) :
    ∃ z : Script (Moves W D) V S, Runs (reach W) σ z 1 (Fintype.card V) (Set.range site)
      site (site ∘ s) ((Behaviour.idle Q S).seat s id) := by
  rcases isEmpty_or_nonempty S with he | he
  · obtain ⟨z, hz, -⟩ := F.discards.fill site.injective (Function.Embedding.refl V)
    refine ⟨_, ((hz.wires (column V) (noWire S _)).le
      ((any_wires _ _).trans (any_seat s id))).congr (fun _ => rfl) isEmptyElim⟩
  obtain ⟨w, hw, -⟩ := F.idle s
  obtain ⟨z, hz⟩ := F.add_drop hw (aside s) fun x ⟨a, ha⟩ =>
    aside_ne s x a (site.injective ha.symm)
  refine ⟨_, ((hz.wires (parts s).symm (skip start S).symm).weaken
    ((wires_mono forget_left _ _).trans (wires_seat Sum.inr_injective Sum.inr_injective))
    (card_parts s).le
    (range_parts site s)).congr (fun v => ?_) fun _ => rfl⟩
  obtain ⟨x, rfl⟩ := (parts s).surjective v
  change Sum.elim _ _ ((parts s).symm (parts s x)) = _
  rw [Equiv.symm_apply_apply]
  rcases x with x | x <;> rfl

end

/-! ## Permutations of the sites -/

section

variable {σ : Shape (Moves W D) X} {site : V ↪ X}

theorem swap_idle {x y : V} (h : x ≠ y) :
    ∃ e : two ↪ V, (∀ i : two, e i = i.elim x fun _ => y) ∧
      ∀ v, Equiv.swap x y (parts e v) = parts e (onBoth id (Equiv.swap none (some ())) v) := by
  let e : two ↪ V := ⟨fun i : two => i.elim x fun _ => y, by
    rintro (_ | _) (_ | _) hi
    · rfl
    · exact (h hi).elim
    · exact (h hi.symm).elim
    rfl⟩
  refine ⟨e, fun _ => rfl, ?_⟩
  rintro (v | _ | _)
  · exact Equiv.swap_apply_of_ne_of_ne (aside_ne e v none) (aside_ne e v (some ()))
  · exact Equiv.swap_apply_left x y
  exact Equiv.swap_apply_right x y

/-- One tick exchanges the qudits at two neighbouring sites. -/
theorem Floor.swap (F : Floor σ site) {x y : V} (h : Near σ site x y) :
    ∃ z : Script (Moves W D) V V, Runs (reach W) σ z 1 (Fintype.card V) (Set.range site)
      site site ((Behaviour.idle Q V).seat id (Equiv.swap x y)) := by
  by_cases hx : x = y
  · subst hx
    have : Nonempty V := ⟨x⟩
    obtain ⟨z, hz, -⟩ := F.idle (Function.Embedding.refl V)
    rw [Equiv.swap_self]
    exact ⟨z, hz.weaken (le_seat _) le_rfl (by rintro _ ⟨v, rfl⟩; exact ⟨v, rfl⟩)⟩
  obtain ⟨e, he, hs⟩ := swap_idle hx
  obtain ⟨μ, hμ⟩ := h
  let τ : Equiv.Perm two := Equiv.swap none (some ())
  have hτ : τ.symm = τ := Equiv.symm_swap _ _
  have hg : Runs (reach W) σ (swapNet W μ) 1 2 (Set.range (site ∘ e)) (site ∘ e)
      (site ∘ e) ((Behaviour.idle Q two).seat id τ) := by
    have h₀ := permuted_mem (Q := Q) τ 0
    have hl := permuted_law (Q := Q) τ
    rw [hτ] at h₀ hl
    refine Runs.gate (G := Moves W D) (.inr (), μ) ?_ (site.injective.comp e.injective)
      (site.injective.comp e.injective) (fun i => ⟨i, rfl⟩) (fun i => ⟨i, rfl⟩) one_le_two
      le_rfl le_rfl (fun _ => h₀) (eq_top_iff.mpr fun _ _ => mem_seat.mpr fun t s => ?_) hl
    · have hp : site ∘ e = fun i : two => site (i.elim x fun _ => y) :=
        funext fun i => congrArg site (he i)
      exact hp ▸ hμ
    rw [idle_top (A := two) two_le_reach]
    exact Submodule.mem_top
  obtain ⟨z, hz, -⟩ := F.add_waits hg (aside e) fun v ⟨i, hi⟩ =>
    aside_ne e v i (site.injective hi.symm)
  have hi : (onBoth id τ : side (rest e) two → side (rest e) two).Injective :=
    Sum.map_injective.mpr ⟨Function.injective_id, τ.injective⟩
  have hi' : (onBoth id id : side (rest e) two → side (rest e) two).Injective :=
    Sum.map_injective.mpr ⟨Function.injective_id, Function.injective_id⟩
  have hb : ((Behaviour.idle Q (rest e)).par ((Behaviour.idle Q two).seat id τ)).wires
      (parts e).symm (parts e).symm ≤ (Behaviour.idle Q V).seat id (Equiv.swap x y) := by
    have h₁ := (par_mono (le_seat (Behaviour.idle Q (rest e))) le_rfl).trans
      ((seat_par (R := Behaviour.idle Q two) Function.injective_id Function.injective_id
        Function.injective_id τ.injective).trans (seat_mono idle_par _ _))
    have h₂ := (wires_mono h₁ (parts e).symm (parts e).symm).trans (wires_seat hi' hi)
    refine (h₂.trans (reseat (parts e).symm.injective ((parts e).injective.comp hi')
      ((parts e).injective.comp hi))).trans (le_of_eq ?_)
    congr 1
    · funext v
      obtain ⟨w, rfl⟩ := (parts e).surjective v
      change parts e (onBoth id id ((parts e).symm (parts e w))) = _
      rw [Equiv.symm_apply_apply]
      rcases w with w | w <;> rfl
    funext v
    obtain ⟨w, rfl⟩ := (parts e).surjective v
    change parts e (onBoth id τ ((parts e).symm (parts e w))) = _
    rw [Equiv.symm_apply_apply]
    exact (hs w).symm
  refine ⟨_, ((hz.wires (parts e).symm (parts e).symm).weaken hb (card_parts e).le
    (range_parts site e)).congr ?_ ?_⟩
  all_goals
    intro v
    obtain ⟨w, rfl⟩ := (parts e).surjective v
    change Sum.elim _ _ ((parts e).symm (parts e w)) = _
    rw [Equiv.symm_apply_apply]
    rcases w with w | w <;> rfl

/-- For every connected relation on `V`, each permutation is a word of at most `K` exchanges of
related places. -/
def WordBound (V : Ports) (K : ℕ) : Prop :=
  ∀ r : V → V → Prop, (∀ x y, Relation.EqvGen r x y) → ∀ π : Equiv.Perm V,
    ∃ l : List (V × V), l.length ≤ K ∧ (∀ p ∈ l, r p.1 p.2) ∧
      (l.map fun p => Equiv.swap p.1 p.2).prod = π

/-- On a connected finite set the permutations are words of exchanges of neighbours, of a length
bounded in terms of the set alone. -/
theorem exists_word (V : Ports) : ∃ K : ℕ, WordBound V K := by
  classical
  have h (r : V → V → Prop) (hr : ∀ x y, Relation.EqvGen r x y) (π : Equiv.Perm V) :
      ∃ l : List (V × V), (∀ p ∈ l, r p.1 p.2) ∧
        (l.map fun p => Equiv.swap p.1 p.2).prod = π := by
    have hm {π ρ : Equiv.Perm V} (h : ∃ l : List (V × V), (∀ p ∈ l, r p.1 p.2) ∧
        (l.map fun p => Equiv.swap p.1 p.2).prod = π) (k : ∃ l : List (V × V),
        (∀ p ∈ l, r p.1 p.2) ∧ (l.map fun p => Equiv.swap p.1 p.2).prod = ρ) :
        ∃ l : List (V × V), (∀ p ∈ l, r p.1 p.2) ∧
          (l.map fun p => Equiv.swap p.1 p.2).prod = π * ρ := by
      obtain ⟨l, hl, rfl⟩ := h
      obtain ⟨m, hm, rfl⟩ := k
      exact ⟨l ++ m, fun p hp => (List.mem_append.mp hp).elim (hl p) (hm p), by
        rw [List.map_append, List.prod_append]⟩
    have h₁ : ∃ l : List (V × V), (∀ p ∈ l, r p.1 p.2) ∧
        (l.map fun p => Equiv.swap p.1 p.2).prod = 1 := ⟨[], by simp, rfl⟩
    have hs (x y : V) : ∃ l : List (V × V), (∀ p ∈ l, r p.1 p.2) ∧
        (l.map fun p => Equiv.swap p.1 p.2).prod = Equiv.swap x y := by
      induction hr x y with
      | rel x y h => exact ⟨[(x, y)], by simpa using h, by simp⟩
      | refl x => rwa [Equiv.swap_self]
      | symm x y _ ih => rwa [Equiv.swap_comm]
      | trans x y w _ _ h k =>
        by_cases hxy : x = y
        · rwa [hxy]
        by_cases hxw : x = w
        · rwa [hxw, Equiv.swap_self]
        rw [Equiv.swap_comm, ← Equiv.swap_mul_swap_mul_swap hxy hxw]
        exact hm (hm k h) k
    induction π using Equiv.Perm.swap_induction_on with
    | one => exact h₁
    | swap_mul f x y _ ih => exact hm (hs x y) ih
  choose l hl hp using h
  let f (a : {r : V → V → Prop // ∀ x y, Relation.EqvGen r x y} × Equiv.Perm V) : ℕ :=
    (l a.1.val a.1.property a.2).length
  obtain ⟨K, hK⟩ := (Set.finite_range f).bddAbove
  exact ⟨K, fun r hr π => ⟨l r hr π, hK ⟨(⟨r, hr⟩, π), rfl⟩, hl r hr π, hp r hr π⟩⟩

/-- Waits are added to a circuit that moves qudits. -/
theorem Floor.pad (F : Floor σ site) [Nonempty V] {f g : S → V} (hg : g.Injective) {t : ℕ}
    (h : ∃ z : Script (Moves W D) V V, Runs (reach W) σ z t (Fintype.card V) (Set.range site)
      site site ((Behaviour.idle Q S).seat f g)) {s : ℕ} (hs : t ≤ s) :
    ∃ z : Script (Moves W D) V V, Runs (reach W) σ z s (Fintype.card V) (Set.range site)
      site site ((Behaviour.idle Q S).seat f g) := by
  induction s, hs using Nat.le_induction with
  | base => exact h
  | succ s _ ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨w, hw, -⟩ := F.idle (Function.Embedding.refl V)
    have hw' := hw.weaken (idle_seat hg) le_rfl (R' := Set.range site)
      (by rintro _ ⟨v, rfl⟩; exact ⟨v, rfl⟩)
    exact ⟨_, (hz.next hw').le ((seat_seq hg).trans (seat_mono idle_seq _ _))⟩

/-- Qudits are moved by a permutation of the sites in any sufficiently long time. -/
theorem Floor.permute (F : Floor σ site) [Nonempty V] {K : ℕ} (l : List (V × V))
    (hl : l.length ≤ K) (hn : ∀ p ∈ l, Near σ site p.1 p.2) {t : ℕ} (ht : K + 1 ≤ t) :
    ∃ z : Script (Moves W D) V V, Runs (reach W) σ z t (Fintype.card V) (Set.range site)
      site site ((Behaviour.idle Q V).seat id (l.map fun p => Equiv.swap p.1 p.2).prod) := by
  refine F.pad (Equiv.injective _) ?_ ((Nat.succ_le_succ hl).trans ht)
  clear hl ht
  induction l with
  | nil =>
    obtain ⟨z, hz, -⟩ := F.idle (Function.Embedding.refl V)
    exact ⟨z, hz.weaken (le_seat _) le_rfl (by rintro _ ⟨v, rfl⟩; exact ⟨v, rfl⟩)⟩
  | cons p l ih =>
    obtain ⟨z, hz⟩ := ih fun q hq => hn q (List.mem_cons_of_mem _ hq)
    obtain ⟨w, hw⟩ := F.swap (hn p List.mem_cons_self)
    have hi := Equiv.injective (l.map fun p => Equiv.swap p.1 p.2).prod
    have hw' := hw.le (reseat hi Function.injective_id (Equiv.injective _))
    exact ⟨_, (hz.next hw').le ((seat_seq hi).trans (seat_mono idle_seq _ _))⟩

theorem exists_permutation {f g : S → V} (hf : f.Injective) (hg : g.Injective) :
    ∃ π : Equiv.Perm V, π ∘ f = g := by
  classical
  refine ⟨((Equiv.ofInjective f hf).symm.trans (Equiv.ofInjective g hg)).extendSubtype,
    funext fun a => ?_⟩
  rw [Function.comp_apply, Equiv.extendSubtype_apply_of_mem _ _ ⟨a, rfl⟩]
  have h : (Equiv.ofInjective f hf).symm ⟨f a, ⟨a, rfl⟩⟩ = a :=
    Equiv.ofInjective_symm_apply hf a
  change ((Equiv.ofInjective g hg) ((Equiv.ofInjective f hf).symm ⟨f a, ⟨a, rfl⟩⟩) : V) = _
  rw [h]
  rfl

end

end Lattice

end

end FTQCLean.AharonovBenOr.LevelReduction
